#!/usr/bin/env python3
"""Deterministic Stage-0 / CI pin & round-trip checker for `lean-sphincs-verity-bridge`.

Verifies:
1. Exact committed gitlinks, upstream ancestry & clean working trees:
   - `vendor/lean-sphincs` == exact `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67` (zero working-tree changes)
   - `vendor/verity` descends from `2b60d04b1138d7a82dd7806b1597fc9c554e5621` (clean working tree)
   - `vendor/evmyul` descends from `89cfc376f49f2b460c158cc8386d775ff93b4ca2` (clean working tree)
2. `vendor/lean-sphincs/evm/src/LeanSphincs.sol` SHA-256 ==
   `14f995ed9b5671a00c65781442a3e3b9907699c2b613ade9083929585a9beff0`.
3. Pinned `solc 0.8.33+commit.64118f21` binary SHA-256 matches official Ethereum release pin,
   and compiling `LeanSphincs.sol` (`viaIR=true, optimizer.runs=1000000, evmVersion="cancun"`)
   reproduces `artifacts/LeanSphincs.deployed.hex` (11,582 bytes, 83 executable `JUMPDEST`s)
   and `artifacts/LeanSphincs.irOptimized.yul` byte-for-byte.
4. Recompiling `artifacts/LeanSphincs.irOptimized.yul` with `solc 0.8.33` (`language="Yul"`,
   `details.yul=false`) reproduces the exact 11,582-byte `deployedBytecode` byte-for-byte.
5. `Bridge/Artifact/Bytecode.lean` embeds the exact 11,582 bytes of `artifacts/LeanSphincs.deployed.hex`.
6. Normalized Yul round-trip (`printLeanSphincsDeployedYul` from Lean `Bridge.Artifact.YulAst` ==
   normalized `LeanSphincs_20_deployed` in `artifacts/LeanSphincs.irOptimized.yul`), AND compiling
   that Lean-printed Yul object with `solc 0.8.33` reproduces the exact 11,582-byte `deployedBytecode`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import re
import subprocess
import sys
import tempfile
import tomllib
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

EXPECTED_LEAN_SPHINCS_SHA = "86b9b9b59cb34ffb167fa28fb883d322c7a8bb67"
EXPECTED_VERITY_SHA = "98167be3cb81b59729ddf446da6444ff56917483"
EXPECTED_EVMYUL_SHA = "4ff6695505a7fec41f2ea947d213d6338e6b61dc"
EXPECTED_VERITY_BASE_SHA = "2b60d04b1138d7a82dd7806b1597fc9c554e5621"
EXPECTED_EVMYUL_BASE_SHA = "89cfc376f49f2b460c158cc8386d775ff93b4ca2"
EXPECTED_DEPLOYED_BYTES = 11582
EXPECTED_JUMPDESTS = 83
EXPECTED_SOL_SHA256 = "14f995ed9b5671a00c65781442a3e3b9907699c2b613ade9083929585a9beff0"
EXPECTED_FOUNDRY_SHA256 = "2e23148ddcc206f3af0ec3bbce7fe739781e310b6a640b450af8945e4a3ec83f"
EXPECTED_RUNTIME_SHA256 = "1060d844227330785088b971b28d86e57f47ec8e7cd468d6ed580005e8761394"

SOLC_LONG_VERSION = "0.8.33+commit.64118f21"
SOLC_SHA256 = {
    "linux-amd64": "1274e5c4621ae478090c5a1f48466fd3c5f658ed9e14b15a0b213dc806215468",
    "macosx-amd64": "8324280591ce398d7e2722846bc10ecf1779b13a328ef97b687c92cd9c70801a",
}


def host_platform() -> str:
    sys_name = platform.system().lower()
    machine = platform.machine().lower()
    if sys_name == "linux" and machine in ("x86_64", "amd64"):
        return "linux-amd64"
    if sys_name == "darwin" and machine in ("x86_64", "amd64", "arm64"):
        return "macosx-amd64"
    raise RuntimeError(f"Unsupported platform for pinned solc 0.8.33: {sys_name}/{machine}")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def upstream_settings() -> dict:
    config = ROOT / 'vendor/lean-sphincs/evm/foundry.toml'
    contents = config.read_bytes()
    if sha256_bytes(contents) != EXPECTED_FOUNDRY_SHA256:
        raise ValueError('Review the entire upstream Foundry configuration before repinning')
    profile = tomllib.loads(contents.decode())['profile']['default']
    if profile['solc'] != SOLC_LONG_VERSION.split('+')[0]:
        raise ValueError('Upstream solc pin differs from the reviewed compiler')
    settings = {
        'viaIR': profile['via_ir'],
        'evmVersion': profile['evm_version'],
        'optimizer': {'enabled': profile['optimizer'], 'runs': profile['optimizer_runs']},
    }
    if settings != {'viaIR': True, 'evmVersion': 'cancun',
                    'optimizer': {'enabled': True, 'runs': 1000000}}:
        raise ValueError(f'Upstream compiler settings require review: {settings}')
    return settings


def ensure_solc() -> Path:
    upstream_settings()
    plat = host_platform()
    expected = SOLC_SHA256[plat]
    dest = ROOT / ".solc-cache" / "solc-0.8.33"
    if dest.exists() and sha256_bytes(dest.read_bytes()) == expected:
        return dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    urls = (
        [
            "https://github.com/ethereum/solidity/releases/download/v0.8.33/solc-static-linux",
            f"https://binaries.soliditylang.org/linux-amd64/solc-linux-amd64-v{SOLC_LONG_VERSION}",
        ]
        if plat == "linux-amd64"
        else [f"https://binaries.soliditylang.org/macosx-amd64/solc-macosx-amd64-v{SOLC_LONG_VERSION}"]
    )
    last_err: Exception | None = None
    for url in urls:
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "lean-sphincs-verity-bridge/check_pins"})
            with urllib.request.urlopen(req, timeout=60) as resp:
                data = resp.read()
            got = sha256_bytes(data)
            if got != expected:
                raise RuntimeError(f"Downloaded solc SHA-256 {got} != {expected}")
            tmp = dest.with_suffix(".tmp")
            tmp.write_bytes(data)
            tmp.chmod(0o755)
            tmp.replace(dest)
            return dest
        except Exception as err:
            last_err = err
    raise RuntimeError(f"Failed to download pinned solc 0.8.33: {last_err}")


def git(repo: Path, *args: str) -> str:
    proc = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True)
    return proc.stdout.strip()


def check_submodules(allow_dirty_vendors: bool = False) -> None:
    ls_repo = ROOT / "vendor" / "lean-sphincs"
    verity_repo = ROOT / "vendor" / "verity"
    evmyul_repo = ROOT / "vendor" / "evmyul"

    for repo, reviewed in (
        (ls_repo, EXPECTED_LEAN_SPHINCS_SHA),
        (verity_repo, EXPECTED_VERITY_SHA),
        (evmyul_repo, EXPECTED_EVMYUL_SHA),
    ):
        path = repo.relative_to(ROOT)
        expected = git(ROOT, "rev-parse", f"HEAD:{path}")
        if expected != reviewed:
            raise AssertionError(f"{path} committed gitlink {expected} != reviewed pin {reviewed}")
        actual = git(repo, "rev-parse", "HEAD")
        if actual != expected:
            raise AssertionError(f"{path} HEAD {actual} != committed gitlink {expected}")

    ls_dirty = git(ls_repo, "status", "--porcelain")
    if ls_dirty:
        raise AssertionError(f"vendor/lean-sphincs must be unmodified:\n{ls_dirty}")

    subprocess.run(
        ["git", "-C", str(verity_repo), "merge-base", "--is-ancestor", EXPECTED_VERITY_BASE_SHA, "HEAD"],
        check=True,
    )
    subprocess.run(
        ["git", "-C", str(evmyul_repo), "merge-base", "--is-ancestor", EXPECTED_EVMYUL_BASE_SHA, "HEAD"],
        check=True,
    )
    if not allow_dirty_vendors:
        for name, repo in [("vendor/verity", verity_repo), ("vendor/evmyul", evmyul_repo)]:
            dirty = git(repo, "status", "--porcelain")
            if dirty:
                raise AssertionError(f"{name} has uncommitted changes:\n{dirty}")
    print("[OK] Submodule SHAs and ancestry verified.")
    if allow_dirty_vendors:
        print("[SKIP] Verity and EVMYulLean cleanliness checks disabled.")
    else:
        print("[OK] Clean vendor working trees.")


def scan_executable_bytecode(raw: bytes) -> tuple[int, list[int]]:
    assert len(raw) == EXPECTED_DEPLOYED_BYTES, f"Expected {EXPECTED_DEPLOYED_BYTES} bytes, got {len(raw)}"
    cbor_len = int.from_bytes(raw[-2:], "big")
    assert cbor_len == 51, f"Expected 51-byte CBOR payload (+2 length bytes = 53 B), got {cbor_len}"
    exec_len = len(raw) - (cbor_len + 2)
    assert exec_len == EXPECTED_DEPLOYED_BYTES - 53, f"Expected {EXPECTED_DEPLOYED_BYTES - 53} executable bytes, got {exec_len}"
    jumpdests: list[int] = []
    pc = 0
    while pc < exec_len:
        op = raw[pc]
        if op == 0x5B:
            jumpdests.append(pc)
        if 0x60 <= op <= 0x7F:
            pc += 1 + (op - 0x5F)
        else:
            pc += 1
    assert len(jumpdests) == EXPECTED_JUMPDESTS, f"Expected {EXPECTED_JUMPDESTS} valid JUMPDESTs, got {len(jumpdests)}"
    return exec_len, jumpdests


def normalize_yul_tokens(yul_text: str) -> list[str]:
    """Strip Yul comments and normalize numeric literals (hex/dec) & whitespace into canonical token stream."""
    no_block = re.sub(r"/\*.*?\*/", " ", yul_text, flags=re.S)
    no_line = re.sub(r"//[^\n]*", " ", no_block)
    raw_tokens = re.findall(r':=|->|"(?:[^"\\]|\\.)*"|0x[0-9a-fA-F]+|[A-Za-z_$][A-Za-z0-9_$]*|[0-9]+|[{}(),]', no_line)
    norm: list[str] = []
    for tok in raw_tokens:
        if tok.startswith("0x") or tok.isdigit():
            norm.append(str(int(tok, 0)))
        else:
            norm.append(tok)
    return norm


def extract_deployed_subobject(ir_opt: str) -> tuple[str, str]:
    idx = ir_opt.index('object "LeanSphincs_20_deployed"')
    sub = ir_opt[idx:]
    # Strip trailing outer `}` of `LeanSphincs_20`
    last_brace = sub.rfind("}")
    deployed_obj = sub[:last_brace].strip()
    m = re.search(r'data\s+"\.metadata"\s+hex"([0-9a-fA-F]+)"', deployed_obj)
    assert m is not None, "Missing .metadata hex in irOptimized.yul"
    return deployed_obj, m.group(1)


def run_solc_json(solc: Path, payload: dict) -> dict:
    proc = subprocess.run([str(solc), "--standard-json"], input=json.dumps(payload).encode(), capture_output=True, check=True)
    out = json.loads(proc.stdout)
    errs = [e for e in out.get("errors", []) if e.get("severity") == "error"]
    if errs:
        raise AssertionError(f"solc errors: {errs}")
    return out


def check_solc_and_artifacts(solc: Path, check_lean_yul_eval: bool = True) -> None:
    sol_path = ROOT / "vendor" / "lean-sphincs" / "evm" / "src" / "LeanSphincs.sol"
    sol_bytes = sol_path.read_bytes()
    got_sol_sha = sha256_bytes(sol_bytes)
    assert got_sol_sha == EXPECTED_SOL_SHA256, f"LeanSphincs.sol SHA-256 {got_sol_sha} != {EXPECTED_SOL_SHA256}"
    print(f"[OK] LeanSphincs.sol SHA-256 == {EXPECTED_SOL_SHA256}")

    out = run_solc_json(
        solc,
        {
            "language": "Solidity",
            "sources": {"LeanSphincs.sol": {"content": sol_bytes.decode("utf-8")}},
            "settings": {
                **upstream_settings(),
                "outputSelection": {"*": {"*": ["evm.deployedBytecode.object", "irOptimized"]}},
            },
        },
    )
    c = out["contracts"]["LeanSphincs.sol"]["LeanSphincs"]
    deployed_hex = c["evm"]["deployedBytecode"]["object"]
    ir_opt = c["irOptimized"]

    art_hex = (ROOT / "artifacts" / "LeanSphincs.deployed.hex").read_text().strip()
    art_yul = (ROOT / "artifacts" / "LeanSphincs.irOptimized.yul").read_text()
    assert deployed_hex == art_hex, "artifacts/LeanSphincs.deployed.hex mismatch with fresh solc 0.8.33!"
    assert ir_opt == art_yul, "artifacts/LeanSphincs.irOptimized.yul mismatch with fresh solc 0.8.33!"

    raw_bytes = bytes.fromhex(deployed_hex)
    if sha256_bytes(raw_bytes) != EXPECTED_RUNTIME_SHA256:
        raise AssertionError("Compiled runtime differs from the frozen release digest")
    exec_len, jumpdests = scan_executable_bytecode(raw_bytes)
    assert "for" not in normalize_yul_tokens(ir_opt), "Unexpected `for` loop in irOptimized!"
    print(f"[OK] Fresh solc-0.8.33 parity: {len(raw_bytes)} B deployed ({exec_len} B code + 53 B CBOR), {len(jumpdests)} JUMPDESTs, no Yul `for` tokens.")

    # Check Yul -> EVM round-trip on solc's irOptimized
    out_yul = run_solc_json(
        solc,
        {
            "language": "Yul",
            "sources": {"LeanSphincs.yul": {"content": ir_opt}},
            "settings": {
                "evmVersion": "cancun",
                "optimizer": {"enabled": True, "runs": 1000000, "details": {"yul": False}},
                "outputSelection": {"*": {"*": ["evm.deployedBytecode.object"]}},
            },
        },
    )
    recompiled_hex = out_yul["contracts"]["LeanSphincs.yul"]["LeanSphincs_20"]["evm"]["deployedBytecode"]["object"]
    assert recompiled_hex == deployed_hex, "solc irOptimized Yul -> EVM round-trip mismatch!"
    print("[OK] solc-0.8.33 irOptimized -> deployedBytecode byte-for-byte parity verified.")

    # Check Bridge/Artifact/Bytecode.lean literal bytes match deployed_hex
    bc_lean = (ROOT / "Bridge" / "Artifact" / "Bytecode.lean").read_text()
    chunks = re.findall(r'private\s+def\s+hexChunk\d+\s*:\s*String\s*:=\s*"([0-9a-fA-F]+)"', bc_lean)
    assert chunks and "".join(chunks).lower() == deployed_hex.lower(), "Bridge/Artifact/Bytecode.lean bytes mismatch!"
    print("[OK] Lean hex literals match the compiled bytes.")

    if check_lean_yul_eval:
        deployed_sub, cbor_hex = extract_deployed_subobject(ir_opt)
        with tempfile.TemporaryDirectory(dir=ROOT / ".solc-cache") as tmp:
            binary = Path(tmp) / "runtime.bin"
            lean_cmd = (
                'import Bridge.Artifact.Bytecode\n'
                'import Bridge.Artifact.YulAst\n'
                f'#eval IO.FS.writeBinFile "{binary.relative_to(ROOT)}" Bridge.Artifact.deployedBytecode\n'
                f'#eval IO.print (Bridge.Artifact.printLeanSphincsDeployedYul "{cbor_hex}")\n'
            )
            printed_yul = subprocess.run(
                ["lake", "env", "lean", "--stdin"], cwd=ROOT, input=lean_cmd,
                stdout=subprocess.PIPE, text=True, check=True,
            ).stdout
            if binary.read_bytes() != raw_bytes:
                raise AssertionError("Evaluated Bridge.Artifact.deployedBytecode differs from solc!")
            print("[OK] Evaluated Lean runtime matches the compiled bytes.")
        toks_expected = normalize_yul_tokens(deployed_sub)
        toks_printed = normalize_yul_tokens(printed_yul)
        assert toks_printed == toks_expected, (
            f"Normalized Yul token mismatch! len(printed)={len(toks_printed)} vs len(expected)={len(toks_expected)}"
        )
        # Wrap the Lean-printed `LeanSphincs_20_deployed` inside the outer `LeanSphincs_20` shell
        # and verify `solc 0.8.33` compiles it to the exact 11,582-byte `deployedBytecode`!
        outer_prefix = ir_opt[: ir_opt.index('object "LeanSphincs_20_deployed"')]
        wrapped_yul = outer_prefix + printed_yul + "}\n"
        out_lean_yul = run_solc_json(
            solc,
            {
                "language": "Yul",
                "sources": {"Printed.yul": {"content": wrapped_yul}},
                "settings": {
                    "evmVersion": "cancun",
                    "optimizer": {"enabled": True, "runs": 1000000, "details": {"yul": False}},
                    "outputSelection": {"*": {"*": ["evm.deployedBytecode.object"]}},
                },
            },
        )
        lean_yul_hex = out_lean_yul["contracts"]["Printed.yul"]["LeanSphincs_20"]["evm"]["deployedBytecode"]["object"]
        assert lean_yul_hex == deployed_hex, "Lean-printed Yul object did not recompile to exact 11,582-byte deployedBytecode!"
        print("[OK] Lean YulAst pretty-print == normalized irOptimized AND recompiles to exact 11,582-byte deployedBytecode!")


def main() -> int:
    if not __debug__:
        raise RuntimeError("Run without Python optimization: verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--allow-dirty-vendors", action="store_true", help="Allow uncommitted vendor branch edits during dev")
    parser.add_argument("--skip-lean-eval", action="store_true", help="Skip `lake env lean` YulAst pretty-print check")
    args = parser.parse_args()

    check_submodules(allow_dirty_vendors=args.allow_dirty_vendors)
    solc = ensure_solc()
    check_solc_and_artifacts(solc, check_lean_yul_eval=not args.skip_lean_eval)
    if args.skip_lean_eval:
        print("[SKIP] Lean runtime evaluation and Lean Yul round-trip not checked.")
    if not args.skip_lean_eval and not args.allow_dirty_vendors:
        print("ALL STAGE-0 PIN & ROUND-TRIP CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
