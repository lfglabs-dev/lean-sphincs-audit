"""Rebuild compiler artifacts in isolation without modifying the checkout."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import analyze_bytecode_cfg
import gen_artifacts
import gen_yul_ast


def check_certificates(root: Path, output: Path) -> None:
    scripts = output / "scripts"
    scripts.mkdir()
    generated = output / "Bridge/Subroutines"
    generated.mkdir()
    for generator in (
        "chain_check", "wots_check", "merkle_round", "fun_verify_proof",
        "xreaches_chain", "xreaches_fors", "xreaches_path18", "xreaches_pure_meta",
        "xreaches_verify", "xreaches_wots", "xreaches_wots_wide",
    ):
        script = shutil.copy(root / f"scripts/gen_{generator}.py", scripts)
        subprocess.run([sys.executable, script], cwd=output, check=True, stdout=subprocess.DEVNULL)
    expected = {
        *(f"{kind}Check{index}" for kind in ("Chain", "Wots") for index in range(1, 5)),
        "MerkleRoundStep", "XReachesChain", "XReachesFors", "XReachesPath18",
        "XReachesPureMeta", "XReachesVerify", "XReachesVerifyBlocks",
        "XReachesVerifyStage1", "XReachesWots", "XReachesWotsWide",
    }
    actual = {path.stem for path in generated.glob("*.lean")}
    if actual != expected:
        raise SystemExit(f"Unexpected certificate inventory: {sorted(actual ^ expected)}")
    for certificate in sorted(generated.glob("*.lean")):
        name = certificate.relative_to(output)
        if (root / name).read_bytes() != certificate.read_bytes():
            raise SystemExit(f"Generated certificate differs: {name}")
    print("[OK] All 18 generated proof files reproduce exactly.")


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    with TemporaryDirectory() as temp:
        output = Path(temp)
        gen_artifacts.main(output)
        gen_yul_ast.main(output)
        analyze_bytecode_cfg.main(output)
        check_certificates(root, output)
        for name in (
            "artifacts/LeanSphincs.deployed.hex",
            "artifacts/LeanSphincs.irOptimized.yul",
            "artifacts/LeanSphincs.irOptimizedAst.json",
            "artifacts/LeanSphincs.cfg.json",
            "Bridge/Artifact/Bytecode.lean",
            "Bridge/Artifact/YulAst.lean",
        ):
            if (root / name).read_bytes() != (output / name).read_bytes():
                raise SystemExit(f"Generated output differs: {name}")
    print("[OK] Compiler artifacts, CFG, runtime prefix and Yul AST reproduce exactly.")


if __name__ == "__main__":
    main()
