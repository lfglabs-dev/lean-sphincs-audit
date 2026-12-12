#!/usr/bin/env python3
"""Deterministic EVM disassembler, basic-block CFG mapper, and Cancun gas analyzer for `LeanSphincs.deployed.hex`."""

from __future__ import annotations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

OPCODES: dict[int, tuple[str, int, int, int]] = {
    # byte: (mnemonic, pop, push, cancun_base_gas)
    0x00: ("STOP", 0, 0, 0),
    0x01: ("ADD", 2, 1, 3),
    0x02: ("MUL", 2, 1, 5),
    0x03: ("SUB", 2, 1, 3),
    0x04: ("DIV", 2, 1, 5),
    0x05: ("SDIV", 2, 1, 5),
    0x06: ("MOD", 2, 1, 5),
    0x07: ("SMOD", 2, 1, 5),
    0x08: ("ADDMOD", 3, 1, 8),
    0x09: ("MULMOD", 3, 1, 8),
    0x0A: ("EXP", 2, 1, 10),
    0x0B: ("SIGNEXTEND", 2, 1, 5),
    0x10: ("LT", 2, 1, 3),
    0x11: ("GT", 2, 1, 3),
    0x12: ("SLT", 2, 1, 3),
    0x13: ("SGT", 2, 1, 3),
    0x14: ("EQ", 2, 1, 3),
    0x15: ("ISZERO", 1, 1, 3),
    0x16: ("AND", 2, 1, 3),
    0x17: ("OR", 2, 1, 3),
    0x18: ("XOR", 2, 1, 3),
    0x19: ("NOT", 1, 1, 3),
    0x1A: ("BYTE", 2, 1, 3),
    0x1B: ("SHL", 2, 1, 3),
    0x1C: ("SHR", 2, 1, 3),
    0x1D: ("SAR", 2, 1, 3),
    0x20: ("KECCAK256", 2, 1, 30),  # + 6 * ceil(size/32) + mem_expansion
    0x33: ("CALLER", 0, 1, 2),
    0x34: ("CALLVALUE", 0, 1, 2),
    0x35: ("CALLDATALOAD", 1, 1, 3),
    0x36: ("CALLDATASIZE", 0, 1, 2),
    0x37: ("CALLDATACOPY", 3, 0, 3),  # + 3 * ceil(size/32) + mem_expansion
    0x38: ("CODESIZE", 0, 1, 2),
    0x39: ("CODECOPY", 3, 0, 3),
    0x3D: ("RETURNDATASIZE", 0, 1, 2),
    0x3E: ("RETURNDATACOPY", 3, 0, 3),
    0x50: ("POP", 1, 0, 2),
    0x51: ("MLOAD", 1, 1, 3),  # + mem_expansion
    0x52: ("MSTORE", 2, 0, 3),  # + mem_expansion
    0x53: ("MSTORE8", 2, 0, 3),  # + mem_expansion
    0x56: ("JUMP", 1, 0, 8),
    0x57: ("JUMPI", 2, 0, 10),
    0x58: ("PC", 0, 1, 2),
    0x59: ("MSIZE", 0, 1, 2),
    0x5A: ("GAS", 0, 1, 2),
    0x5B: ("JUMPDEST", 0, 0, 1),
    0x5E: ("MCOPY", 3, 0, 3),
    0x5F: ("PUSH0", 0, 1, 2),
    0xF3: ("RETURN", 2, 0, 0),  # + mem_expansion
    0xFD: ("REVERT", 2, 0, 0),  # + mem_expansion
    0xFE: ("INVALID", 0, 0, 0),
}
for i in range(1, 33):
    OPCODES[0x5F + i] = (f"PUSH{i}", 0, 1, 3)
for i in range(1, 17):
    OPCODES[0x7F + i] = (f"DUP{i}", i, i + 1, 3)
    OPCODES[0x8F + i] = (f"SWAP{i}", i + 1, i + 1, 3)


def disassemble(code: bytes) -> list[dict]:
    insns = []
    pc = 0
    n = len(code)
    while pc < n:
        b = code[pc]
        if b not in OPCODES:
            raise ValueError(f"Unknown opcode 0x{b:02x} at pc=0x{pc:04x}")
        mnem, pop, push, gas = OPCODES[b]
        if 0x60 <= b <= 0x7F:
            w = b - 0x5F
            imm = int.from_bytes(code[pc + 1 : pc + 1 + w], "big")
            size = 1 + w
        else:
            imm = None
            size = 1
        insns.append(
            {
                "pc": pc,
                "size": size,
                "next_pc": pc + size,
                "opcode": b,
                "mnemonic": mnem,
                "imm": imm,
                "pop": pop,
                "push": push,
                "base_gas": gas,
            }
        )
        pc += size
    return insns


def split_basic_blocks(insns: list[dict]) -> list[dict]:
    terminators = {"STOP", "JUMP", "JUMPI", "RETURN", "REVERT", "INVALID"}
    blocks = []
    cur: list[dict] = []
    for ins in insns:
        if ins["mnemonic"] == "JUMPDEST" and cur:
            blocks.append(cur)
            cur = [ins]
        else:
            cur.append(ins)
        if ins["mnemonic"] in terminators:
            blocks.append(cur)
            cur = []
    if cur:
        blocks.append(cur)

    out = []
    for blk in blocks:
        entry = blk[0]["pc"]
        last = blk[-1]
        static_push_before_jump = blk[-2]["imm"] if len(blk) >= 2 and last["mnemonic"] in ("JUMP", "JUMPI") else None
        out.append(
            {
                "entry_pc": entry,
                "entry_hex": f"0x{entry:04x}",
                "last_pc": last["pc"],
                "end_pc": last["next_pc"],
                "insn_count": len(blk),
                "starts_with_jumpdest": blk[0]["mnemonic"] == "JUMPDEST",
                "terminator": last["mnemonic"],
                "static_target": static_push_before_jump,
                "static_target_hex": f"0x{static_push_before_jump:04x}" if static_push_before_jump is not None else None,
                "fallthrough_pc": last["next_pc"] if last["mnemonic"] not in ("JUMP", "RETURN", "REVERT", "STOP", "INVALID") else None,
                "base_gas_sum": sum(i["base_gas"] for i in blk),
                "keccak_count": sum(1 for i in blk if i["mnemonic"] == "KECCAK256"),
                "calldatacopy_count": sum(1 for i in blk if i["mnemonic"] == "CALLDATACOPY"),
                "insns": blk,
            }
        )
    return out


def main(output: Path = ROOT) -> None:
    hex_str = (output / "artifacts" / "LeanSphincs.deployed.hex").read_text().strip()
    raw = bytes.fromhex(hex_str)
    exec_code = raw[: len(raw) - int.from_bytes(raw[-2:], "big") - 2]  # strip CBOR metadata + its 2-byte length
    insns = disassemble(exec_code)
    blocks = split_basic_blocks(insns)
    out_json = output / "artifacts" / "LeanSphincs.cfg.json"
    out_json.write_text(json.dumps({"insn_count": len(insns), "block_count": len(blocks), "blocks": blocks}, indent=2))
    print(f"Disassembled {len(exec_code)} executable bytes -> {len(insns)} instructions, {len(blocks)} basic blocks.")
    for b in blocks[:25]:
        print(
            f"  BB {b['entry_hex']}..0x{b['end_pc']:04x} ({b['insn_count']:3d} insns, jd={int(b['starts_with_jumpdest'])}, "
            f"term={b['terminator']:7s}, tgt={str(b['static_target_hex']):6s}, kec={b['keccak_count']}, cdc={b['calldatacopy_count']})"
        )
    print("  ...")
    for b in blocks[-15:]:
        print(
            f"  BB {b['entry_hex']}..0x{b['end_pc']:04x} ({b['insn_count']:3d} insns, jd={int(b['starts_with_jumpdest'])}, "
            f"term={b['terminator']:7s}, tgt={str(b['static_target_hex']):6s}, kec={b['keccak_count']}, cdc={b['calldatacopy_count']})"
        )


if __name__ == "__main__":
    main()
