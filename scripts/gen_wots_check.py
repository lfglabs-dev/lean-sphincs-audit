#!/usr/bin/env python3
"""Generate Bridge/Subroutines/WotsCheck{1..4}.lean for wots 0x19f2..0x228d."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Slice module (imports the literal). Bytes live in Bytecode.lean, which WotsSlice imports.
SRC = ROOT / "Bridge/Artifact/WotsSlice.lean"
LIT = ROOT / "Bridge/Artifact/Bytecode.lean"
BASE = 6640
LO, HI = 0x19F2, 0x228D
SLICE = 2208
NFILES = 4

OP1 = {
    0x01: "add", 0x02: "mul", 0x03: "sub", 0x10: "lt", 0x11: "gt",
    0x12: "slt", 0x14: "eq", 0x15: "iszero", 0x16: "and", 0x17: "or",
    0x1a: "byte", 0x1b: "shl", 0x1c: "shr", 0x20: "keccak256",
    0x34: "callvalue", 0x35: "calldataload", 0x36: "calldatasize",
    0x37: "calldatacopy", 0x50: "pop", 0x52: "mstore", 0x56: "jump",
    0x57: "jumpi", 0x5b: "jumpdest", 0x5f: "push0",
}
for k in range(1, 17):
    OP1[0x7F + k] = ("dup", k)
    OP1[0x8F + k] = ("swap", k)
PUSH_OK = {1, 2, 3, 4, 5, 8, 9, 11, 13, 16, 17, 18, 22, 31, 32}


def load():
    text = LIT.read_text()
    i = text.find("def wotsSliceLit")
    j = text.find("]⟩", i)
    hexes = re.findall(r"0x([0-9a-fA-F]{2})", text[i:j])
    bs = bytes(int(h, 16) for h in hexes)
    assert len(bs) == SLICE, len(bs)
    return bs


def disasm(bs):
    reg = bs[LO - BASE: HI - BASE + 1]
    ops, i = [], 0
    while i < len(reg):
        b = reg[i]
        pc = LO + i
        if 0x60 <= b <= 0x7F:
            n = b - 0x5F
            if n not in PUSH_OK:
                raise SystemExit(f"unsupported PUSH{n} at {pc:#x}")
            if i + 1 + n > len(reg):
                raise SystemExit(f"PUSH overrun at {pc:#x}")
            val = int.from_bytes(reg[i + 1:i + 1 + n], "big")
            ops.append((pc, f"push{n}", val, 1 + n, b))
            i += 1 + n
        else:
            spec = OP1.get(b)
            if spec is None:
                raise SystemExit(f"unknown opcode {b:#x} at {pc:#x}")
            if isinstance(spec, tuple):
                kind, k = spec
                if kind == "dup" and k > 13:
                    raise SystemExit(f"dup {k} at {pc:#x}")
                if kind == "swap" and k > 7:
                    raise SystemExit(f"swap {k} at {pc:#x}")
                ops.append((pc, kind, k, 1, b))
            else:
                ops.append((pc, spec, None, 1, b))
            i += 1
    assert LO + sum(o[3] for o in ops) - 1 == HI
    return ops


def blocks_of(ops):
    blocks, cur = [], []
    for o in ops:
        if o[1] == "jumpdest" and cur:
            blocks.append(cur)
            cur = [o]
        else:
            cur.append(o)
            if o[1] in ("jump", "jumpi"):
                blocks.append(cur)
                cur = []
    if cur:
        blocks.append(cur)
    return blocks


def straight(block):
    """Drop a terminal JUMP/JUMPI; keep everything else."""
    if block[-1][1] in ("jump", "jumpi"):
        return block[:-1]
    return block


def sym(op):
    pc, name, val, width, _ = op
    if name.startswith("push") and name != "push0":
        return f".{name} ⟨0x{val:x}⟩"
    if name in ("dup", "swap"):
        return f".{name} {val}"
    return f".{name}"


def fmt_list(ops, indent="  "):
    parts = [sym(o) for o in ops]
    lines, cur, n = [], [], 0
    for p in parts:
        cur.append(p)
        n += len(p) + 2
        if n > 100:
            lines.append(indent + ", ".join(cur) + ",")
            cur, n = [], 0
    if cur:
        lines.append(indent + ", ".join(cur))
    body = "\n".join(lines)
    if body.endswith(","):
        body = body[:-1]
    return "[ " + body.lstrip() + " ]"


def argn(byte):
    if 0x60 <= byte <= 0x7F:
        return byte - 0x5F
    return 0


HEADER = """\
import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.WotsCheck{n}
"""

HELPERS = """\
theorem blockWidth_append (l1 l2 : List SymOp) :
    blockWidth (l1 ++ l2) = blockWidth l1 + blockWidth l2 := by
  induction l1 generalizing l2 with
  | nil => simp [blockWidth]
  | cons op rest ih => simp [blockWidth, ih]; omega

theorem blockWidth_take_le (l : List SymOp) : ∀ j, blockWidth (l.take j) ≤ blockWidth l := by
  induction l with
  | nil => intro j; simp [blockWidth]
  | cons a as ih =>
    intro j
    cases j with
    | zero => simp [blockWidth]
    | succ k =>
      have h : (a :: as).take k.succ = a :: as.take k := by rfl
      rw [h]
      simp [blockWidth]
      have := ih k
      omega

theorem decode_append_left_tight (a b : ByteArray) (pc : UInt256)
    (hlt : pc.toNat < a.size) (ha : a.size < 2 ^ 64)
    (hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      a.get? pc.toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨ pc.toNat + 1 + argOnNBytesOfInstr instr ≤ a.size) :
    decode (a ++ b) pc = decode a pc := by
  unfold decode
  rw [byteArray_get?_append_left a b pc.toNat hlt]
  cases hget : a.get? pc.toNat with
  | none => simp [ByteArray.get?, hlt] at hget
  | some byte =>
    cases hparse : parseInstr byte with
    | none => simp only [hparse, Bind.bind, Option.bind]
    | some instr =>
      simp only [hparse, Bind.bind, Option.bind]
      have hw := argOnNBytesOfInstr_le instr
      split
      · rfl
      · have hrng : pc.toNat.succ + argOnNBytesOfInstr instr ≤ a.size := by
          rcases hbyte byte instr hget hparse with hz | hr
          · omega
          · omega
        congr 2
        unfold ByteArray.extract'
        have hb1 : pc.toNat.succ < 2 ^ 64 := by omega
        have hb2 : pc.toNat.succ + argOnNBytesOfInstr instr < 2 ^ 64 := by omega
        simp only [hb1, hb2, decide_true, Bool.and_self, ite_true]
        rw [byteArray_extract_append_left a b _ _ hrng]

theorem checkCode_append_split (code : ByteArray) (pc : Nat) (xs ys : List SymOp) :
    checkCode code pc (xs ++ ys) =
      (checkCode code pc xs && checkCode code (pc + blockWidth xs) ys) := by
  induction xs generalizing pc with
  | nil => simp [checkCode, blockWidth]
  | cons op rest ih =>
    simp only [checkCode, blockWidth, List.cons_append]
    rw [ih (pc + op.pcDelta)]
    ac_rfl

theorem checkCode_append_left_tight (a b : ByteArray) (ha : a.size < 2 ^ 64) :
    ∀ (pc : Nat) (ops : List SymOp),
      (∀ (i : Nat), i < ops.length →
        pc + blockWidth (ops.take (i + 1)) ≤ a.size) →
      (∀ (i : Nat), i < ops.length →
        ∀ (byte : UInt8) (instr : Operation .EVM),
          a.get? (pc + blockWidth (ops.take i)) = some byte →
          parseInstr byte = some instr →
          argOnNBytesOfInstr instr = 0 ∨
            pc + blockWidth (ops.take i) + 1 + argOnNBytesOfInstr instr ≤ a.size) →
      checkCode (a ++ b) pc ops = checkCode a pc ops := by
  intro pc ops
  induction ops generalizing pc with
  | nil => intro _ _; rfl
  | cons op rest ih =>
    intro hfit hbyte
    simp only [checkCode] at ⊢
    have hlt : pc < a.size := by
      have h0 := hfit 0 (by simp)
      simp [blockWidth, List.take] at h0
      have hpos : 0 < op.pcDelta := by cases op <;> simp [SymOp.pcDelta]
      omega
    have hpcToNat : (UInt256.ofNat pc).toNat = pc := by
      change (BitVec.ofNat 256 pc).toNat = pc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbr : decode (a ++ b) (UInt256.ofNat pc) = decode a (UInt256.ofNat pc) := by
      refine decode_append_left_tight a b (UInt256.ofNat pc) ?_ ha ?_
      · rwa [hpcToNat]
      · intro byte instr hget hparse
        have hget' : a.get? pc = some byte := by rwa [← hpcToNat]
        have hpos : pc + blockWidth ((op :: rest).take 0) = pc := by simp [blockWidth]
        have hb := hbyte 0 (by simp) byte instr (by rwa [hpos]) hparse
        rw [hpos] at hb
        simpa [hpcToNat] using hb
    rw [hbr]
    rw [ih (pc + op.pcDelta)
      (fun i hi => by
        have := hfit (i + 1) (by simp at hi ⊢; omega)
        rw [show (i + 1 : Nat) = i.succ from (Nat.succ_eq_add_one i).symm] at this
        simp [blockWidth, List.take] at this
        omega)
      (fun i hi byte instr hget hparse => by
        have hpos : pc + blockWidth ((op :: rest).take (i + 1)) =
            (pc + op.pcDelta) + blockWidth (rest.take i) := by
          rw [show (i + 1 : Nat) = i.succ from (Nat.succ_eq_add_one i).symm]
          simp [blockWidth, List.take]
          omega
        have hb := hbyte (i + 1) (by simp at hi ⊢; omega) byte instr
          (by rw [hpos]; exact hget) hparse
        rw [hpos] at hb
        exact hb)]
"""


def check_half(idx, ops, rel, half):
    """Prove checkCode on the slice for ops[lo:hi], then the caller joins halves."""
    name = f"wotsChunk{idx}"
    lo = 0 if half == 0 else len(ops) // 2
    hi = len(ops) // 2 if half == 0 else len(ops)
    sub = ops[lo:hi]
    off = sum(o[3] for o in ops[:lo])
    pc = rel + off
    th = f"checkCode_{name}_h{half}"
    lines = []
    lines.append(f"theorem {th} : checkCode wotsSliceLit {pc} (List.take {hi - lo} ({name}.drop {lo})) = true := by")
    lines.append(f"  have hdrop : List.take {hi - lo} ({name}.drop {lo}) =")
    # concrete list so decide does not unfold the whole def through drop/take
    lines.append(f"      {fmt_list(sub, indent='    ')} := by decide")
    lines.append(f"  rw [hdrop]")
    lines.append(f"  decide")
    return "\n".join(lines) + "\n"

def check_thm(idx, ops, rel, safe):
    name = f"wotsChunk{idx}"
    # Near the end of the 2208-byte slice a single `decide` on the whole
    # block exceeds the 6 GiB kernel cap. Split those proofs in half.
    end = ops[-1][0] + ops[-1][3] - 1
    if rel >= 1200 and len(ops) >= 8:
        return check_thm_split(idx, ops, rel, tight=end + 33 > BASE + SLICE)

    if safe:
        return f"""\
theorem checkCode_{name} : checkCode deployedBytecode {ops[0][0]} {name} = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) {ops[0][0]} {name}
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : {ops[0][0]} - wotsPre.size = {rel} := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost {rel} {name}
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide
"""
    return check_thm_body(idx, ops, rel)

def check_thm_split(idx, ops, rel, tight=False):
    name = f"wotsChunk{idx}"
    mid = len(ops) // 2
    off = sum(o[3] for o in ops[:mid])
    width = sum(o[3] for o in ops)
    parts = [check_half(idx, ops, rel, 0), check_half(idx, ops, rel, 1)]
    lines = []
    lines.append(f"theorem checkCode_{name} : checkCode deployedBytecode {ops[0][0]} {name} = true := by")
    lines.append(f"  have hsz : wotsSliceLit.size = {SLICE} := WotsSlice.wotsSliceLit_size")
    lines.append(f"  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega")
    lines.append(f"  have hsplit := WotsSlice.deployedBytecode_wots_split")
    lines.append(f"  rw [hsplit.1]")
    lines.append(f"  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by")
    lines.append(f"        simp only [ByteArray.append_assoc]]")
    lines.append(f"  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) {ops[0][0]} {name}")
    lines.append(f"        (by rw [wotsPre_size]; omega) (by decide)]")
    lines.append(f"  have hpc : {ops[0][0]} - wotsPre.size = {rel} := by decide")
    lines.append(f"  rw [hpc]")
    lines.append(f"  have hjoin : {name} = List.take {mid} {name} ++ List.drop {mid} {name} := by decide")
    lines.append(f"  rw [hjoin]")
    lines.append(f"  have hsuf : checkCode (wotsSliceLit ++ wotsPost) {rel} (List.take {mid} {name} ++ List.drop {mid} {name})")
    lines.append(f"      = checkCode wotsSliceLit {rel} (List.take {mid} {name} ++ List.drop {mid} {name}) := by")
    if not tight:
        lines.append(f"    refine checkCode_append_left wotsSliceLit wotsPost {rel}")
        lines.append(f"      (List.take {mid} {name} ++ List.drop {mid} {name}) ?_ hlt64")
        lines.append(f"    have hbw : blockWidth (List.take {mid} {name} ++ List.drop {mid} {name}) = {width} := by decide")
        lines.append(f"    rw [hbw, hsz]; omega")
    else:
        # past the 33-byte slack: discharge the per-byte obligation one opcode at a time
        lines.append(f"    refine checkCode_append_left_tight wotsSliceLit wotsPost hlt64 {rel}")
        lines.append(f"      (List.take {mid} {name} ++ List.drop {mid} {name}) ?_ ?_")
        lines.append(f"    · intro i hi")
        lines.append(f"      have hbw : blockWidth ((List.take {mid} {name} ++ List.drop {mid} {name}).take (i + 1)) ≤ {width} := by")
        lines.append(f"        have := blockWidth_take_le (List.take {mid} {name} ++ List.drop {mid} {name}) (i + 1)")
        lines.append(f"        have hb : blockWidth (List.take {mid} {name} ++ List.drop {mid} {name}) = {width} := by decide")
        lines.append(f"        omega")
        lines.append(f"      rw [hsz]; omega")
        lines.append(f"    · intro i hi byte instr hget hparse")
        lines.append(f"      have hlen : (List.take {mid} {name} ++ List.drop {mid} {name}).length = {len(ops)} := by decide")
        lines.append(f"      rw [hlen] at hi")
        lines.append(f"      interval_cases i")
        positions = []
        offp = 0
        for o in ops:
            positions.append(offp)
            offp += o[3]
        for k, o in enumerate(ops):
            pos = rel + positions[k]
            byte = o[4]
            an = argn(byte)
            tag = "Or.inl" if an == 0 else "Or.inr"
            lines.append(f"      · have hpos : {rel} + blockWidth ((List.take {mid} {name} ++ List.drop {mid} {name}).take {k}) = {pos} := by decide")
            lines.append(f"        rw [hpos] at hget")
            lines.append(f"        have hb : wotsSliceLit.get? {pos} = some {byte:#x} := by decide")
            lines.append(f"        rw [hb] at hget")
            lines.append(f"        injection hget with h1")
            lines.append(f"        rw [← h1] at hparse")
            lines.append(f"        injection hparse with h2")
            lines.append(f"        rw [← h2]")
            lines.append(f"        exact {tag} (by decide)")
    lines.append(f"  rw [hsuf]")
    lines.append(f"  rw [checkCode_append_split wotsSliceLit {rel} (List.take {mid} {name}) (List.drop {mid} {name})]")
    lines.append(f"  have h0 := checkCode_{name}_h0")
    lines.append(f"  have h1 := checkCode_{name}_h1")
    lines.append(f"  have htake : List.take {mid} ({name}.drop 0) = List.take {mid} {name} := by decide")
    lines.append(f"  rw [htake] at h0")
    lines.append(f"  have hpc2 : {rel} + blockWidth (List.take {mid} {name}) = {rel + off} := by decide")
    lines.append(f"  rw [← hpc2] at h1")
    lines.append(f"  have hdrop : List.take {len(ops) - mid} ({name}.drop {mid}) = List.drop {mid} {name} := by decide")
    lines.append(f"  rw [hdrop] at h1")
    lines.append(f"  simp [h0, h1]")
    return "\n".join(parts) + "\n" + "\n".join(lines) + "\n"

def check_thm_body(idx, ops, rel):
    name = f"wotsChunk{idx}"
    # tight: prefix of ops whose immediate stays ≤ SLICE-33, rest case-split
    positions = []
    off = 0
    for o in ops:
        positions.append(off)
        off += o[3]
    width = off
    cut = 0
    for k, o in enumerate(ops):
        if rel + positions[k] + 1 + argn(o[4]) <= SLICE - 33:
            cut = k + 1
        else:
            break
    # every op at index < cut is covered by the 32-byte slack bound
    lines = []
    lines.append(f"theorem checkCode_{name} : checkCode deployedBytecode {ops[0][0]} {name} = true := by")
    lines.append(f"  have hsz : wotsSliceLit.size = {SLICE} := WotsSlice.wotsSliceLit_size")
    lines.append(f"  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega")
    lines.append(f"  have hfit : ∀ (i : Nat), i < {name}.length →")
    lines.append(f"      {rel} + blockWidth ({name}.take (i + 1)) ≤ wotsSliceLit.size := by")
    lines.append(f"    intro i hi")
    lines.append(f"    have hbw : blockWidth ({name}.take (i + 1)) ≤ blockWidth {name} :=")
    lines.append(f"      blockWidth_take_le {name} (i + 1)")
    lines.append(f"    have hbwc : blockWidth {name} = {width} := by decide")
    lines.append(f"    omega")
    lines.append(f"  have hbyte : ∀ (i : Nat), i < {name}.length →")
    lines.append(f"      ∀ (byte : UInt8) (instr : Operation .EVM),")
    lines.append(f"        wotsSliceLit.get? ({rel} + blockWidth ({name}.take i)) = some byte →")
    lines.append(f"        parseInstr byte = some instr →")
    lines.append(f"        argOnNBytesOfInstr instr = 0 ∨")
    lines.append(f"          {rel} + blockWidth ({name}.take i) + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by")
    lines.append(f"    intro i hi")
    lines.append(f"    have hlen : {name}.length = {len(ops)} := by decide")
    lines.append(f"    rw [hlen] at hi")
    if cut == len(ops):
        lines.append(f"    intro byte instr hget hparse")
        lines.append(f"    refine Or.inr ?_")
        lines.append(f"    have hp : {rel} + blockWidth ({name}.take i) + 33 ≤ wotsSliceLit.size := by")
        lines.append(f"      have hbw := blockWidth_take_le {name} i")
        lines.append(f"      have hbwc : blockWidth {name} = {width} := by decide")
        lines.append(f"      rw [hsz]; omega")
        lines.append(f"    have hw := argOnNBytesOfInstr_le instr")
        lines.append(f"    omega")
    elif cut == 0:
        lines.append(f"    interval_cases i")
        for k in range(len(ops)):
            pos = rel + positions[k]
            byte = ops[k][4]
            an = argn(byte)
            tag = "Or.inl" if an == 0 else "Or.inr"
            lines.append(f"    · intro byte instr hget hparse")
            lines.append(f"      have hpos : {rel} + blockWidth ({name}.take {k}) = {pos} := by decide")
            lines.append(f"      rw [hpos] at hget")
            lines.append(f"      have hb : wotsSliceLit.get? {pos} = some {byte:#x} := by decide")
            lines.append(f"      rw [hb] at hget")
            lines.append(f"      injection hget with h1")
            lines.append(f"      rw [← h1] at hparse")
            lines.append(f"      injection hparse with h2")
            lines.append(f"      rw [← h2]")
            lines.append(f"      exact {tag} (by decide)")
    else:
        bound = rel + positions[cut - 1]
        lines.append(f"    by_cases hic : i < {cut}")
        lines.append(f"    · intro byte instr hget hparse")
        lines.append(f"      refine Or.inr ?_")
        lines.append(f"      have hp : {rel} + blockWidth ({name}.take i) ≤ {bound} := by")
        lines.append(f"        have h1 : blockWidth ({name}.take i) ≤ blockWidth ({name}.take {cut - 1}) := by")
        lines.append(f"          have h2 : {name}.take i = ({name}.take {cut - 1}).take i := by")
        lines.append(f"            rw [List.take_take]; congr 1; omega")
        lines.append(f"          rw [h2]")
        lines.append(f"          exact blockWidth_take_le ({name}.take {cut - 1}) i")
        lines.append(f"        have h3 : blockWidth ({name}.take {cut - 1}) = {positions[cut - 1]} := by decide")
        lines.append(f"        omega")
        lines.append(f"      have hw := argOnNBytesOfInstr_le instr")
        lines.append(f"      omega")
        lines.append(f"    · have hlo : {cut} ≤ i := by omega")
        lines.append(f"      interval_cases i")
        for k in range(cut, len(ops)):
            pos = rel + positions[k]
            byte = ops[k][4]
            an = argn(byte)
            tag = "Or.inl" if an == 0 else "Or.inr"
            lines.append(f"      · intro byte instr hget hparse")
            lines.append(f"        have hpos : {rel} + blockWidth ({name}.take {k}) = {pos} := by decide")
            lines.append(f"        rw [hpos] at hget")
            lines.append(f"        have hb : wotsSliceLit.get? {pos} = some {byte:#x} := by decide")
            lines.append(f"        rw [hb] at hget")
            lines.append(f"        injection hget with h1")
            lines.append(f"        rw [← h1] at hparse")
            lines.append(f"        injection hparse with h2")
            lines.append(f"        rw [← h2]")
            lines.append(f"        exact {tag} (by decide)")
    lines.append(f"  have hsplit := WotsSlice.deployedBytecode_wots_split")
    lines.append(f"  rw [hsplit.1]")
    lines.append(f"  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by")
    lines.append(f"        simp only [ByteArray.append_assoc]]")
    lines.append(f"  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) {ops[0][0]} {name}")
    lines.append(f"        (by rw [wotsPre_size]; omega) (by decide)]")
    lines.append(f"  have hpc : {ops[0][0]} - wotsPre.size = {rel} := by decide")
    lines.append(f"  rw [hpc]")
    lines.append(f"  rw [checkCode_append_left_tight wotsSliceLit wotsPost hlt64 {rel} {name} hfit hbyte]")
    lines.append(f"  decide")
    return "\n".join(lines) + "\n"


def jump_thm(op):
    pc, name, _, _, byte = op
    rel = pc - BASE
    which = "JUMPI" if name == "jumpi" else "JUMP"
    return f"""\
theorem decode_wots_{pc:04x} :
    decode deployedBytecode ⟨{pc:#x}⟩ = some (.StackMemFlow .{which}, .none) := by
  have hsz : wotsSliceLit.size = {SLICE} := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨{pc:#x}⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨{pc:#x}⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨{pc:#x}⟩ : UInt256).toNat - wotsPre.size = {rel} := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat {rel} : UInt256).toNat = {rel} := by
    change (BitVec.ofNat 256 {rel}).toNat = {rel}
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat {rel} : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat {rel}).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat {rel}).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? {rel} = some {byte:#x} := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat {rel}) hlt hlt64 hbyte]
  decide
"""


def main():
    bs = load()
    blocks = blocks_of(disasm(bs))
    items = []  # ('check', idx, ops, rel, safe) | ('jump', op)
    for i, b in enumerate(blocks):
        body = straight(b)
        if not body:
            raise SystemExit(f"empty straight block {i}")
        rel = body[0][0] - BASE
        end = body[-1][0] + body[-1][3] - 1
        safe = end + 33 <= BASE + SLICE
        items.append(("check", i, body, rel, safe))
        if b[-1][1] in ("jump", "jumpi"):
            items.append(("jump", b[-1]))
    print(f"blocks {len(blocks)} items {len(items)} "
          f"jumps {sum(1 for it in items if it[0]=='jump')}")
    # split into 4 files of ~equal item counts; helpers live in file 1
    sizes = [0] * NFILES
    target = (len(items) + NFILES - 1) // NFILES
    groups = [[] for _ in range(NFILES)]
    k = 0
    for it in items:
        if len(groups[k]) >= target and k < NFILES - 1:
            k += 1
        groups[k].append(it)
    for fi, group in enumerate(groups, 1):
        out = [HEADER.format(n=fi), HELPERS]
        for it in group:
            if it[0] == "check":
                _, idx, body, rel, safe = it
                out.append(f"def wotsChunk{idx} : List SymOp :=\n  {fmt_list(body)}\n")
                out.append(check_thm(idx, body, rel, safe))
            else:
                out.append(jump_thm(it[1]))
        # axiom prints for every decl in this file
        names = ["blockWidth_append", "blockWidth_take_le",
                 "decode_append_left_tight", "checkCode_append_left_tight"]
        for it in group:
            if it[0] == "check":
                names.append(f"checkCode_wotsChunk{it[1]}")
                body, rel = it[2], it[3]
                end = body[-1][0] + body[-1][3] - 1
                if rel >= 1200 and len(body) >= 8:
                    names.append(f"checkCode_wotsChunk{it[1]}_h0")
                    names.append(f"checkCode_wotsChunk{it[1]}_h1")
            else:
                names.append(f"decode_wots_{it[1][0]:04x}")
        ns = f"Bridge.Subroutines.WotsCheck{fi}"
        out.append(f"end {ns}\n")
        for n in names:
            out.append(f"#print axioms {ns}.{n}")
        path = ROOT / f"Bridge/Subroutines/WotsCheck{fi}.lean"
        open(path, "w").write("\n".join(out) + "\n")
        print(path, "items", len(group), "bytes", sum(len(x) for x in out))


if __name__ == "__main__":
    main()
