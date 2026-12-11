#!/usr/bin/env python3
"""Generate Bridge/Subroutines/ChainCheck{1..4}.lean covering chain 0x0376..0x19f1."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIT = ROOT / "Bridge/Artifact/Bytecode.lean"
CHAIN_LO, CHAIN_HI = 886, 6641
LO_BASE, LO_SIZE = 880, 2880
HI_BASE, HI_SIZE = 3760, 2880
WOTS_BASE, WOTS_SIZE = 6640, 2208
BOUNDARY = 3760
NFILES = 4
SUB_MAX = 12  # max ops per leaf `decide` call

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


def grab(text, name):
    i = text.find(f"def {name}")
    j = text.find("]⟩", i)
    hexes = re.findall(r"0x([0-9a-fA-F]{2})", text[i:j])
    return bytes(int(h, 16) for h in hexes)


def load():
    text = LIT.read_text()
    lo, hi, wots = grab(text, "chainLoSliceLit"), grab(text, "chainHiSliceLit"), grab(text, "wotsSliceLit")
    assert (len(lo), len(hi), len(wots)) == (LO_SIZE, HI_SIZE, WOTS_SIZE)
    full = lo + hi + wots
    reg = full[CHAIN_LO - LO_BASE: CHAIN_HI - LO_BASE + 1]
    assert len(reg) == CHAIN_HI - CHAIN_LO + 1
    return reg


def disasm(reg):
    ops, i = [], 0
    while i < len(reg):
        b = reg[i]
        pc = CHAIN_LO + i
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
    assert ops[-1][0] + ops[-1][3] - 1 == CHAIN_HI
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
    if block[-1][1] in ("jump", "jumpi"):
        return block[:-1]
    return list(block)


def sym(op):
    _pc, name, val, _w, _b = op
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
    return byte - 0x5F if 0x60 <= byte <= 0x7F else 0


def straddles(op):
    return op[0] < BOUNDARY < op[0] + op[3]


def region_of(ops):
    if any(straddles(o) for o in ops):
        return "bridge"
    if ops[-1][0] + ops[-1][3] <= BOUNDARY:
        return "lo"
    if ops[0][0] >= BOUNDARY:
        return "hi"
    raise SystemExit("mixed region without a straddling opcode")


def slice_of(region):
    if region == "lo":
        return dict(lit="chainLoSliceLit", post="chainLoPost", pre="chainLoPre",
                    size_thm="ChainSliceLo.chainLoSliceLit_size",
                    split="ChainSliceLo.deployedBytecode_chainLo_split",
                    base=LO_BASE, size=LO_SIZE)
    if region == "hi":
        return dict(lit="chainHiSliceLit", post="chainHiPost", pre="chainHiPre",
                    size_thm="ChainSliceHi.chainHiSliceLit_size",
                    split="ChainSliceHi.deployedBytecode_chainHi_split",
                    base=HI_BASE, size=HI_SIZE)
    if region == "wots":
        return dict(lit="wotsSliceLit", post="wotsPost", pre="wotsPre",
                    size_thm="WotsSlice.wotsSliceLit_size",
                    split="WotsSlice.deployedBytecode_wots_split",
                    base=WOTS_BASE, size=WOTS_SIZE)
    raise SystemExit(region)


HEADER = """\
import Bridge.Artifact.ChainSliceLo
import Bridge.Artifact.ChainSliceHi
import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.ChainCheck{n}
"""


def emit_helpers(need_bridge=False):
    base = """\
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
    if not need_bridge:
        return base
    bridge_helpers = """
theorem byteArray_extract_split (ba : ByteArray) (s m e : Nat)
    (h1 : s ≤ m) (h2 : m ≤ e) (h3 : e ≤ ba.size) :
    ba.extract s e = ba.extract s m ++ ba.extract m e := by
  apply ByteArray.ext
  apply Array.ext
  · change (ba.extract s e).size = (ba.extract s m ++ ba.extract m e).size
    simp [ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have hsz1 : i < (ba.extract s e).size := hi1
    have hsz2 : i < (ba.extract s m ++ ba.extract m e).size := hi2
    have hszL : (ba.extract s m).size = m - s := by simp [ByteArray.size_extract]; omega
    have hszR : (ba.extract m e).size = e - m := by simp [ByteArray.size_extract]; omega
    change (ba.extract s e)[i]'hsz1 = (ba.extract s m ++ ba.extract m e)[i]'hsz2
    rw [ByteArray.getElem_extract]
    by_cases hlt : i < m - s
    · rw [ByteArray.getElem_append_left (by omega)]
      rw [ByteArray.getElem_extract]
    · rw [ByteArray.getElem_append_right (by omega)]
      rw [ByteArray.getElem_extract]
      congr 1; omega

theorem deployedBytecode_extract_chain_bridge (s e : Nat)
    (hs1 : 880 ≤ s) (hs2 : s ≤ 3760) (he1 : 3760 ≤ e) (he2 : e ≤ 3760 + 2880) :
    deployedBytecode.extract s e =
      chainLoSliceLit.extract (s - 880) 2880 ++
        chainHiSliceLit.extract 0 (e - 3760) := by
  have hloSplit := ChainSliceLo.deployedBytecode_chainLo_split
  have hhiSplit := ChainSliceHi.deployedBytecode_chainHi_split
  have hloSz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hhiSz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hdbSz : e ≤ deployedBytecode.size := by
    rw [hhiSplit.1, ByteArray.size_append, ByteArray.size_append, hhiSplit.2, hhiSz]; omega
  rw [byteArray_extract_split deployedBytecode s 3760 e hs2 he1 hdbSz]
  congr 1
  · rw [hloSplit.1]
    rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost =
          chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by simp only [ByteArray.append_assoc]]
    rw [byteArray_extract_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) s 3760
          (by rw [hloSplit.2]; omega)]
    rw [hloSplit.2]
    rw [byteArray_extract_append_left chainLoSliceLit chainLoPost (s - 880) (3760 - 880)
          (by omega)]
  · rw [hhiSplit.1]
    rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost =
          chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by simp only [ByteArray.append_assoc]]
    rw [byteArray_extract_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 3760 e
          (by rw [hhiSplit.2])]
    rw [hhiSplit.2]
    rw [show 3760 - 3760 = 0 by rfl]
    rw [byteArray_extract_append_left chainHiSliceLit chainHiPost 0 (e - 3760)
          (by omega)]
"""
    return base + bridge_helpers


def positions_of(ops):
    out, off = [], 0
    for o in ops:
        out.append(off)
        off += o[3]
    return out, off


def emit_subchunks(prefix, expr, ops, rel, lit):
    """Split `ops` into <= SUB_MAX slices (and <= 1 PUSH32 per leaf `decide` to keep kernel RAM small)."""
    def push32_count(sub):
        return sum(1 for o in sub if o[3] > 8)
    n = len(ops)
    if n <= SUB_MAX and push32_count(ops) <= 1:
        return [], [f"  decide"], []
    slices = []
    i = 0
    while i < n:
        j = i
        p32 = 0
        while j < n and (j - i) < SUB_MAX:
            is_big = ops[j][3] > 8
            if is_big and p32 >= 1 and j > i:
                break
            if is_big:
                p32 += 1
            j += 1
        slices.append((i, j))
        i = j
    thms = []
    sub_names = []
    for k, (lo, hi) in enumerate(slices):
        sub = ops[lo:hi]
        off = sum(o[3] for o in ops[:lo])
        tname = f"{prefix}_s{k}"
        sub_names.append(tname)
        thms.append("\n".join([
            f"theorem {tname} : checkCode {lit} {rel + off} {fmt_list(sub, indent='    ')} = true := by",
            "  decide",
            "",
        ]))
    # Combine inside caller theorem via right-associated ++
    proof = []
    # Express `expr` as s0 ++ (s1 ++ (...))
    def build_concat(k):
        lo, hi = slices[k]
        s = fmt_list(ops[lo:hi], indent="    ")
        if k == len(slices) - 1:
            return s
        return f"({s} ++ {build_concat(k + 1)})"

    proof.append(f"  have hsplit_ops : {expr} = {build_concat(0)} := by rfl")
    proof.append("  rw [hsplit_ops]")
    cur_rel = rel
    for k in range(len(slices) - 1):
        lo, hi = slices[k]
        w = sum(o[3] for o in ops[lo:hi])
        proof.append("  rw [checkCode_append_split]")
        proof.append(f"  rw [{sub_names[k]}, Bool.true_and]")
        proof.append(f"  rw [show {cur_rel} + blockWidth {fmt_list(ops[lo:hi], indent='    ')} = {cur_rel + w} by rfl]")
        cur_rel += w
    proof.append(f"  exact {sub_names[-1]}")
    return thms, proof, sub_names


def prove_on_slice(name, expr, ops, pc0, S, tight, thm_prefix):
    """Prove `checkCode deployedBytecode pc0 expr = true` where `ops` lies inside slice `S`."""
    rel = pc0 - S["base"]
    width = sum(o[3] for o in ops)
    sub_thms, sub_proof, sub_names = emit_subchunks(thm_prefix, expr, ops, rel, S["lit"])
    lines = [
        f"  have hsz : {S['lit']}.size = {S['size']} := {S['size_thm']}",
        f"  have hlt64 : {S['lit']}.size < 2 ^ 64 := by omega",
        f"  have hsplit := {S['split']}",
        "  rw [hsplit.1]",
        f"  rw [show {S['pre']} ++ {S['lit']} ++ {S['post']} = {S['pre']} ++ ({S['lit']} ++ {S['post']}) by",
        "        simp only [ByteArray.append_assoc]]",
        f"  rw [checkCode_append_right {S['pre']} ({S['lit']} ++ {S['post']}) {pc0} {expr}",
        f"        (by have := {S['pre']}_size; omega) (by decide)]",
        f"  have hpc : {pc0} - {S['pre']}.size = {rel} := by rw [{S['pre']}_size]",
        "  rw [hpc]",
    ]
    if not tight:
        lines += [
            f"  rw [checkCode_append_left {S['lit']} {S['post']} {rel} {expr}",
            f"        (by rw [{S['size_thm']}]; decide) hlt64]",
        ]
    else:
        pos, _ = positions_of(ops)
        lines += [
            f"  have hfit : ∀ i, i < {expr}.length → {rel} + blockWidth ({expr}.take (i + 1)) ≤ {S['lit']}.size := by",
            "    intro i hi",
            f"    have hbw := blockWidth_take_le {expr} (i + 1)",
            f"    have hb : blockWidth {expr} = {width} := by decide",
            "    omega",
            f"  have hbyte : ∀ i, i < {expr}.length → ∀ byte instr,",
            f"      {S['lit']}.get? ({rel} + blockWidth ({expr}.take i)) = some byte →",
            "      parseInstr byte = some instr →",
            "      argOnNBytesOfInstr instr = 0 ∨",
            f"        {rel} + blockWidth ({expr}.take i) + 1 + argOnNBytesOfInstr instr ≤ {S['lit']}.size := by",
            "    intro i hi byte instr hget hparse",
            f"    have hlen : {expr}.length = {len(ops)} := by decide",
            "    rw [hlen] at hi",
        ]
        # For ops whose offset + 33 <= S['size'], we don't even need to inspect the byte!
        # Since i < safe_cut implies i <= safe_cut - 1, bound blockWidth (take i) by blockWidth (take (safe_cut - 1)).
        safe_cut = None
        for k, o in enumerate(ops):
            if rel + pos[k] + 33 > S["size"]:
                safe_cut = k
                break
        if safe_cut is not None and safe_cut > 0:
            last_safe = safe_cut - 1
            lines += [
                f"    by_cases hlt_i : i < {safe_cut}",
                f"    · have hle : blockWidth ({expr}.take i) ≤ blockWidth ({expr}.take {last_safe}) := by",
                f"        have : {expr}.take i = ({expr}.take {last_safe}).take i := by",
                "          rw [List.take_take, Nat.min_eq_left (by omega)]",
                "        rw [this]; exact blockWidth_take_le _ i",
                f"      have hbwc : blockWidth ({expr}.take {last_safe}) = {pos[last_safe]} := by decide",
                "      have hw := argOnNBytesOfInstr_le instr",
                "      exact Or.inr (by omega)",
                f"    · have hge_i : {safe_cut} ≤ i := by omega",
                "      interval_cases i",
            ]
            for k in range(safe_cut, len(ops)):
                o = ops[k]
                p = rel + pos[k]
                an = argn(o[4])
                tag = "Or.inl" if an == 0 else "Or.inr"
                tac = "by decide" if an == 0 else "by rw [hsz]; decide"
                lines += [
                    f"      · have hpos : {rel} + blockWidth ({expr}.take {k}) = {p} := by decide",
                    "        rw [hpos] at hget",
                    f"        have hb : {S['lit']}.get? {p} = some {o[4]:#x} := by decide",
                    "        rw [hb] at hget",
                    "        injection hget with h1",
                    "        rw [← h1] at hparse",
                    "        injection hparse with h2",
                    "        rw [← h2]",
                    f"        exact {tag} ({tac})",
                ]
        else:
            lines.append("    interval_cases i")
            for k, o in enumerate(ops):
                p = rel + pos[k]
                an = argn(o[4])
                tag = "Or.inl" if an == 0 else "Or.inr"
                tac = "by decide" if an == 0 else "by rw [hsz]; decide"
                lines += [
                    f"    · have hpos : {rel} + blockWidth ({expr}.take {k}) = {p} := by decide",
                    "      rw [hpos] at hget",
                    f"      have hb : {S['lit']}.get? {p} = some {o[4]:#x} := by decide",
                    "      rw [hb] at hget",
                    "      injection hget with h1",
                    "      rw [← h1] at hparse",
                    "      injection hparse with h2",
                    "      rw [← h2]",
                    f"      exact {tag} ({tac})",
                ]
        lines.append(f"  rw [checkCode_append_left_tight {S['lit']} {S['post']} hlt64 {rel} {expr} hfit hbyte]")
    lines += sub_proof
    return sub_thms, lines, sub_names


def check_thm(idx, ops):
    region = region_of(ops)
    name = f"chainChunk{idx}"
    pc0 = ops[0][0]
    if region == "bridge":
        return check_bridge(idx, ops)
    S = slice_of(region)
    rel = pc0 - S["base"]
    width = sum(o[3] for o in ops)
    # Note: if chunk 30 ends at 6641 while chainHiSliceLit ends at 6640, last op (swap 1 at 6640) is in wots!
    if rel + width > S["size"]:
        # Split into in-slice prefix + wots suffix
        k = next(i for i, o in enumerate(ops) if o[0] >= WOTS_BASE)
        pre, suf = ops[:k], ops[k:]
        assert pre[-1][0] + pre[-1][3] <= WOTS_BASE
        assert suf[0][0] >= WOTS_BASE
        wpre = sum(o[3] for o in pre)
        S_wots = slice_of("wots")
        pre_rel = pre[0][0] - S["base"]
        pre_tight = pre_rel + wpre + 33 > S["size"]
        pre_sub_thms, pre_lines, pre_sub_names = prove_on_slice(
            name, f"{name}_pre", pre, pre[0][0], S, pre_tight, f"checkCode_{name}_pre")
        suf_sub_thms, suf_lines, suf_sub_names = prove_on_slice(
            name, f"{name}_suf", suf, suf[0][0], S_wots, False, f"checkCode_{name}_suf")
        out = []
        out.append(f"def {name}_pre : List SymOp :=\n  {fmt_list(pre)}\n")
        out.append(f"def {name}_suf : List SymOp :=\n  {fmt_list(suf)}\n")
        out += pre_sub_thms
        out.append(f"theorem checkCode_{name}_pre : checkCode deployedBytecode {pre[0][0]} {name}_pre = true := by")
        out += pre_lines
        out.append("")
        out += suf_sub_thms
        out.append(f"theorem checkCode_{name}_suf : checkCode deployedBytecode {suf[0][0]} {name}_suf = true := by")
        out += suf_lines
        out.append("")
        out += [
            f"theorem checkCode_{name} : checkCode deployedBytecode {pc0} {name} = true := by",
            f"  have hsplit : {name} = {name}_pre ++ {name}_suf := by rfl",
            "  rw [hsplit, checkCode_append_split]",
            f"  rw [checkCode_{name}_pre, Bool.true_and]",
            f"  rw [show {pc0} + blockWidth {name}_pre = {suf[0][0]} by rfl]",
            f"  exact checkCode_{name}_suf",
            "",
        ]
        extra = pre_sub_names + [f"checkCode_{name}_pre"] + suf_sub_names + [f"checkCode_{name}_suf"]
        return "\n".join(out), extra

    tight = rel + width + 33 > S["size"]
    sub_thms, lines, sub_names = prove_on_slice(name, name, ops, pc0, S, tight, f"checkCode_{name}")
    out = list(sub_thms)
    out.append(f"theorem checkCode_{name} : checkCode deployedBytecode {pc0} {name} = true := by")
    out += lines
    out.append("")
    return "\n".join(out), sub_names


def check_bridge(idx, ops):
    """Prefix on ChainSliceLo, one straddling PUSH opcode via extract, suffix on ChainSliceHi."""
    name = f"chainChunk{idx}"
    k = next(i for i, o in enumerate(ops) if straddles(o))
    pre, cross, suf = ops[:k], ops[k], ops[k + 1:]
    assert pre and not any(straddles(o) for o in pre + suf)
    assert all(o[0] + o[3] <= BOUNDARY for o in pre)
    assert all(o[0] >= BOUNDARY for o in suf)
    pc0 = pre[0][0]
    s, cross_name, cross_val, n, cross_byte = cross
    arg_n = n - 1
    assert 1 <= arg_n <= 32
    S_lo = slice_of("lo")
    S_hi = slice_of("hi")
    pre_rel = pc0 - LO_BASE
    wpre = sum(o[3] for o in pre)
    pre_tight = pre_rel + wpre + 33 > LO_SIZE
    pre_sub_thms, pre_lines, pre_sub_names = prove_on_slice(
        name, f"{name}_pre", pre, pc0, S_lo, pre_tight, f"checkCode_{name}_pre")

    out = []
    out.append(f"def {name}_pre : List SymOp :=\n  {fmt_list(pre)}\n")
    out.append(f"def {name}_suf : List SymOp :=\n  {fmt_list(suf)}\n")
    out += pre_sub_thms
    out.append(f"theorem checkCode_{name}_pre : checkCode deployedBytecode {pc0} {name}_pre = true := by")
    out += pre_lines
    out.append("")

    # Straddling opcode: prove `decode deployedBytecode (UInt256.ofNat s) = some expected`
    # and `checkCode deployedBytecode s [cross] = true`
    cross_op = sym(cross)
    out += [
        f"theorem checkCode_{name}_cross : checkCode deployedBytecode {s} [{cross_op}] = true := by",
        "  have hloSplit := ChainSliceLo.deployedBytecode_chainLo_split",
        "  have hloSz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size",
        f"  have hpcNat : (UInt256.ofNat {s} : UInt256).toNat = {s} := by decide",
        f"  have hget : deployedBytecode.get? (UInt256.ofNat {s}).toNat = some {cross_byte:#x} := by",
        "    rw [hpcNat, hloSplit.1]",
        "    rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost =",
        "          chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by simp only [ByteArray.append_assoc]]",
        f"    rw [byteArray_get?_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) {s} (by rw [hloSplit.2]; omega)]",
        "    rw [hloSplit.2]",
        f"    rw [byteArray_get?_append_left chainLoSliceLit chainLoPost ({s} - 880) (by rw [hloSz]; omega)]",
        "    decide",
        f"  have hextract : deployedBytecode.extract' {s + 1} ({s + 1} + {arg_n}) =",
        f"      chainLoSliceLit.extract ({s + 1} - 880) 2880 ++ chainHiSliceLit.extract 0 ({s + 1 + arg_n} - 3760) := by",
        "    unfold ByteArray.extract'",
        f"    have hcond : (decide ({s + 1} < 2 ^ 64) && decide ({s + 1} + {arg_n} < 2 ^ 64)) = true := by decide",
        "    rw [hcond]",
        "    simp only [↓reduceIte]",
        f"    exact deployedBytecode_extract_chain_bridge {s + 1} ({s + 1} + {arg_n}) (by omega) (by omega) (by omega) (by omega)",
        f"  have hdec : decode deployedBytecode (UInt256.ofNat {s}) =",
        f"      some (.PUSH{arg_n}, some (EvmYul.uInt256OfByteArray (chainLoSliceLit.extract ({s + 1} - 880) 2880 ++ chainHiSliceLit.extract 0 ({s + 1 + arg_n} - 3760)), {arg_n})) := by",
        "    unfold decode",
        "    rw [hget]",
        f"    have hparse : parseInstr {cross_byte:#x} = some .PUSH{arg_n} := by decide",
        "    simp only [Bind.bind, Option.bind, hparse, argOnNBytesOfInstr]",
        "    rw [hpcNat]",
        f"    change some (Operation.PUSH{arg_n}, if ({arg_n} == 0) = true then none else some (EvmYul.uInt256OfByteArray (deployedBytecode.extract' {s + 1} ({s + 1} + {arg_n})), {arg_n})) = _",
        f"    rw [show (({arg_n} : Nat) == 0) = false by decide]",
        "    simp only [Bool.false_eq_true, ↓reduceIte, hextract]",
        f"  have hval : EvmYul.uInt256OfByteArray (chainLoSliceLit.extract ({s + 1} - 880) 2880 ++ chainHiSliceLit.extract 0 ({s + 1 + arg_n} - 3760)) = ⟨{cross_val:#x}⟩ := by decide",
        "  rw [hval] at hdec",
        "  unfold checkCode",
        "  rw [SymOp.toDecoded, hdec]",
        "  rfl",
        "",
    ]

    extra = pre_sub_names + [f"checkCode_{name}_pre", f"checkCode_{name}_cross"]

    if suf:
        suf_pc = suf[0][0]
        suf_rel = suf_pc - HI_BASE
        wsuf = sum(o[3] for o in suf)
        suf_tight = suf_rel + wsuf + 33 > HI_SIZE
        suf_sub_thms, suf_lines, suf_sub_names = prove_on_slice(
            name, f"{name}_suf", suf, suf_pc, S_hi, suf_tight, f"checkCode_{name}_suf")
        out += suf_sub_thms
        out.append(f"theorem checkCode_{name}_suf : checkCode deployedBytecode {suf_pc} {name}_suf = true := by")
        out += suf_lines
        out.append("")
        extra += suf_sub_names + [f"checkCode_{name}_suf"]
        out += [
            f"theorem checkCode_{name} : checkCode deployedBytecode {pc0} {name} = true := by",
            f"  have hsplit : {name} = {name}_pre ++ ([{cross_op}] ++ {name}_suf) := by rfl",
            "  rw [hsplit, checkCode_append_split]",
            f"  rw [checkCode_{name}_pre, Bool.true_and]",
            f"  rw [show {pc0} + blockWidth {name}_pre = {s} by rfl]",
            "  rw [checkCode_append_split]",
            f"  rw [checkCode_{name}_cross, Bool.true_and]",
            f"  rw [show {s} + blockWidth [{cross_op}] = {suf_pc} by rfl]",
            f"  exact checkCode_{name}_suf",
            "",
        ]
    else:
        out += [
            f"theorem checkCode_{name} : checkCode deployedBytecode {pc0} {name} = true := by",
            f"  have hsplit : {name} = {name}_pre ++ [{cross_op}] := by rfl",
            "  rw [hsplit, checkCode_append_split]",
            f"  rw [checkCode_{name}_pre, Bool.true_and]",
            f"  rw [show {pc0} + blockWidth {name}_pre = {s} by rfl]",
            f"  exact checkCode_{name}_cross",
            "",
        ]
    return "\n".join(out), extra


def jump_region(op):
    pc = op[0]
    if pc + 1 <= BOUNDARY:
        return "lo"
    if pc >= BOUNDARY and pc < WOTS_BASE:
        return "hi"
    if pc >= WOTS_BASE:
        return "wots"
    raise SystemExit(hex(pc))


def jump_thm(op):
    pc, name, _v, _w, byte = op
    region = jump_region(op)
    which = "JUMPI" if name == "jumpi" else "JUMP"
    S = slice_of(region)
    lit, post, pre = S["lit"], S["post"], S["pre"]
    size_thm, split, size, rel = S["size_thm"], S["split"], S["size"], pc - S["base"]
    return f"""\
theorem decode_chain_{pc:04x} :
    decode deployedBytecode ⟨{pc:#x}⟩ = some (.StackMemFlow .{which}, .none) := by
  have hsz : {lit}.size = {size} := {size_thm}
  have hlt64 : {lit}.size < 2 ^ 64 := by omega
  have hsplit := {split}
  rw [hsplit.1]
  rw [show {pre} ++ {lit} ++ {post} = {pre} ++ ({lit} ++ {post}) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨{pc:#x}⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right {pre} ({lit} ++ {post}) ⟨{pc:#x}⟩
        (by rw [{pre}_size]; decide) hsmall]
  have hpc : (⟨{pc:#x}⟩ : UInt256).toNat - {pre}.size = {rel} := by rw [{pre}_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat {rel} : UInt256).toNat = {rel} := by
    change (BitVec.ofNat 256 {rel}).toNat = {rel}
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat {rel} : UInt256).toNat < {lit}.size := by
    rw [hpos, {size_thm}]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      {lit}.get? (UInt256.ofNat {rel}).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat {rel}).toNat + 1 + argOnNBytesOfInstr instr ≤ {lit}.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : {lit}.get? {rel} = some {byte:#x} := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight {lit} {post} (UInt256.ofNat {rel}) hlt hlt64 hbyte]
  decide
"""


def main():
    blocks = blocks_of(disasm(load()))
    items = []
    for i, b in enumerate(blocks):
        body = straight(b)
        if not body:
            raise SystemExit(f"empty {i}")
        items.append(("check", i, body))
        if b[-1][1] in ("jump", "jumpi"):
            items.append(("jump", b[-1]))
    print(f"blocks {len(blocks)} items {len(items)} jumps {sum(1 for it in items if it[0]=='jump')}")
    # Balance by total op count across the 4 files so parallel verification finishes fast
    weights = [len(it[2]) if it[0] == "check" else 2 for it in items]
    total_w = sum(weights)
    target_w = total_w / NFILES
    groups = [[] for _ in range(NFILES)]
    k, cur_w = 0, 0
    for it, w in zip(items, weights):
        if cur_w >= target_w and k < NFILES - 1 and groups[k]:
            k += 1
            cur_w = 0
        groups[k].append(it)
        cur_w += w
    helper_names = ["blockWidth_append", "blockWidth_take_le",
                    "decode_append_left_tight", "checkCode_append_split",
                    "checkCode_append_left_tight"]
    for fi, group in enumerate(groups, 1):
        need_bridge = any(it[0] == "check" and region_of(it[2]) == "bridge" for it in group)
        out = [HEADER.format(n=fi), emit_helpers(need_bridge=need_bridge)]
        names = list(helper_names)
        if need_bridge:
            names += ["byteArray_extract_split", "deployedBytecode_extract_chain_bridge"]
        for it in group:
            if it[0] == "check":
                _, idx, body = it
                out.append(f"def chainChunk{idx} : List SymOp :=\n  {fmt_list(body)}\n")
                code, extra = check_thm(idx, body)
                out.append(code)
                names += extra
                names.append(f"checkCode_chainChunk{idx}")
            else:
                out.append(jump_thm(it[1]))
                names.append(f"decode_chain_{it[1][0]:04x}")
        ns = f"Bridge.Subroutines.ChainCheck{fi}"
        out.append(f"end {ns}\n")
        for n in names:
            out.append(f"#print axioms {ns}.{n}")
        path = ROOT / "Bridge/Subroutines" / f"ChainCheck{fi}.lean"
        path.write_text("\n".join(out) + "\n")
        print(path, "items", len(group), "ops", sum(len(it[2]) for it in group if it[0] == "check"), "bytes", path.stat().st_size)


if __name__ == "__main__":
    main()
