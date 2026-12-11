#!/usr/bin/env python3
"""Generate Bridge/Subroutines/XReachesChain.lean proving X_chain_contract for fun_chain (0x0376..0x19f1)."""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import gen_chain_check as gcc

# Exact windows from JumpDestsFull.lean covering 0x0 .. 0x17c1 (all 15 internal JUMPDESTs of fun_chain).
# Tuple: (win_idx, slice_kind, pc_start, steps, pc_end, found_jds)
WINDOWS = [
    (0,  "disp",    0x0,    40, 0x5c,   [0x11, 0x24]),
    (1,  "disp",    0x5c,   40, 0xa2,   []),
    (2,  "disp",    0xa2,   40, 0x118,  [0xa6, 0xaa]),
    (3,  "fors",    0x118,  40, 0x172,  []),
    (4,  "fors",    0x172,  40, 0x1e7,  []),
    (5,  "fors",    0x1e7,  40, 0x242,  []),
    (6,  "fors",    0x242,  40, 0x298,  []),
    (7,  "fors",    0x298,  40, 0x313,  []),
    (8,  "fors",    0x313,  40, 0x36a,  []),
    (9,  "fors",    0x36a,  12, 0x398,  [0x376]),
    (10, "chainLo", 0x398,  40, 0x46e,  [0x3ed, 0x41b]),
    (11, "chainLo", 0x46e,  40, 0x544,  [0x49c]),
    (12, "chainLo", 0x544,  40, 0x618,  [0x546, 0x5f5]),
    (13, "chainLo", 0x618,  40, 0x711,  []),
    (14, "chainLo", 0x711,  40, 0x7e6,  [0x743]),
    (15, "chainLo", 0x7e6,  40, 0x8bd,  [0x848]),
    (16, "chainLo", 0x8bd,  40, 0x994,  []),
    (17, "chainLo", 0x994,  40, 0xa4a,  [0x99e]),
    (18, "chainLo", 0xa4a,  40, 0xb20,  [0xaf9]),
    (19, "chainLo", 0xb20,  40, 0xc16,  []),
    (20, "chainLo", 0xc16,  40, 0xccd,  []),
    (21, "chainLo", 0xccd,  40, 0xdc4,  [0xcce]),
    (22, "chainLo", 0xdc4,  40, 0xe9b,  []),
    (23, "chainLo", 0xe9b,  10, 0xec7,  [0xea5]),
    (24, "chainHi", 0xec7,  40, 0xf9e,  []),
    (25, "chainHi", 0xf9e,  40, 0x1075, []),
    (26, "chainHi", 0x1075, 40, 0x114c, [0x1081]),
    (27, "chainHi", 0x114c, 40, 0x1223, []),
    (28, "chainHi", 0x1223, 40, 0x12f9, [0x12d5]),
    (29, "chainHi", 0x12f9, 40, 0x13d0, []),
    (30, "chainHi", 0x13d0, 40, 0x14a7, []),
    (31, "chainHi", 0x14a7, 40, 0x157d, [0x1507]),
    (32, "chainHi", 0x157d, 40, 0x1654, []),
    (33, "chainHi", 0x1654, 40, 0x172b, []),
    (34, "chainHi", 0x172b, 40, 0x17c1, [0x178a]),
]

CHAIN_INTERNAL_JDS = [
    0x3ed, 0x41b, 0x49c, 0x546, 0x5f5, 0x743, 0x848, 0x99e,
    0xaf9, 0xcce, 0xea5, 0x1081, 0x12d5, 0x1507, 0x178a,
]

GAS_TABLE = {
    "jumpdest": 1, "push0": 2, "pop": 2, "mstore": 3, "lt": 3, "gt": 3,
    "jump": 8, "jumpi": 10, "keccak256": 42,
}


def op_gas(o):
    name = o[1]
    if name in GAS_TABLE:
        return GAS_TABLE[name]
    if name.startswith("push") or name in ("dup", "swap"):
        return 3
    raise ValueError(name)


def chunk_owner():
    """Map chunk index / jump pc -> ChainCheck{1..4} module name."""
    owners = {}
    for fi in range(1, 5):
        text = (ROOT / f"Bridge/Subroutines/ChainCheck{fi}.lean").read_text()
        mod = f"Bridge.Subroutines.ChainCheck{fi}"
        for line in text.splitlines():
            if line.startswith("def chainChunk") and " : List SymOp" in line:
                name = line.split()[1]
                owners[name] = mod
            elif line.startswith("theorem decode_chain_"):
                name = line.split()[1]
                owners[name] = mod
    return owners


def analyze():
    ops = gcc.disasm(gcc.load())
    blocks = gcc.blocks_of(ops)
    pc_to_b = {b[0][0]: i for i, b in enumerate(blocks)}
    paths = {}
    for start in range(16):
        d = start << 252
        bi = 0
        steps_list = []
        total_steps = 0
        total_gas = 0
        while True:
            b = blocks[bi]
            pc0 = b[0][0]
            pc_term = b[-1][0]
            pc_next = b[-1][0] + b[-1][3]
            term = b[-1][1]
            b_steps = len(b)
            b_gas = sum(op_gas(o) for o in b)
            total_steps += b_steps
            total_gas += b_gas
            if term == "jump":
                has_jd = (b[0][1] == "jumpdest")
                has_pop = (b[0][1] == "pop")
                steps_list.append(("leaf", bi, pc0, pc_term, has_jd, has_pop, b_steps, b_gas))
                break
            c_word = [o[2] for o in b if o[1] == "push32"][0]
            c_val = c_word >> 252
            target = [o[2] for o in b if o[1] == "push2"][0]
            cmp_op = [o[1] for o in b if o[1] in ("lt", "gt")][0]
            has_jd = (b[0][1] == "jumpdest")
            taken = (d < c_word)
            next_pc = target if taken else pc_next
            steps_list.append(("branch", bi, pc0, pc_term, cmp_op, has_jd, c_val, target, taken, next_pc, b_steps, b_gas))
            bi = pc_to_b[next_pc]
        paths[start] = (total_steps, total_gas, steps_list)
    return blocks, paths


def emit_jumpdests():
    lines = []
    lines.append("/-! ### Part 1: Internal `JUMPDEST` certificates for `fun_chain` -/\n")
    lines.append("private theorem contains_of_mem {a : Array UInt256} {x : UInt256} (h : x ∈ a) :")
    lines.append("    a.contains x = true := by")
    lines.append("  show a.any (fun y => x == y) = true")
    lines.append("  rw [Array.any_eq_true']")
    lines.append("  exact ⟨x, h, BEq.rfl⟩\n")

    for widx, skind, pc0, steps, pc1, jds in WINDOWS:
        lit, base = {
            "disp":    ("Bridge.Artifact.dispSliceLit", 0),
            "fors":    ("Bridge.Artifact.forsSliceLit", 160),
            "chainLo": ("Bridge.Artifact.chainLoSliceLit", 880),
            "chainHi": ("Bridge.Artifact.chainHiSliceLit", 3760),
        }[skind]
        jds_s = "#[" + ", ".join(f"UInt256.ofNat {x:#x}" for x in jds) + "]"
        lines.append("set_option maxRecDepth 200000 in")
        lines.append(f"private theorem jd_win_{widx} :")
        lines.append(f"    Bridge.Artifact.JumpDestWalkCore.walkWindow {lit} {base} {pc0:#x} {steps} #[] =")
        lines.append(f"      some ({pc1:#x}, {jds_s}) := rfl\n")

    conj = " ∧\n      ".join(f"deployedValidJumps.contains ⟨{x:#x}⟩ = true" for x in CHAIN_INTERNAL_JDS)
    lines.append("private theorem chain_internal_jds :")
    lines.append(f"    {conj} := by")
    lines.append("  set c := Bridge.Artifact.deployedBytecode")
    lines.append("  have hsz : c.size = 11582 := Bridge.Artifact.deployedBytecode_size")
    lines.append("  obtain ⟨restDisp, hrestDisp⟩ := Bridge.Artifact.deployedBytecode_eq_dispSlice_append")
    lines.append("  have hcDisp : c = ByteArray.empty ++ Bridge.Artifact.dispSliceLit ++ restDisp := by")
    lines.append("    change Bridge.Artifact.deployedBytecode = _")
    lines.append("    rw [hrestDisp, Bridge.Artifact.dispSlice_eq_lit]; rfl")
    lines.append("  have hFors := Bridge.Artifact.ForsSlice.deployedBytecode_fors_split")
    lines.append("  have hLo := Bridge.Artifact.ChainSliceLo.deployedBytecode_chainLo_split")
    lines.append("  have hHi := Bridge.Artifact.ChainSliceHi.deployedBytecode_chainHi_split")
    lines.append("  have h_mem_to_contains : ∀ x : UInt256, x ∈ collectJumpdestsAux c 0 11582 #[] →")
    lines.append("      deployedValidJumps.contains x = true := by")
    lines.append("    intro x hx")
    lines.append("    apply contains_of_mem")
    lines.append("    show x ∈ EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode")
    lines.append("    unfold EvmYul.EVM.D_J_total EvmYul.EVM.collectJumpdests")
    lines.append("    rwa [hsz]")
    lines.append("  set acc0 : Array UInt256 := #[]")
    lines.append("  have hr0 : collectJumpdestsAux c 0 11582 #[] = collectJumpdestsAux c 0x0 11582 acc0 := rfl")

    rem = 11582
    acc_name = "acc0"
    jd_proofs = {}
    for widx, skind, pc0, steps, pc1, jds in WINDOWS:
        rem_next = rem - steps
        jds_s = "#[" + ", ".join(f"UInt256.ofNat {x:#x}" for x in jds) + "]"
        if skind == "disp":
            pre_s, slice_s, post_s, lit_s, base, hpre_s, heq_c = (
                "ByteArray.empty", "Bridge.Artifact.dispSliceLit", "restDisp",
                "Bridge.Artifact.dispSliceLit", 0, "rfl", "hcDisp"
            )
        elif skind == "fors":
            pre_s, slice_s, post_s, lit_s, base, hpre_s, heq_c = (
                "Bridge.Artifact.forsPre", "Bridge.Artifact.forsSliceLit", "Bridge.Artifact.forsPost",
                "Bridge.Artifact.forsSliceLit", 160, "hFors.2", "hFors.1"
            )
        elif skind == "chainLo":
            pre_s, slice_s, post_s, lit_s, base, hpre_s, heq_c = (
                "Bridge.Artifact.chainLoPre", "Bridge.Artifact.chainLoSliceLit", "Bridge.Artifact.chainLoPost",
                "Bridge.Artifact.chainLoSliceLit", 880, "hLo.2", "hLo.1"
            )
        else:
            pre_s, slice_s, post_s, lit_s, base, hpre_s, heq_c = (
                "Bridge.Artifact.chainHiPre", "Bridge.Artifact.chainHiSliceLit", "Bridge.Artifact.chainHiPost",
                "Bridge.Artifact.chainHiSliceLit", 3760, "hHi.2", "hHi.1"
            )
        lines.append(f"  have hw{widx} := Bridge.Artifact.JumpDestWalkCore.walkWindow_sound")
        lines.append(f"    {pre_s} {slice_s} {post_s} {lit_s} {base} {pc0:#x} {steps} {pc1:#x} {jds_s}")
        lines.append(f"    {hpre_s} rfl jd_win_{widx} {rem_next} {acc_name}")
        lines.append(f"  rw [← {heq_c}] at hw{widx}")
        for x in jds:
            if x in CHAIN_INTERNAL_JDS:
                lines.append(f"  have hjd_{x:04x} : deployedValidJumps.contains ⟨{x:#x}⟩ = true := by")
                lines.append(f"    apply h_mem_to_contains; rw [hr{widx}]")
                lines.append(f"    exact hw{widx}.2 (UInt256.ofNat {x:#x}) (by simp)")
                jd_proofs[x] = f"hjd_{x:04x}"
        if jds:
            next_acc = f"acc{widx + 1}"
            lines.append(f"  set {next_acc} : Array UInt256 := {acc_name} ++ {jds_s}")
            lines.append(f"  have hr{widx + 1} : collectJumpdestsAux c 0 11582 #[] = collectJumpdestsAux c {pc1:#x} {rem_next} {next_acc} :=")
            lines.append(f"    hr{widx}.trans hw{widx}.1")
            acc_name = next_acc
        else:
            lines.append(f"  have hr{widx + 1} : collectJumpdestsAux c 0 11582 #[] = collectJumpdestsAux c {pc1:#x} {rem_next} {acc_name} :=")
            lines.append(f"    hr{widx}.trans (by simpa [Array.append_empty] using hw{widx}.1)")
        rem = rem_next

    tuple_s = ", ".join(jd_proofs[x] for x in CHAIN_INTERNAL_JDS)
    lines.append(f"  exact ⟨{tuple_s}⟩\n")
    return "\n".join(lines)


STATIC_PREAMBLE = """\
import Bridge.Subroutines.ChainCheck1
import Bridge.Subroutines.ChainCheck2
import Bridge.Subroutines.ChainCheck3
import Bridge.Subroutines.ChainCheck4
import Bridge.Subroutines.SubroutineContracts
import Bridge.Subroutines.XReachesOps
import Bridge.Subroutines.SymBBSound
import Bridge.Subroutines.SymBBMemHelpers
import Bridge.Subroutines.SymBBStepLemmas
import Bridge.Artifact.JumpDestWalkCore
import Bridge.Artifact.ForsSlice
import Bridge.Keccak.Equivalence

/-!
# Certified `XReaches` Proof for `fun_chain` (`Bridge.Subroutines.XReachesChain`)

Generated by `scripts/gen_xreaches_chain.py`.

Proves `X_chain_contract` for `fun_chain` (`0x0376..0x19f1`, 4-level binary decision tree
over `start = d.toNat / 2 ^ 252 ∈ 0..15`, executing `15 - start` WOTS hash iterations
`MSTORE(0x27, j * 2^248); MSTORE(0x28, v); KECCAK256(0, 0x3a)` and returning via `SWAP1; JUMP`).

### Soundness note vs `SubroutineContracts.X_chain_contract`
The placeholder signature in `SubroutineContracts.lean` has 5 unsoundness bugs:
1. `CallStack retPc [d, v] rest s` puts `retPc` on top (`retPc :: d :: v :: rest`), whereas
   `fun_chain` (`0x0376`) uses `d :: v :: retPc :: rest` (`retPc` below args).
2. `prefix39 : SpecBytes` is unconstrained (must match `(s.memory.readWithPadding 0 39).data.toList`).
3. `steps : Nat` is unconstrained relative to `d` (`fun_chain` always runs `15 - d.toNat / 2 ^ 252` steps).
4. `rest.length` is unconstrained (peak stack depth is `rest.length + 5 ≤ 1024`).
5. `chainSteps` / `chainGas` in `SubroutineContracts.lean` are placeholder linear formulas;
   actual exact costs are `chainStepsExact (d.toNat / 2 ^ 252)` (≤ 152) and
   `chainGasExact (d.toNat / 2 ^ 252)` (≤ 1053).

This module proves the exact, sound `X_chain_contract` (also proving the stronger
`PreservesScratchPrefix 0x27 s s'`), with 0 `sorry` and 0 custom axioms.
-/

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation
open Bridge.Subroutines.SymBB Bridge.Subroutines.SymBBSound
open Bridge.Subroutines.SymBBMemHelpers Bridge.Subroutines.SymBBStepLemmas
open Bridge.Subroutines.BytecodeSlice
open Bridge.Subroutines.SubroutineContracts
open Bridge.Subroutines.XReachesOps
open Bridge.Frames.ScratchWindow
open Bridge.SpecBridge.DenoteChainFull
open Bridge.Statement

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

namespace Bridge.Subroutines.XReachesChain
"""


STATIC_CORE = """\
/-! ### Part 2: Byte-level `KECCAK256(0, 0x3a)` ↔ `DenoteChainFull.chainStepWord` -/

private theorem zeroes_data_eq (n : Nat) (hn : n < 2 ^ 32) :
    (ffi.ByteArray.zeroes ⟨n⟩).data = Array.replicate n (0 : UInt8) := by
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) System.Platform.le_numBits
  have hlt : n < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le hn hpow
  show Array.replicate ({ toBitVec := (n : BitVec System.Platform.numBits) } : USize).toNat 0 = _
  simp only [USize.toNat, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem zeroes_sub_data_eq (a b : Nat) (ha : a < 2 ^ 32) (hb : b ≤ a) :
    (ffi.ByteArray.zeroes
      ({ toBitVec := (a : BitVec System.Platform.numBits) - (b : BitVec System.Platform.numBits) } : USize)).data =
      Array.replicate (a - b) (0 : UInt8) := by
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) System.Platform.le_numBits
  have ha' : a < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le ha hpow
  have hb' : b < 2 ^ System.Platform.numBits := Nat.lt_of_le_of_lt hb ha'
  show Array.replicate ({ toBitVec := (a : BitVec System.Platform.numBits) - (b : BitVec System.Platform.numBits) } : USize).toNat 0 = _
  have htoNat : ({ toBitVec := (a : BitVec System.Platform.numBits) - (b : BitVec System.Platform.numBits) } : USize).toNat = a - b := by
    simp only [USize.toNat, BitVec.toNat_sub, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    rw [show 2 ^ System.Platform.numBits - b + a = 2 ^ System.Platform.numBits + (a - b) from by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [htoNat]

private theorem copySlice_getD (src dest : ByteArray) (srcOff destOff len i : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdest : destOff ≤ dest.size) :
    (src.copySlice srcOff dest destOff len).data.getD i 0 =
      if destOff ≤ i ∧ i < destOff + len then
        src.data.getD (srcOff + (i - destOff)) 0
      else
        dest.data.getD i 0 := by
  have hcs := ByteArray.data_copySlice src srcOff dest destOff len true
  rw [hcs]
  have hdsz : dest.size = dest.data.size := rfl
  have hssz : src.size = src.data.size := rfl
  have hsz1 : (dest.data.extract 0 destOff).size = destOff := by
    simp [Array.size_extract]; omega
  have hsz2 : (src.data.extract srcOff (srcOff + len)).size = len := by
    simp [Array.size_extract]; omega
  have hmin : min len (src.data.size - srcOff) = len := by omega
  rw [hmin]
  have hsz3 : (dest.data.extract (destOff + len) dest.data.size).size =
      dest.data.size - (destOff + len) := by
    simp [Array.size_extract]
  set A := dest.data.extract 0 destOff
  set B := src.data.extract srcOff (srcOff + len)
  set C := dest.data.extract (destOff + len) dest.data.size
  by_cases hi1 : i < destOff
  · rw [ite_eq_right (by omega)]
    have hlt : i < ((A ++ B) ++ C).size := by simp [Array.size_append, hsz1, hsz2]; omega
    rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt),
      Array.getElem_append_left (by simp [Array.size_append, hsz1, hsz2]; omega),
      Array.getElem_append_left (by omega)]
    have hdi : i < dest.data.size := by omega
    rw [← Array.getElem_eq_getD (fallback := 0) (h := hdi)]
    simp [A, Array.getElem_extract]
  · by_cases hi2 : i < destOff + len
    · rw [ite_eq_left (by omega)]
      have hlt : i < ((A ++ B) ++ C).size := by simp [Array.size_append, hsz1, hsz2]; omega
      rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt),
        Array.getElem_append_left (by simp [Array.size_append, hsz1, hsz2]; omega),
        Array.getElem_append_right (by omega)]
      have hsi : srcOff + (i - destOff) < src.data.size := by omega
      rw [← Array.getElem_eq_getD (fallback := 0) (h := hsi)]
      simp [B, hsz1, Array.getElem_extract]
    · rw [ite_eq_right (by omega)]
      by_cases hi3 : i < dest.data.size
      · have hlt : i < ((A ++ B) ++ C).size := by
          simp [Array.size_append, hsz1, hsz2, hsz3]; omega
        rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt),
          Array.getElem_append_right (by simp [Array.size_append, hsz1, hsz2]; omega)]
        rw [← Array.getElem_eq_getD (fallback := 0) (h := hi3)]
        simp [C, Array.size_append, hsz1, hsz2, Array.getElem_extract,
          show destOff + len + (i - (destOff + len)) = i by omega]
      · have hge : ((A ++ B) ++ C).size ≤ i := by
          simp [Array.size_append, hsz1, hsz2, hsz3]; omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]

private theorem byteArray_write_getD (src dest : ByteArray) (srcAddr destAddr len i : Nat)
    (hd : destAddr < 2 ^ 32) (hl : len < 2 ^ 32) :
    (src.write srcAddr dest destAddr len).data.getD i 0 =
      if destAddr ≤ i ∧ i < destAddr + len then
        src.data.getD (srcAddr + (i - destAddr)) 0
      else
        dest.data.getD i 0 := by
  unfold ByteArray.write
  by_cases hlen : len = 0
  · rw [ite_eq_left hlen, ite_eq_right (by omega)]
  · rw [ite_eq_right hlen]
    by_cases hge : srcAddr ≥ src.size
    · rw [ite_eq_left hge]
      dsimp only
      set len' := min len (dest.size - destAddr)
      set dAddr' := min destAddr dest.size
      have hzero : (ffi.ByteArray.zeroes ⟨len'⟩).size = len' := by
        show (ffi.ByteArray.zeroes ⟨len'⟩).data.size = len'
        rw [zeroes_data_eq len' (by omega), Array.size_replicate]
      rw [copySlice_getD _ dest 0 dAddr' len' i (by rw [hzero]; omega) (by omega)]
      by_cases h1 : destAddr ≤ i ∧ i < destAddr + len
      · rw [ite_eq_left h1]
        have hsZero : src.data.getD (srcAddr + (i - destAddr)) 0 = 0 := by
          have hsOut : src.data.size ≤ srcAddr + (i - destAddr) := by
            have : src.size = src.data.size := rfl; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsOut]; rfl
        rw [hsZero]
        by_cases h2 : dAddr' ≤ i ∧ i < dAddr' + len'
        · rw [ite_eq_left h2, zeroes_data_eq len' (by omega)]
          rw [← Array.getElem_eq_getD (fallback := 0) (h := by simp; omega), Array.getElem_replicate]
        · rw [ite_eq_right h2]
          have hdOut : dest.data.size ≤ i := by
            have : dest.size = dest.data.size := rfl; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hdOut]; rfl
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    · rw [ite_eq_right hge]
      dsimp only
      set pLen := min len (src.size - srcAddr)
      set endPad := min dest.size (destAddr + len)
      set sPad := endPad - (destAddr + pLen)
      set dPad := destAddr - dest.size
      have hsPadSz : (ffi.ByteArray.zeroes ⟨sPad⟩).size = sPad := by
        show (ffi.ByteArray.zeroes ⟨sPad⟩).data.size = sPad
        rw [zeroes_data_eq sPad (by omega), Array.size_replicate]
      have hdPadSz : (ffi.ByteArray.zeroes ⟨dPad⟩).size = dPad := by
        show (ffi.ByteArray.zeroes ⟨dPad⟩).data.size = dPad
        rw [zeroes_data_eq dPad (by omega), Array.size_replicate]
      have hsrcFit : srcAddr + (pLen + sPad) ≤ (src ++ ffi.ByteArray.zeroes ⟨sPad⟩).size := by
        rw [ByteArray.size_append, hsPadSz]; omega
      have hdestFit : destAddr ≤ (dest ++ ffi.ByteArray.zeroes ⟨dPad⟩).size := by
        rw [ByteArray.size_append, hdPadSz]; omega
      rw [copySlice_getD _ _ srcAddr destAddr (pLen + sPad) i hsrcFit hdestFit]
      have hzeroGetD : ∀ (a : ByteArray) (k idx : Nat) (hk : k < 2 ^ 32),
          (a ++ ffi.ByteArray.zeroes ⟨k⟩).data.getD idx 0 = a.data.getD idx 0 := by
        intro a k idx hk
        rw [ByteArray.data_append, zeroes_data_eq k hk]
        by_cases hlt : idx < a.data.size
        · rw [← Array.getElem_eq_getD (fallback := 0) (h := by rw [Array.size_append]; omega),
            Array.getElem_append_left hlt, ← Array.getElem_eq_getD (fallback := 0) (h := hlt)]
        · have haZero : a.data.getD idx 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
          rw [haZero]
          by_cases hlt2 : idx < (a.data ++ Array.replicate k 0).size
          · rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt2),
              Array.getElem_append_right (by omega), Array.getElem_replicate]
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
      rw [hzeroGetD src sPad _ (by omega), hzeroGetD dest dPad _ (by omega)]
      by_cases h1 : destAddr ≤ i ∧ i < destAddr + (pLen + sPad)
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
      · rw [ite_eq_right h1]
        by_cases h2 : destAddr ≤ i ∧ i < destAddr + len
        · rw [ite_eq_left h2]
          have hsOut : src.data.size ≤ srcAddr + (i - destAddr) := by
            have : src.size = src.data.size := rfl; omega
          have hdOut : dest.data.size ≤ i := by
            have : dest.size = dest.data.size := rfl; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hdOut,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsOut]
        · rw [ite_eq_right h2]

private theorem readWithPadding_toList (a : ByteArray) (off len : Nat) (hl : len < 2 ^ 32) :
    (a.readWithPadding off len).data.toList = (List.range len).map (fun i => a.data.getD (off + i) 0) := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ite_eq_right (by omega : ¬ len ≥ 2 ^ 64)]
  dsimp only
  by_cases hge : off ≥ a.size
  · rw [ite_eq_left hge]
    have hzero : (ffi.ByteArray.zeroes ⟨len - ByteArray.empty.size⟩).data = Array.replicate len 0 := by
      simpa [Nat.sub_zero] using zeroes_sub_data_eq len 0 hl (Nat.zero_le len)
    rw [ByteArray.data_append, hzero, Array.toList_append]
    change [] ++ (Array.replicate len (0 : UInt8)).toList = _
    rw [List.nil_append, Array.toList_replicate]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
    have hOut : a.data.size ≤ off + i := by
      have : a.size = a.data.size := rfl; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hOut]; rfl
  · rw [ite_eq_right hge]
    set l' := min len a.size
    set rd := a.extract off (off + l')
    have haSz : a.size = a.data.size := rfl
    have hrdSz : rd.size = min (off + len) a.size - off := by
      simp [rd, l', ByteArray.size_extract]; omega
    have hrdDataSz : rd.data.size = rd.size := rfl
    have hzero : (ffi.ByteArray.zeroes ⟨len - rd.size⟩).data = Array.replicate (len - rd.size) 0 :=
      zeroes_sub_data_eq len rd.size hl (by omega)
    have hlenEq : (rd ++ ffi.ByteArray.zeroes ⟨len - rd.size⟩).data.toList.length =
        ((List.range len).map (fun i => a.data.getD (off + i) 0)).length := by
      rw [Array.length_toList, ByteArray.data_append, hzero, Array.size_append, Array.size_replicate]
      simp [ByteArray.size_data, List.length_map, List.length_range]; omega
    apply List.ext_getElem hlenEq
    intro i hi1 hi2
    have hi : i < len := by simp at hi2; exact hi2
    rw [Array.getElem_toList, List.getElem_map, List.getElem_range]
    simp only [ByteArray.data_append, hzero]
    by_cases hlt : i < rd.data.size
    · rw [Array.getElem_append_left hlt]
      have hai : off + i < a.data.size := by omega
      rw [← Array.getElem_eq_getD (fallback := 0) (h := hai)]
      simp [rd, ByteArray.data_extract, Array.getElem_extract]
    · rw [Array.getElem_append_right (by omega), Array.getElem_replicate]
      have hOut : a.data.size ≤ off + i := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hOut]; rfl

private theorem readWithPadding_eq_of_getD (a b : ByteArray) (off len : Nat) (hl : len < 2 ^ 32)
    (h : ∀ i < len, a.data.getD (off + i) 0 = b.data.getD (off + i) 0) :
    a.readWithPadding off len = b.readWithPadding off len := by
  ext1
  apply Array.ext'
  rw [readWithPadding_toList a off len hl, readWithPadding_toList b off len hl]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  exact h i (by simp at hi1; exact hi1)

private theorem uint256_toByteArray_getD (v : UInt256) (i : Nat) (hi : i < 32) :
    v.toByteArray.data.getD i 0 = UInt8.ofNat ((v.toNat / 2 ^ (8 * (31 - i))) % 256) := by
  have hsz : i < v.toByteArray.data.size := by
    have := UInt256.size_toByteArray v; exact hi.trans_eq this.symm
  rw [← Array.getElem_eq_getD (fallback := 0) (h := hsz)]
  have h1 := UInt256.toNat_get!_toByteArray v i hi
  have hget : (v.toByteArray.get! i) = v.toByteArray.data[i] := by
    show v.toByteArray.data[i]! = v.toByteArray.data[i]
    exact getElem!_pos v.toByteArray.data i hsz
  rw [hget] at h1
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show v.toByteArray.data[i].toNat = (UInt8.ofNat ((v.toNat / 2 ^ (8 * (31 - i))) % 256)).toNat
  rw [h1, UInt8.toNat_ofNat', Nat.mod_mod]
  have h256 : 256 ^ (31 - i) = 2 ^ (8 * (31 - i)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [h256]

private theorem fromBytesBigEndian_eq_toNat :
    ∀ (bs : List UInt8), EvmYul.fromBytesBigEndian bs = leanSphincs.Spec.toNat bs := by
  have haux : ∀ (bs : List UInt8) (acc : Nat),
      bs.foldl (fun a b => 256 * a + b.toNat) acc =
        EvmYul.fromBytes' bs.reverse + acc * 256 ^ bs.length := by
    intro bs
    induction bs with
    | nil => intro acc; simp [EvmYul.fromBytes']
    | cons b rest ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.length_cons]
      rw [ih]
      have happ : ∀ (xs : List UInt8) (y : UInt8),
          EvmYul.fromBytes' (xs ++ [y]) = EvmYul.fromBytes' xs + y.toNat * 256 ^ xs.length := by
        intro xs y
        induction xs with
        | nil => simp [EvmYul.fromBytes']
        | cons x xs ihx =>
          simp only [List.cons_append, List.length_cons]
          change x.toNat + 2 ^ 8 * EvmYul.fromBytes' (xs ++ [y]) =
            (x.toNat + 2 ^ 8 * EvmYul.fromBytes' xs) + y.toNat * 256 ^ (xs.length + 1)
          rw [ihx, show (2 : Nat) ^ 8 = 256 by decide, Nat.pow_succ]
          ring
      rw [happ, List.length_reverse, Nat.pow_succ]
      ring
  intro bs
  have h := haux bs 0
  simp only [Nat.zero_mul, Nat.add_zero] at h
  exact h.symm

private theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i
    induction hrem : b.size - i generalizing i with
    | zero =>
      intro r
      unfold ByteArray.toList.loop
      have hge : ¬ i < b.size := by omega
      rw [ite_eq_right hge, List.drop_of_length_le (by simp; omega), List.append_nil]
    | succ k ih =>
      intro r
      unfold ByteArray.toList.loop
      have hlt : i < b.size := by omega
      rw [ite_eq_left hlt, ih (i + 1) (by omega) (b.get! i :: r)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hget : b.get! i = b.data[i] := by
        show b.data[i]! = b.data[i]; exact getElem!_pos b.data i hlt
      rw [hget, ← List.getElem_cons_drop (as := b.data.toList) (i := i) (h := by simp; exact hlt)]
      rfl
  simpa [ByteArray.toList] using hloop 0 []

private theorem keccak_evm_eq_toNat (msg : ByteArray) :
    fromByteArrayBigEndian (EvmYul.SpongeHash.Keccak256.keccak256 msg) =
      leanSphincs.Spec.toNat
        (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 msg.data.toList)) := by
  unfold fromByteArrayBigEndian EvmYul.SpongeHash.Keccak256.keccak256
  rw [byteArray_toList_eq]
  change fromBytesBigEndian (EvmYul.SpongeHash.Keccak256.keccak256List msg.data.toList).toArray.toList = _
  rw [List.toList_toArray, Bridge.Keccak.keccak256List_eq, fromBytesBigEndian_eq_toNat]

private theorem evm_chain_step_eq (mem : ByteArray) (prefix39 : SpecBytes) (j : Nat) (val : UInt256)
    (hj : j < 16)
    (hp39 : (mem.readWithPadding 0 39).data.toList = prefix39) :
    let mem1 := (UInt256.ofNat (j * 2 ^ 248)).toByteArray.write 0 mem 39 32
    let mem2 := val.toByteArray.write 0 mem1 40 32
    UInt256.ofNat (fromByteArrayBigEndian
      (EvmYul.SpongeHash.Keccak256.keccak256 (mem2.readWithPadding 0 0x3a))) =
        ⟨chainStepWord prefix39 j val.toNat⟩ ∧
    (mem2.readWithPadding 0 39).data.toList = prefix39 ∧
    (∀ i, i < 39 ∨ 0x48 ≤ i → mem2.data.getD i 0 = mem.data.getD i 0) := by
  intro mem1 mem2
  have hpres : ∀ i, i < 39 ∨ 0x48 ≤ i → mem2.data.getD i 0 = mem.data.getD i 0 := by
    intro i hi
    simp only [mem2, mem1]
    rw [byteArray_write_getD _ _ 0 40 32 i (by decide) (by decide),
      ite_eq_right (by omega),
      byteArray_write_getD _ _ 0 39 32 i (by decide) (by decide),
      ite_eq_right (by omega)]
  have hp39' : (mem2.readWithPadding 0 39).data.toList = prefix39 := by
    rw [readWithPadding_eq_of_getD mem2 mem 0 39 (by decide) (fun i hi => by simpa using hpres i (Or.inl hi)), hp39]
  refine ⟨?_, hp39', hpres⟩
  have hp39Len : prefix39.length = 39 := by rw [← hp39, readWithPadding_toList _ 0 39 (by decide)]; simp
  have h58 : (mem2.readWithPadding 0 0x3a).data.toList =
      prefix39 ++ [UInt8.ofNat j] ++ topBytes val.toNat 18 := by
    rw [readWithPadding_toList mem2 0 0x3a (by decide)]
    have hlen : ((List.range 0x3a).map (fun i => mem2.data.getD (0 + i) 0)).length =
        (prefix39 ++ [UInt8.ofNat j] ++ topBytes val.toNat 18).length := by
      simp [hp39Len, topBytes]
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hi58 : i < 58 := by simp at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    by_cases hlt39 : i < 39
    · rw [hpres i (Or.inl hlt39)]
      have h1 : i < (prefix39 ++ [UInt8.ofNat j]).length := by simp [hp39Len]; omega
      rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
      have hp39i := congrArg (fun l => l[i]?) hp39
      rw [readWithPadding_toList mem 0 39 (by decide), List.getElem?_map, List.getElem?_range hlt39,
        Option.map_some, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hp39i
      simpa using hp39i
    · by_cases heq39 : i = 39
      · subst heq39
        have h1 : 39 < (prefix39 ++ [UInt8.ofNat j]).length := by simp [hp39Len]
        rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
        simp only [hp39Len, Nat.sub_self, List.getElem_singleton]
        simp only [mem2, mem1]
        rw [byteArray_write_getD _ _ 0 40 32 39 (by decide) (by decide), ite_eq_right (by omega),
          byteArray_write_getD _ _ 0 39 32 39 (by decide) (by decide), ite_eq_left (by omega),
          Nat.zero_add, Nat.sub_self, uint256_toByteArray_getD _ 0 (by decide)]
        have hjlt : j * 2 ^ 248 < 2 ^ 256 := by
          have h256 : (2 : Nat) ^ 256 = 256 * 2 ^ 248 := by
            rw [show (256 : Nat) = 8 + 248 by rfl, Nat.pow_add, show (2 : Nat) ^ 8 = 256 by rfl]
          exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (by omega : j < 256) (Nat.pow_pos (Nat.succ_pos 1))) h256.symm
        have htoNat : (UInt256.ofNat (j * 2 ^ 248) : UInt256).toNat = j * 2 ^ 248 := by
          change (BitVec.ofNat 256 (j * 2 ^ 248)).toNat = j * 2 ^ 248
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjlt]
        rw [htoNat, show 8 * (31 - 0) = 248 by decide, Nat.mul_div_cancel _ (by positivity),
          Nat.mod_eq_of_lt (by omega : j < 256)]
      · have h40 : (prefix39 ++ [UInt8.ofNat j]).length = 40 := by simp [hp39Len]
        rw [List.getElem_append_right (by omega)]
        simp only [h40, topBytes, List.getElem_map, List.getElem_range]
        simp only [mem2]
        rw [byteArray_write_getD _ _ 0 40 32 i (by decide) (by decide), ite_eq_left (by omega), Nat.zero_add]
        exact uint256_toByteArray_getD val (i - 40) (by omega)
  rw [keccak_evm_eq_toNat, h58]
  rfl

private theorem chainStepWord_lt (prefix39 : SpecBytes) (j v : Nat) :
    chainStepWord prefix39 j v < 2 ^ 256 := by
  unfold chainStepWord
  have hfold : ∀ (bs : SpecBytes), leanSphincs.Spec.toNat bs < 256 ^ bs.length := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => simp [leanSphincs.Spec.toNat]
    | append_singleton xs b ih =>
      unfold leanSphincs.Spec.toNat at ih ⊢
      rw [List.foldl_append, List.length_append, List.length_singleton, Nat.pow_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      omega
  have hlen : (leanSphincs.Keccak.digestBytes
      (leanSphincs.Keccak.keccak256 (prefix39 ++ [UInt8.ofNat j] ++ topBytes v 18))).length = 32 := by
    have hwb : ∀ w : UInt64, (leanSphincs.Keccak.wordBytes w).length = 8 := by
      intro w; simp [leanSphincs.Keccak.wordBytes]
    simp only [leanSphincs.Keccak.digestBytes, List.length_flatMap, hwb, List.map_const',
      Vector.length_toList, List.sum_replicate, smul_eq_mul]
  have hlt := hfold (leanSphincs.Keccak.digestBytes
    (leanSphincs.Keccak.keccak256 (prefix39 ++ [UInt8.ofNat j] ++ topBytes v 18)))
  have h256 : (256 : Nat) ^ 32 = 2 ^ 256 := by
    calc (256 : Nat) ^ 32 = (2 ^ 8) ^ 32 := rfl
      _ = 2 ^ (8 * 32) := (Nat.pow_mul 2 8 32).symm
      _ = 2 ^ 256 := rfl
  rw [hlen, h256] at hlt
  exact hlt

/-! ### Part 3: Reusable 1-step & inductive WOTS chain symbolic execution -/

private def chainStepOps (j : Nat) : List SymOp :=
  [.push32 (UInt256.ofNat (j * 2 ^ 248)), .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore,
   .push1 ⟨0x3a⟩, .push0, .keccak256]

private def chainStepOps0 : List SymOp :=
  [.push0, .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore,
   .push1 ⟨0x3a⟩, .push0, .keccak256]

private def chainRunOps : Nat → Nat → List SymOp
  | _, 0 => []
  | j, k + 1 => chainStepOps j ++ chainRunOps (j + 1) k

private theorem execSymOps_chainStep (env : ExecutionEnv .EVM) (st : SymState)
    (j : Nat) (v : UInt256) (tail : List UInt256) (prefix39 : SpecBytes)
    (hj : j < 16)
    (hstk : st.stack = v :: tail)
    (hlen : tail.length + 3 ≤ 1024)
    (haw : 3 ≤ st.aw)
    (hp39 : (st.mem.readWithPadding 0 39).data.toList = prefix39) :
    ∃ memOut,
      execSymOps env st (chainStepOps j) =
        some { st with
          stack := ⟨chainStepWord prefix39 j v.toNat⟩ :: tail
          mem := memOut
          pc := st.pc + 43
          gas := st.gas + 62 } ∧
      (memOut.readWithPadding 0 39).data.toList = prefix39 ∧
      (∀ i, i < 39 ∨ 0x48 ≤ i → memOut.data.getD i 0 = st.mem.data.getD i 0) := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk haw hp39 ⊢
  subst hstk
  have hlt1 : tail.length + 1 < 1024 := by omega
  have hlt2 : tail.length + 2 < 1024 := by omega
  have hlt0 : tail.length < 1024 := by omega
  have hle2 : tail.length + 2 ≤ 1024 := by omega
  have hle3 : tail.length + 3 ≤ 1024 := by omega
  have h27 : (⟨0x27⟩ : UInt256).toNat = 39 := by decide
  have h28 : (⟨0x28⟩ : UInt256).toNat = 40 := by decide
  have h3a : (⟨0x3a⟩ : UInt256).toNat = 58 := by decide
  have h0 : (⟨0⟩ : UInt256).toNat = 0 := by decide
  have hM1 : MachineState.M aw 39 32 = aw := machineState_M_eq_self aw 39 32 (Or.inr (by omega))
  have hM2 : MachineState.M aw 40 32 = aw := machineState_M_eq_self aw 40 32 (Or.inr (by omega))
  have hM3 : MachineState.M aw 0 58 = aw := machineState_M_eq_self aw 0 58 (Or.inr (by omega))
  obtain ⟨hHash, hp39', hpres⟩ := evm_chain_step_eq mem prefix39 j v hj hp39
  refine ⟨_, ?_, hp39', hpres⟩
  simp only [chainStepOps, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
    List.length_cons, Nat.add_assoc,
    hlt0, hlt1, hlt2, hle2, hle3,
    h27, h28, h3a, h0, hM1, hM2, hM3, memExpGas_self,
    ite_true, Option.bind_some]
  congr 1
  exact congrArg (fun s => SymState.mk s _ aw (pc + 43) (gas + 62)) (congrArg (· :: tail) hHash)

private theorem execSymOps_chainStep0 (env : ExecutionEnv .EVM) (st : SymState)
    (v : UInt256) (tail : List UInt256) (prefix39 : SpecBytes)
    (hstk : st.stack = v :: tail)
    (hlen : tail.length + 3 ≤ 1024)
    (haw : 3 ≤ st.aw)
    (hp39 : (st.mem.readWithPadding 0 39).data.toList = prefix39) :
    ∃ memOut,
      execSymOps env st chainStepOps0 =
        some { st with
          stack := ⟨chainStepWord prefix39 0 v.toNat⟩ :: tail
          mem := memOut
          pc := st.pc + 11
          gas := st.gas + 61 } ∧
      (memOut.readWithPadding 0 39).data.toList = prefix39 ∧
      (∀ i, i < 39 ∨ 0x48 ≤ i → memOut.data.getD i 0 = st.mem.data.getD i 0) := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk haw hp39 ⊢
  subst hstk
  have hlt1 : tail.length + 1 < 1024 := by omega
  have hlt2 : tail.length + 2 < 1024 := by omega
  have hlt0 : tail.length < 1024 := by omega
  have hle2 : tail.length + 2 ≤ 1024 := by omega
  have hle3 : tail.length + 3 ≤ 1024 := by omega
  have h27 : (⟨0x27⟩ : UInt256).toNat = 39 := by decide
  have h28 : (⟨0x28⟩ : UInt256).toNat = 40 := by decide
  have h3a : (⟨0x3a⟩ : UInt256).toNat = 58 := by decide
  have h0 : (⟨0⟩ : UInt256).toNat = 0 := by decide
  have hM1 : MachineState.M aw 39 32 = aw := machineState_M_eq_self aw 39 32 (Or.inr (by omega))
  have hM2 : MachineState.M aw 40 32 = aw := machineState_M_eq_self aw 40 32 (Or.inr (by omega))
  have hM3 : MachineState.M aw 0 58 = aw := machineState_M_eq_self aw 0 58 (Or.inr (by omega))
  obtain ⟨hHash, hp39', hpres⟩ := evm_chain_step_eq mem prefix39 0 v (by decide) hp39
  have hz : (UInt256.ofNat (0 * 2 ^ 248) : UInt256) = ⟨0⟩ := by decide
  rw [hz] at hHash hp39' hpres
  refine ⟨_, ?_, hp39', hpres⟩
  simp only [chainStepOps0, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
    List.length_cons, Nat.add_assoc,
    hlt0, hlt1, hlt2, hle2, hle3,
    h27, h28, h3a, h0, hM1, hM2, hM3, memExpGas_self,
    ite_true, Option.bind_some]
  congr 1
  exact congrArg (fun s => SymState.mk s _ aw (pc + 11) (gas + 61)) (congrArg (· :: tail) hHash)

private theorem execSymOps_chainRun (env : ExecutionEnv .EVM) (prefix39 : SpecBytes) :
    ∀ (k j : Nat) (st : SymState) (v : UInt256) (tail : List UInt256),
      j + k ≤ 16 →
      st.stack = v :: tail →
      tail.length + 3 ≤ 1024 →
      3 ≤ st.aw →
      (st.mem.readWithPadding 0 39).data.toList = prefix39 →
      ∃ memOut,
        execSymOps env st (chainRunOps j k) =
          some { st with
            stack := ⟨iterChainWord prefix39 v.toNat j k⟩ :: tail
            mem := memOut
            pc := st.pc + 43 * k
            gas := st.gas + 62 * k } ∧
        (memOut.readWithPadding 0 39).data.toList = prefix39 ∧
        (∀ i, i < 39 ∨ 0x48 ≤ i → memOut.data.getD i 0 = st.mem.data.getD i 0)
  | 0, j, st, v, tail, _, hstk, _, _, hp39 => by
      refine ⟨st.mem, ?_, hp39, fun _ _ => rfl⟩
      simp only [chainRunOps, execSymOps, iterChainWord, Nat.mul_zero, Nat.add_zero]
      have hv : (⟨v.toNat⟩ : UInt256) = v := by
        apply UInt256.ext; apply BitVec.eq_of_toNat_eq
        show (BitVec.ofNat 256 v.toNat).toNat = v.toNat
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt v.toBitVec.isLt
      rw [hv, ← hstk]
  | k + 1, j, st, v, tail, hle, hstk, hlen, haw, hp39 => by
      obtain ⟨mem1, h1, hp1, hpres1⟩ :=
        execSymOps_chainStep env st j v tail prefix39 (by omega) hstk hlen haw hp39
      set v1 : UInt256 := ⟨chainStepWord prefix39 j v.toNat⟩
      have hv1Nat : v1.toNat = chainStepWord prefix39 j v.toNat := by
        show (BitVec.ofNat 256 (chainStepWord prefix39 j v.toNat)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (chainStepWord_lt prefix39 j v.toNat)]
      set st1 : SymState := { st with stack := v1 :: tail, mem := mem1, pc := st.pc + 43, gas := st.gas + 62 }
      obtain ⟨mem2, h2, hp2, hpres2⟩ :=
        execSymOps_chainRun env prefix39 k (j + 1) st1 v1 tail (by omega) rfl hlen haw hp1
      refine ⟨mem2, ?_, hp2, fun i hi => (hpres2 i hi).trans (hpres1 i hi)⟩
      rw [chainRunOps, execSymOps_append, h1, Option.bind_some, h2]
      congr 1
      simp only [st1, iterChainWord, hv1Nat]
      congr 1 <;> omega

/-! ### Part 4: Reusable branch & leaf `XReaches` lemmas -/

private theorem uint256_lt_iff (a b : UInt256) : a < b ↔ a.toNat < b.toNat := Iff.rfl

private theorem uint256_lt_hi4 (d : UInt256) (c : Nat) (hc : c ≤ 15) :
    UInt256.lt d (UInt256.ofNat (c * 2 ^ 252)) = if d.toNat / 2 ^ 252 < c then ⟨1⟩ else ⟨0⟩ := by
  have hpos : 0 < 2 ^ 252 := Nat.pow_pos (Nat.succ_pos 1)
  have hclt : c * 2 ^ 252 < 2 ^ 256 := by
    have h256 : (2 : Nat) ^ 256 = 16 * 2 ^ 252 := by
      rw [show (256 : Nat) = 4 + 252 by rfl, Nat.pow_add, show (2 : Nat) ^ 4 = 16 by rfl]
    exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (by omega : c < 16) hpos) h256.symm
  have hcNat : (UInt256.ofNat (c * 2 ^ 252) : UInt256).toNat = c * 2 ^ 252 := by
    change (BitVec.ofNat 256 (c * 2 ^ 252)).toNat = c * 2 ^ 252
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt]
  have hiff : d < UInt256.ofNat (c * 2 ^ 252) ↔ d.toNat / 2 ^ 252 < c := by
    rw [uint256_lt_iff, hcNat]
    exact (Nat.div_lt_iff_lt_mul hpos).symm
  unfold UInt256.lt UInt256.fromBool
  by_cases h : d.toNat / 2 ^ 252 < c
  · rw [ite_eq_left h, decide_eq_true (hiff.mpr h)]; rfl
  · rw [ite_eq_right h, decide_eq_false (fun h' => h (hiff.mp h'))]; rfl

private theorem uint256_gt_hi4 (d : UInt256) (c : Nat) (hc : c ≤ 15) :
    UInt256.gt (UInt256.ofNat (c * 2 ^ 252)) d = if d.toNat / 2 ^ 252 < c then ⟨1⟩ else ⟨0⟩ := by
  unfold UInt256.gt
  exact uint256_lt_hi4 d c hc

private theorem gas_sub_ge (g : UInt256) (a b : Nat) (h : a + b ≤ g.toNat) (ha : a < 2 ^ 256) :
    b ≤ (g - UInt256.ofNat a).toNat := by
  have hle : (UInt256.ofNat a).toBitVec ≤ g.toBitVec := by
    rw [BitVec.le_def]
    show (BitVec.ofNat 256 a).toNat ≤ g.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; omega
  show b ≤ (g.toBitVec - (UInt256.ofNat a).toBitVec).toNat
  rw [BitVec.toNat_sub_of_le hle]
  have haNat : (UInt256.ofNat a).toBitVec.toNat = a := by
    show (BitVec.ofNat 256 a).toNat = a
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  rw [haNat]
  change b ≤ g.toNat - a; omega

private theorem gas_sub_combine (g : UInt256) (a b : Nat) :
    (g - UInt256.ofNat a) - UInt256.ofNat b = g - UInt256.ofNat (a + b) := by
  apply UInt256.ext
  change (g.toBitVec - BitVec.ofNat 256 a) - BitVec.ofNat 256 b =
    g.toBitVec - BitVec.ofNat 256 (a + b)
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

private theorem uint256_ofNat_toNat_id (x : UInt256) : UInt256.ofNat x.toNat = x := by
  apply UInt256.ext; apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 256 x.toNat).toNat = x.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem xreaches_branch_lt
    {s : EVM.State} {d v retPc : UInt256} {rest : List UInt256}
    {pc0 pcJumpi target c : Nat} {hasJd taken : Bool} {fuel : Nat}
    {ops : List SymOp}
    (hcode : s.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s.pc = ⟨pc0⟩)
    (hpcBound : pc0 < 0x2000)
    (hpcJumpi : pcJumpi = pc0 + (if hasJd then 39 else 38))
    (hstk : s.stack = d :: v :: retPc :: rest)
    (hlen : rest.length + 5 ≤ 1024)
    (hc : c ≤ 15)
    (hops : ops = (if hasJd then [.jumpdest] else []) ++ [.push32 (UInt256.ofNat (c * 2 ^ 252)), .dup 2, .lt, .push2 ⟨target⟩])
    (hchk : checkCode Bridge.Artifact.deployedBytecode pc0 ops = true)
    (hdec : decode Bridge.Artifact.deployedBytecode ⟨pcJumpi⟩ = some (.StackMemFlow .JUMPI, .none))
    (htaken : (d.toNat / 2 ^ 252 < c) ↔ taken = true)
    (hjd : taken = true → Bridge.Statement.deployedValidJumps.contains ⟨target⟩ = true)
    (hgas : (if hasJd then 23 else 22) ≤ s.gasAvailable.toNat) :
    XReaches Bridge.Statement.deployedValidJumps
      (fuel + (if hasJd then 6 else 5) + 1) s (fuel + 1)
      { s with
        pc := if taken then ⟨target⟩ else UInt256.ofNat (pcJumpi + 1)
        gasAvailable := s.gasAvailable - UInt256.ofNat (if hasJd then 23 else 22)
        execLength := s.execLength + (if hasJd then 6 else 5) } := by
  have hpcNat : s.pc.toNat = pc0 := by
    rw [hpc]; show (BitVec.ofNat 256 pc0).toNat = pc0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcode' : checkCode s.executionEnv.code s.pc.toNat ops = true := by
    rw [hcode, hpcNat]; exact hchk
  have hlt3 : rest.length + 3 < 1024 := by omega
  have hlt4 : rest.length + 4 < 1024 := by omega
  have hle3 : rest.length + 3 ≤ 1024 := by omega
  have hle5 : rest.length + 5 ≤ 1024 := by omega
  have hcond : UInt256.lt d (UInt256.ofNat (c * 2 ^ 252)) = if taken then ⟨1⟩ else ⟨0⟩ := by
    rw [uint256_lt_hi4 d c hc]
    cases taken
    · have hnot : ¬ (d.toNat / 2 ^ 252 < c) := fun h => by exact Bool.false_ne_true (htaken.mp h)
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    · have hlt : d.toNat / 2 ^ 252 < c := htaken.mpr rfl
      simp only [hlt, ↓reduceIte]
  set bGas : Nat := if hasJd then 13 else 12
  set stMid : SymState :=
    { stack := ⟨target⟩ :: (if taken then ⟨1⟩ else ⟨0⟩) :: d :: v :: retPc :: rest
      mem := s.memory, aw := s.activeWords.toNat, pc := pcJumpi, gas := bGas }
  have hrun : execSymOps s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 }
      ops = some stMid := by
    rw [hops, hstk, hpcNat]
    cases hasJd <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
        execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
        List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Nat.add_assoc, hlt3, hlt4, hle3, hle5,
        (by decide : 1 ≤ 2 ∧ 2 ≤ 13), true_and, Option.bind_some, hcond]
      simp only [stMid, bGas, hpcJumpi, Bool.false_eq_true, ↓reduceIte]
  have hR1 := XReaches_of_execSymOps (validJumps := Bridge.Statement.deployedValidJumps) (fuel := fuel + 1)
    hcode' hrun (by dsimp [stMid, bGas]; cases hasJd <;> simp at hgas ⊢ <;> omega)
    (by dsimp [stMid]; cases hasJd <;> simp at hpcJumpi ⊢ <;> omega) s.activeWords.toBitVec.isLt
  have hopsLen : ops.length = if hasJd then 5 else 4 := by
    rw [hops]; cases hasJd <;> rfl
  set sMid : EVM.State :=
    { s with
      stack := stMid.stack
      memory := stMid.mem
      activeWords := UInt256.ofNat stMid.aw
      pc := UInt256.ofNat stMid.pc
      gasAvailable := s.gasAvailable - UInt256.ofNat stMid.gas
      execLength := s.execLength + ops.length }
  have hDecJ : decodeAt sMid = (.JUMPI, none) := by
    unfold decodeAt; dsimp only [sMid, stMid]; rw [hcode]
    have hpcEq : UInt256.ofNat pcJumpi = ⟨pcJumpi⟩ := rfl
    rw [hpcEq, hdec]; rfl
  have hGasJ : 10 ≤ sMid.gasAvailable.toNat := by
    dsimp only [sMid, stMid, bGas]
    cases hasJd <;> exact gas_sub_ge s.gasAvailable _ 10 (by simp at hgas ⊢; omega) (by decide)
  cases taken
  · have hJ := XReaches.of_stepAt (xStepAt_JUMPI_false (validJumps := Bridge.Statement.deployedValidJumps)
      (fuel := fuel) hDecJ (dest := ⟨target⟩) (rest := d :: v :: retPc :: rest) rfl (by simp; omega) hGasJ)
    have hT := XReaches.trans hR1 hJ
    rw [hopsLen] at hT
    have hfuelEq : fuel + 1 + (if hasJd then 5 else 4) + 1 = fuel + (if hasJd then 6 else 5) + 1 := by
      cases hasJd <;> simp
    rw [hfuelEq] at hT
    have hpcSucc : UInt256.ofNat (pcJumpi + 1) = UInt256.ofNat pcJumpi + UInt256.ofNat 1 := by
      apply UInt256.ext; change BitVec.ofNat 256 (pcJumpi + 1) = BitVec.ofNat 256 pcJumpi + BitVec.ofNat 256 1
      rw [BitVec.ofNat_add]
    convert hT using 1
    cases hasJd <;>
    · simp only [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, sMid, stMid, bGas, hopsLen,
        uint256_ofNat_toNat_id, Bool.false_eq_true, ↓reduceIte, hstk, gas_sub_combine, hpcSucc, Nat.add_assoc]
  · have hJ := XReaches.of_stepAt (xStepAt_JUMPI_true (validJumps := Bridge.Statement.deployedValidJumps)
      (fuel := fuel) hDecJ (dest := ⟨target⟩) (cond := ⟨1⟩) (rest := d :: v :: retPc :: rest)
      rfl (by decide) (hjd rfl) (by simp; omega) hGasJ)
    have hT := XReaches.trans hR1 hJ
    rw [hopsLen] at hT
    have hfuelEq : fuel + 1 + (if hasJd then 5 else 4) + 1 = fuel + (if hasJd then 6 else 5) + 1 := by
      cases hasJd <;> simp
    rw [hfuelEq] at hT
    convert hT using 1
    cases hasJd <;>
    · simp only [stepPre, sMid, stMid, bGas, hopsLen, uint256_ofNat_toNat_id,
        Bool.false_eq_true, ↓reduceIte, hstk, gas_sub_combine, Nat.add_assoc]

private theorem xreaches_branch_gt
    {s : EVM.State} {d v retPc : UInt256} {rest : List UInt256}
    {pc0 pcJumpi target c : Nat} {hasJd taken : Bool} {fuel : Nat}
    {ops : List SymOp}
    (hcode : s.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s.pc = ⟨pc0⟩)
    (hpcBound : pc0 < 0x2000)
    (hpcJumpi : pcJumpi = pc0 + (if hasJd then 38 else 37))
    (hstk : s.stack = d :: v :: retPc :: rest)
    (hlen : rest.length + 5 ≤ 1024)
    (hc : c ≤ 15)
    (hops : ops = (if hasJd then [.jumpdest] else []) ++ [.push32 (UInt256.ofNat (c * 2 ^ 252)), .gt, .push2 ⟨target⟩])
    (hchk : checkCode Bridge.Artifact.deployedBytecode pc0 ops = true)
    (hdec : decode Bridge.Artifact.deployedBytecode ⟨pcJumpi⟩ = some (.StackMemFlow .JUMPI, .none))
    (htaken : (d.toNat / 2 ^ 252 < c) ↔ taken = true)
    (hjd : taken = true → Bridge.Statement.deployedValidJumps.contains ⟨target⟩ = true)
    (hgas : (if hasJd then 20 else 19) ≤ s.gasAvailable.toNat) :
    XReaches Bridge.Statement.deployedValidJumps
      (fuel + (if hasJd then 5 else 4) + 1) s (fuel + 1)
      { s with
        stack := v :: retPc :: rest
        pc := if taken then ⟨target⟩ else UInt256.ofNat (pcJumpi + 1)
        gasAvailable := s.gasAvailable - UInt256.ofNat (if hasJd then 20 else 19)
        execLength := s.execLength + (if hasJd then 5 else 4) } := by
  have hpcNat : s.pc.toNat = pc0 := by
    rw [hpc]; show (BitVec.ofNat 256 pc0).toNat = pc0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcode' : checkCode s.executionEnv.code s.pc.toNat ops = true := by
    rw [hcode, hpcNat]; exact hchk
  have hlt3 : rest.length + 3 < 1024 := by omega
  have hle3 : rest.length + 3 ≤ 1024 := by omega
  have hle4 : rest.length + 4 ≤ 1024 := by omega
  have hcond : UInt256.gt (UInt256.ofNat (c * 2 ^ 252)) d = if taken then ⟨1⟩ else ⟨0⟩ := by
    rw [uint256_gt_hi4 d c hc]
    cases taken
    · have hnot : ¬ (d.toNat / 2 ^ 252 < c) := fun h => by exact Bool.false_ne_true (htaken.mp h)
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    · have hlt : d.toNat / 2 ^ 252 < c := htaken.mpr rfl
      simp only [hlt, ↓reduceIte]
  set bGas : Nat := if hasJd then 10 else 9
  set stMid : SymState :=
    { stack := ⟨target⟩ :: (if taken then ⟨1⟩ else ⟨0⟩) :: v :: retPc :: rest
      mem := s.memory, aw := s.activeWords.toNat, pc := pcJumpi, gas := bGas }
  have hrun : execSymOps s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 }
      ops = some stMid := by
    rw [hops, hstk, hpcNat]
    cases hasJd <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
        execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
        List.length_cons, Nat.add_assoc, hlt3, hle3, hle4,
        Option.bind_some, hcond]
      simp only [stMid, bGas, hpcJumpi, Bool.false_eq_true, ↓reduceIte]
  have hR1 := XReaches_of_execSymOps (validJumps := Bridge.Statement.deployedValidJumps) (fuel := fuel + 1)
    hcode' hrun (by dsimp [stMid, bGas]; cases hasJd <;> simp at hgas ⊢ <;> omega)
    (by dsimp [stMid]; cases hasJd <;> simp at hpcJumpi ⊢ <;> omega) s.activeWords.toBitVec.isLt
  have hopsLen : ops.length = if hasJd then 4 else 3 := by
    rw [hops]; cases hasJd <;> rfl
  set sMid : EVM.State :=
    { s with
      stack := stMid.stack
      memory := stMid.mem
      activeWords := UInt256.ofNat stMid.aw
      pc := UInt256.ofNat stMid.pc
      gasAvailable := s.gasAvailable - UInt256.ofNat stMid.gas
      execLength := s.execLength + ops.length }
  have hDecJ : decodeAt sMid = (.JUMPI, none) := by
    unfold decodeAt; dsimp only [sMid, stMid]; rw [hcode]
    have hpcEq : UInt256.ofNat pcJumpi = ⟨pcJumpi⟩ := rfl
    rw [hpcEq, hdec]; rfl
  have hGasJ : 10 ≤ sMid.gasAvailable.toNat := by
    dsimp only [sMid, stMid, bGas]
    cases hasJd <;> exact gas_sub_ge s.gasAvailable _ 10 (by simp at hgas ⊢; omega) (by decide)
  cases taken
  · have hJ := XReaches.of_stepAt (xStepAt_JUMPI_false (validJumps := Bridge.Statement.deployedValidJumps)
      (fuel := fuel) hDecJ (dest := ⟨target⟩) (rest := v :: retPc :: rest) rfl (by simp; omega) hGasJ)
    have hT := XReaches.trans hR1 hJ
    rw [hopsLen] at hT
    have hfuelEq : fuel + 1 + (if hasJd then 4 else 3) + 1 = fuel + (if hasJd then 5 else 4) + 1 := by
      cases hasJd <;> simp
    rw [hfuelEq] at hT
    have hpcSucc : UInt256.ofNat (pcJumpi + 1) = UInt256.ofNat pcJumpi + UInt256.ofNat 1 := by
      apply UInt256.ext; change BitVec.ofNat 256 (pcJumpi + 1) = BitVec.ofNat 256 pcJumpi + BitVec.ofNat 256 1
      rw [BitVec.ofNat_add]
    convert hT using 1
    cases hasJd <;>
    · simp only [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, sMid, stMid, bGas, hopsLen,
        uint256_ofNat_toNat_id, Bool.false_eq_true, ↓reduceIte, gas_sub_combine, hpcSucc, Nat.add_assoc]
  · have hJ := XReaches.of_stepAt (xStepAt_JUMPI_true (validJumps := Bridge.Statement.deployedValidJumps)
      (fuel := fuel) hDecJ (dest := ⟨target⟩) (cond := ⟨1⟩) (rest := v :: retPc :: rest)
      rfl (by decide) (hjd rfl) (by simp; omega) hGasJ)
    have hT := XReaches.trans hR1 hJ
    rw [hopsLen] at hT
    have hfuelEq : fuel + 1 + (if hasJd then 4 else 3) + 1 = fuel + (if hasJd then 5 else 4) + 1 := by
      cases hasJd <;> simp
    rw [hfuelEq] at hT
    convert hT using 1
    cases hasJd <;>
    · simp only [stepPre, sMid, stMid, bGas, hopsLen, uint256_ofNat_toNat_id,
        Bool.false_eq_true, ↓reduceIte, gas_sub_combine, Nat.add_assoc]

private theorem xreaches_leaf_run
    {s : EVM.State} {v retPc : UInt256} {rest : List UInt256}
    {prefix39 : SpecBytes} {start pc0 pcJump : Nat} {hasJd hasPop : Bool}
    {ops : List SymOp}
    (hcode : s.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s.pc = ⟨pc0⟩)
    (hpcBound : pc0 < 0x2000)
    (hstart : 1 ≤ start ∧ start ≤ 15)
    (hstk : if hasPop then ∃ d, s.stack = d :: v :: retPc :: rest else s.stack = v :: retPc :: rest)
    (hlen : rest.length + 5 ≤ 1024)
    (haw : 3 ≤ s.activeWords.toNat)
    (hret : Bridge.Statement.deployedValidJumps.contains retPc = true)
    (hp39 : (s.memory.readWithPadding 0 39).data.toList = prefix39)
    (hops : ops = (if hasJd then [.jumpdest] else []) ++ (if hasPop then [.pop] else []) ++
      chainRunOps start (15 - start) ++ [.swap 1])
    (hpcJump : pcJump = pc0 + (if hasJd then 1 else 0) + (if hasPop then 1 else 0) + 43 * (15 - start) + 1)
    (hchk : checkCode Bridge.Artifact.deployedBytecode pc0 ops = true)
    (hdec : decode Bridge.Artifact.deployedBytecode ⟨pcJump⟩ = some (.StackMemFlow .JUMP, .none))
    (hgas : (if hasJd then 1 else 0) + (if hasPop then 2 else 0) + 62 * (15 - start) + 11 ≤ s.gasAvailable.toNat) :
    ∃ s',
      XReaches Bridge.Statement.deployedValidJumps
        ((if hasJd then 1 else 0) + (if hasPop then 1 else 0) + 8 * (15 - start) + 2 + 1) s 1 s' ∧
      s'.pc = retPc ∧
      s'.gasAvailable = s.gasAvailable -
        UInt256.ofNat ((if hasJd then 1 else 0) + (if hasPop then 2 else 0) + 62 * (15 - start) + 11) ∧
      PreservesWideBuf s s' ∧
      PreservesScratchPrefix 0x27 s s' ∧
      PreservesScratchPrefix 0x08 s s' ∧
      PreservesActiveWords s s' ∧
      PreservesWorld s s' ∧
      ReturnsWord (Model.chain prefix39 v.toNat start (15 - start)) rest s' := by
  have hpcNat : s.pc.toNat = pc0 := by
    rw [hpc]; show (BitVec.ofNat 256 pc0).toNat = pc0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcode' : checkCode s.executionEnv.code s.pc.toNat ops = true := by
    rw [hcode, hpcNat]; exact hchk
  set st0 : SymState :=
    { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := pc0, gas := 0 }
  set stPre : SymState :=
    { stack := v :: retPc :: rest
      mem := s.memory, aw := s.activeWords.toNat
      pc := pc0 + (if hasJd then 1 else 0) + (if hasPop then 1 else 0)
      gas := (if hasJd then 1 else 0) + (if hasPop then 2 else 0) }
  have hPre : execSymOps s.executionEnv st0
      ((if hasJd then [.jumpdest] else []) ++ (if hasPop then [.pop] else [])) = some stPre := by
    cases hasJd <;> cases hasPop
    · simp only [Bool.false_eq_true, ↓reduceIte] at hstk ⊢
      simp [st0, stPre, hstk, execSymOps]
    · simp only [Bool.false_eq_true, ↓reduceIte] at hstk ⊢
      rcases hstk with ⟨d, hd⟩
      have hle3 : rest.length + 3 ≤ 1024 := by omega
      simp [st0, stPre, hd, execSymOps, SymOp.step, List.length_cons, hle3]
    · simp only [Bool.false_eq_true, ↓reduceIte] at hstk ⊢
      have hle2 : rest.length + 2 ≤ 1024 := by omega
      simp [st0, stPre, hstk, execSymOps, SymOp.step, List.length_cons, hle2]
    · simp only [↓reduceIte] at hstk ⊢
      rcases hstk with ⟨d, hd⟩
      have hle3 : rest.length + 3 ≤ 1024 := by omega
      simp [st0, stPre, hd, execSymOps, SymOp.step, List.length_cons, hle3]
  obtain ⟨memOut, hRun, hp39Out, hPres⟩ :=
    execSymOps_chainRun s.executionEnv prefix39 (15 - start) start stPre v (retPc :: rest)
      (by omega) rfl (by simp; omega) haw hp39
  set wRes : UInt256 := ⟨iterChainWord prefix39 v.toNat start (15 - start)⟩
  set stAfterRun : SymState :=
    { stPre with
      stack := wRes :: retPc :: rest
      mem := memOut
      pc := stPre.pc + 43 * (15 - start)
      gas := stPre.gas + 62 * (15 - start) }
  set stEnd : SymState :=
    { stAfterRun with
      stack := retPc :: wRes :: rest
      pc := pcJump
      gas := (if hasJd then 1 else 0) + (if hasPop then 2 else 0) + 62 * (15 - start) + 3 }
  have hSwap : execSymOps s.executionEnv stAfterRun [.swap 1] = some stEnd := by
    have hle2 : rest.length + 2 ≤ 1024 := by omega
    simp only [execSymOps, SymOp.step, stAfterRun, stEnd, stPre,
      swapStack_1, List.length_cons, hle2, (by decide : 1 ≤ 1 ∧ 1 ≤ 7),
      true_and, ite_true, hpcJump]
  have hExecAll : execSymOps s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 }
      ops = some stEnd := by
    rw [hpcNat, hops, execSymOps_append, execSymOps_append]
    change (execSymOps s.executionEnv st0 _ >>= _) >>= _ = _
    rw [hPre]
    simp only [Bind.bind, Option.bind]
    rw [hRun]
    exact hSwap
  have hopsLen : ops.length = (if hasJd then 1 else 0) + (if hasPop then 1 else 0) + 8 * (15 - start) + 1 := by
    have hrunLen : ∀ k j, (chainRunOps j k).length = 8 * k := by
      intro k; induction k with
      | zero => intro j; rfl
      | succ k ih => intro j; simp [chainRunOps, chainStepOps, ih]; omega
    rw [hops]; simp only [List.length_append, List.length_singleton, hrunLen]
    cases hasJd <;> cases hasPop <;> simp
  have hR1 := XReaches_of_execSymOps (validJumps := Bridge.Statement.deployedValidJumps) (fuel := 1)
    hcode' hExecAll (by dsimp [stEnd]; omega)
    (by dsimp [stEnd]; cases hasJd <;> cases hasPop <;> simp at hpcJump ⊢ <;> omega) s.activeWords.toBitVec.isLt
  set sMid : EVM.State :=
    { s with
      stack := stEnd.stack
      memory := stEnd.mem
      activeWords := UInt256.ofNat stEnd.aw
      pc := UInt256.ofNat stEnd.pc
      gasAvailable := s.gasAvailable - UInt256.ofNat stEnd.gas
      execLength := s.execLength + ops.length }
  have hDecJ : decodeAt sMid = (.JUMP, none) := by
    unfold decodeAt; dsimp only [sMid, stEnd]; rw [hcode]
    have hpcEq : UInt256.ofNat pcJump = ⟨pcJump⟩ := rfl
    rw [hpcEq, hdec]; rfl
  have hGasJ : 8 ≤ sMid.gasAvailable.toNat := by
    dsimp only [sMid, stEnd]
    exact gas_sub_ge s.gasAvailable _ 8 (by omega)
      (by cases hasJd <;> cases hasPop <;> simp <;> omega)
  have hJump := XReaches.of_stepAt (xStepAt_JUMP (validJumps := Bridge.Statement.deployedValidJumps)
    (fuel := 0) hDecJ (dest := retPc) (rest := wRes :: rest) rfl hret (by simp; omega) hGasJ)
  set sEnd : EVM.State := { stepPre 8 sMid with stack := wRes :: rest, pc := retPc }
  have hT := XReaches.trans hR1 hJump
  rw [hopsLen] at hT
  have hFuel : 1 + ((if hasJd then 1 else 0) + (if hasPop then 1 else 0) + 8 * (15 - start) + 1) + 1 =
      (if hasJd then 1 else 0) + (if hasPop then 1 else 0) + 8 * (15 - start) + 2 + 1 := by omega
  rw [hFuel] at hT
  refine ⟨sEnd, hT, rfl, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
  · simp only [sEnd, stepPre, sMid, stEnd, gas_sub_combine]
  · intro off n hoff hend
    exact readWithPadding_eq_of_getD memOut s.memory off n
      (by unfold wideBufEnd at hend; omega)
      (fun i _ => hPres (off + i) (Or.inr (by unfold wideBufStart at hoff; omega)))
  · exact readWithPadding_eq_of_getD memOut s.memory 0 0x27 (by decide)
      (fun i hi => by simpa using hPres i (Or.inl hi))
  · exact readWithPadding_eq_of_getD memOut s.memory 0 8 (by decide)
      (fun i hi => by simpa using hPres i (Or.inl (by omega)))
  · unfold PreservesActiveWords
    simp only [sEnd, stepPre, sMid, stEnd, stAfterRun, stPre]
    exact uint256_ofNat_toNat_id s.activeWords

private theorem xreaches_leaf_0
    {s : EVM.State} {v retPc : UInt256} {rest : List UInt256}
    {prefix39 : SpecBytes}
    (hcode : s.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s.pc = ⟨0x178a⟩)
    (hstk : s.stack = v :: retPc :: rest)
    (hlen : rest.length + 5 ≤ 1024)
    (haw : 3 ≤ s.activeWords.toNat)
    (hret : Bridge.Statement.deployedValidJumps.contains retPc = true)
    (hp39 : (s.memory.readWithPadding 0 39).data.toList = prefix39)
    (hchk : checkCode Bridge.Artifact.deployedBytecode 0x178a
      ([.jumpdest] ++ chainStepOps0 ++ chainRunOps 1 14 ++ [.swap 1]) = true)
    (hdec : decode Bridge.Artifact.deployedBytecode ⟨0x19f1⟩ = some (.StackMemFlow .JUMP, .none))
    (hgas : 941 ≤ s.gasAvailable.toNat) :
    ∃ s',
      XReaches Bridge.Statement.deployedValidJumps 124 s 1 s' ∧
      s'.pc = retPc ∧
      s'.gasAvailable = s.gasAvailable - UInt256.ofNat 941 ∧
      PreservesWideBuf s s' ∧
      PreservesScratchPrefix 0x27 s s' ∧
      PreservesScratchPrefix 0x08 s s' ∧
      PreservesActiveWords s s' ∧
      PreservesWorld s s' ∧
      ReturnsWord (Model.chain prefix39 v.toNat 0 15) rest s' := by
  have hpcNat : s.pc.toNat = 0x178a := by rw [hpc]; decide
  set ops := [.jumpdest] ++ chainStepOps0 ++ chainRunOps 1 14 ++ [.swap 1]
  have hcode' : checkCode s.executionEnv.code s.pc.toNat ops = true := by
    rw [hcode, hpcNat]; exact hchk
  set st0 : SymState :=
    { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := 0x178a, gas := 0 }
  set st1 : SymState :=
    { stack := v :: retPc :: rest, mem := s.memory, aw := s.activeWords.toNat, pc := 0x178b, gas := 1 }
  have hJd : execSymOps s.executionEnv st0 [.jumpdest] = some st1 := by
    have hle2 : rest.length + 2 ≤ 1024 := by omega
    simp [st0, st1, hstk, execSymOps, SymOp.step, List.length_cons, hle2]
  obtain ⟨mem1, hStep0, hp39_1, hPres1⟩ :=
    execSymOps_chainStep0 s.executionEnv st1 v (retPc :: rest) prefix39 rfl (by simp; omega) haw hp39
  set v1 : UInt256 := ⟨chainStepWord prefix39 0 v.toNat⟩
  have hv1Nat : v1.toNat = chainStepWord prefix39 0 v.toNat := by
    show (BitVec.ofNat 256 (chainStepWord prefix39 0 v.toNat)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (chainStepWord_lt prefix39 0 v.toNat)]
  set st2 : SymState := { st1 with stack := v1 :: retPc :: rest, mem := mem1, pc := 0x1796, gas := 62 }
  obtain ⟨memOut, hRun, hp39Out, hPres2⟩ :=
    execSymOps_chainRun s.executionEnv prefix39 14 1 st2 v1 (retPc :: rest)
      (by decide) rfl (by simp; omega) haw hp39_1
  set wRes : UInt256 := ⟨iterChainWord prefix39 v.toNat 0 15⟩
  have hwRes : (⟨iterChainWord prefix39 v1.toNat 1 14⟩ : UInt256) = wRes := by
    simp [wRes, iterChainWord, hv1Nat]
  set st3 : SymState := { st2 with stack := wRes :: retPc :: rest, mem := memOut, pc := 0x19f0, gas := 930 }
  set stEnd : SymState := { st3 with stack := retPc :: wRes :: rest, pc := 0x19f1, gas := 933 }
  have hSwap : execSymOps s.executionEnv st3 [.swap 1] = some stEnd := by
    have hle2 : rest.length + 2 ≤ 1024 := by omega
    simp only [execSymOps, SymOp.step, st3, stEnd, st2, st1,
      swapStack_1, List.length_cons, hle2, (by decide : 1 ≤ 1 ∧ 1 ≤ 7),
      true_and, ite_true]
  have hExecAll : execSymOps s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 }
      ops = some stEnd := by
    rw [hpcNat]; dsimp only [ops]
    rw [execSymOps_append, execSymOps_append, execSymOps_append]
    change (((execSymOps s.executionEnv st0 [.jumpdest] >>= _) >>= _) >>= _) = _
    rw [hJd]
    simp only [Bind.bind, Option.bind]
    rw [hStep0]
    change (execSymOps s.executionEnv st2 (chainRunOps 1 14) >>= _) = _
    rw [hRun]
    simp only [Bind.bind, Option.bind]
    simpa only [st3, st2, st1, hwRes] using hSwap
  have hopsLen : ops.length = 122 := by decide
  have hR1 := XReaches_of_execSymOps (validJumps := Bridge.Statement.deployedValidJumps) (fuel := 1)
    hcode' hExecAll (by dsimp [stEnd]; omega) (by dsimp [stEnd]; decide) s.activeWords.toBitVec.isLt
  set sMid : EVM.State :=
    { s with
      stack := stEnd.stack
      memory := stEnd.mem
      activeWords := UInt256.ofNat stEnd.aw
      pc := UInt256.ofNat stEnd.pc
      gasAvailable := s.gasAvailable - UInt256.ofNat stEnd.gas
      execLength := s.execLength + ops.length }
  have hDecJ : decodeAt sMid = (.JUMP, none) := by
    unfold decodeAt; dsimp only [sMid, stEnd]; rw [hcode]
    have hpcEq : UInt256.ofNat 0x19f1 = ⟨0x19f1⟩ := rfl
    rw [hpcEq, hdec]; rfl
  have hGasJ : 8 ≤ sMid.gasAvailable.toNat := by
    dsimp only [sMid, stEnd]
    exact gas_sub_ge s.gasAvailable 933 8 (by omega) (by decide)
  have hJump := XReaches.of_stepAt (xStepAt_JUMP (validJumps := Bridge.Statement.deployedValidJumps)
    (fuel := 0) hDecJ (dest := retPc) (rest := wRes :: rest) rfl hret (by simp; omega) hGasJ)
  set sEnd : EVM.State := { stepPre 8 sMid with stack := wRes :: rest, pc := retPc }
  have hT := XReaches.trans hR1 hJump
  rw [hopsLen] at hT
  have hPres : ∀ i, i < 39 ∨ 0x48 ≤ i → memOut.data.getD i 0 = s.memory.data.getD i 0 :=
    fun i hi => (hPres2 i hi).trans (hPres1 i hi)
  refine ⟨sEnd, hT, rfl, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl⟩
  · simp only [sEnd, stepPre, sMid, stEnd, gas_sub_combine]
  · intro off n hoff hend
    exact readWithPadding_eq_of_getD memOut s.memory off n
      (by unfold wideBufEnd at hend; omega)
      (fun i _ => hPres (off + i) (Or.inr (by unfold wideBufStart at hoff; omega)))
  · exact readWithPadding_eq_of_getD memOut s.memory 0 0x27 (by decide)
      (fun i hi => by simpa using hPres i (Or.inl hi))
  · exact readWithPadding_eq_of_getD memOut s.memory 0 8 (by decide)
      (fun i hi => by simpa using hPres i (Or.inl (by omega)))
  · unfold PreservesActiveWords
    simp only [sEnd, stepPre, sMid, stEnd, st3, st2, st1]
    exact uint256_ofNat_toNat_id s.activeWords
"""


def emit_budgets_and_main(blocks, paths, owners):
    lines = []
    lines.append("/-! ### Part 5: Exact step/gas tables & `X_chain_contract` -/\n")
    lines.append("/-- Exact EVM steps of `fun_chain` (`0x0376 → retPc`) as a function of `start = d / 2^252`. -/")
    lines.append("def chainStepsExact : Nat → Nat")
    for s in range(16):
        lines.append(f"  | {s:2d} => {paths[s][0]}")
    lines.append("  | _  => 0\n")

    lines.append("/-- Exact Cancun gas of `fun_chain` (`0x0376 → retPc`, at `aw ≥ 3`) as a function of `start = d / 2^252`. -/")
    lines.append("def chainGasExact : Nat → Nat")
    for s in range(16):
        lines.append(f"  | {s:2d} => {paths[s][1]}")
    lines.append("  | _  => 0\n")

    lines.append("theorem chainStepsExact_le (start : Nat) : chainStepsExact start ≤ 152 := by")
    lines.append("  rcases start with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [chainStepsExact]\n")

    lines.append("theorem chainGasExact_le (start : Nat) : chainGasExact start ≤ 1053 := by")
    lines.append("  rcases start with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [chainGasExact]\n")

    for i, b in enumerate(blocks):
        pc0 = b[0][0]
        term = b[-1][1]
        mod = owners[f"chainChunk{i}"]
        if term == "jumpi":
            c_val = [o[2] for o in b if o[1] == "push32"][0] >> 252
            target = [o[2] for o in b if o[1] == "push2"][0]
            cmp_op = [o[1] for o in b if o[1] in ("lt", "gt")][0]
            has_jd = (b[0][1] == "jumpdest")
            jd_s = "[.jumpdest]" if has_jd else "[]"
            if cmp_op == "lt":
                rhs = f"{jd_s} ++ [.push32 (UInt256.ofNat ({c_val} * 2 ^ 252)), .dup 2, .lt, .push2 ⟨{target:#x}⟩]"
            else:
                rhs = f"{jd_s} ++ [.push32 (UInt256.ofNat ({c_val} * 2 ^ 252)), .gt, .push2 ⟨{target:#x}⟩]"
            lines.append(f"private theorem chk_b{i} : checkCode Bridge.Artifact.deployedBytecode {pc0:#x} ({rhs}) = true :=")
            lines.append(f"  {mod}.checkCode_chainChunk{i}\n")
        else:
            has_jd = (b[0][1] == "jumpdest")
            has_pop = (b[0][1] == "pop")
            keccaks = sum(1 for o in b if o[1] == "keccak256")
            start = 15 - keccaks
            if start == 0:
                rhs = "[.jumpdest] ++ chainStepOps0 ++ chainRunOps 1 14 ++ [.swap 1]"
            else:
                jd_s = "[.jumpdest]" if has_jd else "[]"
                pop_s = "[.pop]" if has_pop else "[]"
                rhs = f"{jd_s} ++ {pop_s} ++ chainRunOps {start} {15 - start} ++ [.swap 1]"
            lines.append(f"private theorem chk_b{i} : checkCode Bridge.Artifact.deployedBytecode {pc0:#x} ({rhs}) = true :=")
            lines.append(f"  {mod}.checkCode_chainChunk{i}\n")

    lines.append("""/-- Exact, sound `XReaches` contract for `fun_chain` (`0x0376 → retPc`):
    for any 256-bit `d`, runs `15 - d.toNat / 2 ^ 252` WOTS hash iterations in exact
    `chainStepsExact (d.toNat / 2 ^ 252)` steps (≤ 152) and `chainGasExact (d.toNat / 2 ^ 252)`
    Cancun gas (≤ 1053) at `aw ≥ 3`, preserving `[0x60, 0x31e)`, `[0x00, 0x27)`, `[0x00, 0x08)`,
    `activeWords`, and world state, and returning `Model.chain`. -/
theorem X_chain_contract
    (s : EVM.State) (retPc : UInt256) (rest : List UInt256)
    (d v : UInt256) (prefix39 : SpecBytes)
    (hEntry : SubroutineEntry 0x0376 s retPc)
    (hStack : s.stack = d :: v :: retPc :: rest)
    (hStackLen : rest.length + 5 ≤ 1024)
    (hGas : chainGasExact (d.toNat / 2 ^ 252) ≤ s.gasAvailable.toNat)
    (hAw : 3 ≤ s.activeWords.toNat)
    (hp39 : (s.memory.readWithPadding 0 39).data.toList = prefix39) :
    ∃ fuel0 fuel1 s',
      XReaches Bridge.Statement.deployedValidJumps fuel0 s fuel1 s' ∧
      s'.pc = retPc ∧
      Steps fuel0 fuel1 = chainStepsExact (d.toNat / 2 ^ 252) ∧
      GasSpent s s' = chainGasExact (d.toNat / 2 ^ 252) ∧
      PreservesWideBuf s s' ∧
      PreservesScratchPrefix 0x27 s s' ∧
      PreservesScratchPrefix 0x08 s s' ∧
      PreservesActiveWords s s' ∧
      PreservesWorld s s' ∧
      ReturnsWord
        (Model.chain prefix39 v.toNat (d.toNat / 2 ^ 252) (15 - d.toNat / 2 ^ 252)) rest s' := by
  rcases hEntry with ⟨hcode, hpc, hJ, _⟩
  have hGasSpent : ∀ (s' : EVM.State) (g : Nat),
      g ≤ s.gasAvailable.toNat → g < 2 ^ 256 →
      s'.gasAvailable = s.gasAvailable - UInt256.ofNat g →
      GasSpent s s' = g := by
    intro s' g hgle hglt hgeq
    unfold GasSpent; rw [hgeq]
    have hle : (UInt256.ofNat g).toBitVec ≤ s.gasAvailable.toBitVec := by
      rw [BitVec.le_def]
      show (BitVec.ofNat 256 g).toNat ≤ s.gasAvailable.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hglt]; exact hgle
    show s.gasAvailable.toNat - (s.gasAvailable.toBitVec - (UInt256.ofNat g).toBitVec).toNat = g
    rw [BitVec.toNat_sub_of_le hle]
    have hgNat : (UInt256.ofNat g).toBitVec.toNat = g := by
      show (BitVec.ofNat 256 g).toNat = g
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hglt]
    rw [hgNat]; change s.gasAvailable.toNat - (s.gasAvailable.toNat - g) = g; omega
  have hStartLt : d.toNat / 2 ^ 252 < 16 := by
    have hlt := d.toBitVec.isLt
    have h256 : (2 : Nat) ^ 256 = 16 * 2 ^ 252 := by
      rw [show (256 : Nat) = 4 + 252 by rfl, Nat.pow_add, show (2 : Nat) ^ 4 = 16 by rfl]
    rw [h256] at hlt
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (Nat.succ_pos 1))).mpr hlt
  rcases chain_internal_jds with
    ⟨hjd_03ed, hjd_041b, hjd_049c, hjd_0546, hjd_05f5, hjd_0743, hjd_0848, hjd_099e,
     hjd_0af9, hjd_0cce, hjd_0ea5, hjd_1081, hjd_12d5, hjd_1507, hjd_178a⟩
  generalize hStart : d.toNat / 2 ^ 252 = start at hStartLt hGas ⊢
  interval_cases start""")

    for start in range(16):
        total_steps, total_gas, steps_list = paths[start]
        lines.append(f"  · -- start = {start} ({15 - start} WOTS hashes, {total_steps} EVM steps, {total_gas} gas)")
        lines.append("    simp only [chainStepsExact, chainGasExact] at hGas ⊢")
        rem_steps = total_steps
        spent_gas = 0
        cur_s = "s"
        for k, step in enumerate(steps_list):
            if step[0] == "branch":
                _, bi, pc0, pc_term, cmp_op, has_jd, c_val, target, taken, next_pc, b_steps, b_gas = step
                rem_after = rem_steps - b_steps
                has_jd_s = "true" if has_jd else "false"
                taken_s = "true" if taken else "false"
                dec_mod = owners[f"decode_chain_{pc_term:04x}"]
                dec_thm = f"{dec_mod}.decode_chain_{pc_term:04x}"
                jd_arg = f"(fun _ => hjd_{target:04x})" if taken else "(fun h => by cases h)"
                fn = "xreaches_branch_lt" if cmp_op == "lt" else "xreaches_branch_gt"
                hpc_arg = "hpc" if k == 0 else "rfl"
                if spent_gas == 0:
                    hgas_arg = "(by simp; omega)"
                else:
                    hgas_arg = f"(gas_sub_ge s.gasAvailable {spent_gas} _ (by simp; omega) (by decide))"
                lines.append(f"    have hb{k} := {fn} (s := {cur_s}) (d := d) (v := v) (retPc := retPc) (rest := rest)")
                lines.append(f"      (pc0 := {pc0:#x}) (pcJumpi := {pc_term:#x}) (target := {target:#x}) (c := {c_val})")
                lines.append(f"      (hasJd := {has_jd_s}) (taken := {taken_s}) (fuel := {rem_after})")
                lines.append(f"      hcode {hpc_arg} (by decide) (by decide) hStack hStackLen (by decide)")
                lines.append(f"      rfl chk_b{bi} {dec_thm} (by rw [hStart]; decide) {jd_arg} {hgas_arg}")
                next_s = f"s{k + 1}"
                spent_gas += b_gas
                if cmp_op == "gt":
                    lines.append(f"    set {next_s} : EVM.State := {{ s with stack := v :: retPc :: rest, pc := ⟨{next_pc:#x}⟩, gasAvailable := s.gasAvailable - UInt256.ofNat {spent_gas}, execLength := s.execLength + {total_steps - rem_after} }}")
                else:
                    lines.append(f"    set {next_s} : EVM.State := {{ s with pc := ⟨{next_pc:#x}⟩, gasAvailable := s.gasAvailable - UInt256.ofNat {spent_gas}, execLength := s.execLength + {total_steps - rem_after} }}")
                f_eq = ", Bool.false_eq_true" if (not has_jd or not taken) else ""
                if k > 0:
                    lines.append(f"    have hb{k}' : XReaches Bridge.Statement.deployedValidJumps {rem_steps + 1} {cur_s} {rem_after + 1} {next_s} := by")
                    lines.append(f"      convert hb{k} using 1")
                    lines.append(f"      · simp")
                    lines.append(f"      · simp only [{next_s}, {cur_s}, gas_sub_combine, Nat.add_assoc{f_eq}, ↓reduceIte]; rfl")
                else:
                    lines.append(f"    have hb{k}' : XReaches Bridge.Statement.deployedValidJumps {rem_steps + 1} {cur_s} {rem_after + 1} {next_s} := by")
                    lines.append(f"      convert hb{k} using 1")
                    lines.append(f"      · simp")
                    lines.append(f"      · simp only [{next_s}{f_eq}, ↓reduceIte]; rfl")
                cur_s = next_s
                rem_steps = rem_after
            else:
                _, bi, pc0, pc_term, has_jd, has_pop, b_steps, b_gas = step
                dec_mod = owners[f"decode_chain_{pc_term:04x}"]
                dec_thm = f"{dec_mod}.decode_chain_{pc_term:04x}"
                hgas_arg = f"(gas_sub_ge s.gasAvailable {spent_gas} _ (by simp; omega) (by decide))"
                if start == 0:
                    lines.append("    obtain ⟨sEnd, hLeaf, hpcEnd, hgasEnd, hWide, hP27, hP08, hAwEnd, hWorld, hRet⟩ :=")
                    lines.append(f"      xreaches_leaf_0 (s := {cur_s}) (v := v) (retPc := retPc) (rest := rest) (prefix39 := prefix39)")
                    lines.append(f"        hcode rfl rfl hStackLen hAw hJ hp39 chk_b{bi} {dec_thm} {hgas_arg}")
                else:
                    has_jd_s = "true" if has_jd else "false"
                    has_pop_s = "true" if has_pop else "false"
                    hstk_leaf = "⟨d, hStack⟩" if has_pop else "rfl"
                    lines.append("    obtain ⟨sEnd, hLeaf, hpcEnd, hgasEnd, hWide, hP27, hP08, hAwEnd, hWorld, hRet⟩ :=")
                    lines.append(f"      xreaches_leaf_run (s := {cur_s}) (v := v) (retPc := retPc) (rest := rest) (prefix39 := prefix39)")
                    lines.append(f"        (start := {start}) (pc0 := {pc0:#x}) (pcJump := {pc_term:#x}) (hasJd := {has_jd_s}) (hasPop := {has_pop_s})")
                    lines.append(f"        hcode rfl (by decide) (by decide) {hstk_leaf} hStackLen hAw hJ hp39")
                    lines.append(f"        rfl (by decide) chk_b{bi} {dec_thm} {hgas_arg}")
                chain_expr = "hLeaf"
                for idx in range(len(steps_list) - 2, -1, -1):
                    chain_expr = f"XReaches.trans hb{idx}' ({chain_expr})"
                lines.append(f"    have hAll : XReaches Bridge.Statement.deployedValidJumps {total_steps + 1} s 1 sEnd := {chain_expr}")
                lines.append(f"    have hGasEnd' : sEnd.gasAvailable = s.gasAvailable - UInt256.ofNat {total_gas} := by")
                if start == 0:
                    lines.append(f"      rw [hgasEnd]; simp only [{cur_s}, gas_sub_combine]")
                else:
                    lines.append(f"      rw [hgasEnd]; simp only [{cur_s}, gas_sub_combine]; rfl")
                lines.append(f"    exact ⟨{total_steps + 1}, 1, sEnd, hAll, hpcEnd, rfl, hGasSpent sEnd {total_gas} hGas (by decide) hGasEnd',")
                lines.append("      hWide, hP27, hP08, hAwEnd, hWorld, hRet⟩")

    lines.append("\nend Bridge.Subroutines.XReachesChain\n")
    lines.append("#print axioms Bridge.Subroutines.XReachesChain.X_chain_contract\n")
    return "\n".join(lines)


def main():
    blocks, paths = analyze()
    owners = chunk_owner()
    out = "\n".join([
        STATIC_PREAMBLE,
        emit_jumpdests(),
        STATIC_CORE,
        emit_budgets_and_main(blocks, paths, owners),
    ])
    dest = ROOT / "Bridge/Subroutines/XReachesChain.lean"
    dest.write_text(out)
    print(f"Wrote {dest} ({len(out.splitlines())} lines, {dest.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
