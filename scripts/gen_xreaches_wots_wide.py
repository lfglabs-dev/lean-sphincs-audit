#!/usr/bin/env python3
"""Generate Bridge/Subroutines/XReachesWotsWide.lean from Bridge/Subroutines/XReachesWots.lean.

Adds `(s'.memory.readWithPadding 0x60 8).data.toList = p8` to `X_wots_contract_of_chain`
(without editing the tracked file `XReachesWots.lean`), parameterized by
`Bridge.Subroutines.XReachesWots.ChainContract`.
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "Bridge/Subroutines/XReachesWots.lean"
OUT = ROOT / "Bridge/Subroutines/XReachesWotsWide.lean"

src = SRC.read_text()

# 1. Add import Bridge.Subroutines.XReachesWots
old_imp = "import Bridge.Keccak.Equivalence"
new_imp = "import Bridge.Keccak.Equivalence\nimport Bridge.Subroutines.XReachesWots"
assert old_imp in src
src = src.replace(old_imp, new_imp, 1)

# 2. Change namespace
old_ns = "namespace Bridge.Subroutines.XReachesWots"
new_ns = "namespace Bridge.Subroutines.XReachesWotsWide\n\nopen Bridge.Subroutines.XReachesWots (wotsFrameGas wotsGasBound ChainContract)"
assert old_ns in src
src = src.replace(old_ns, new_ns, 1)

# 3. Remove duplicate defs of wotsFrameGas, wotsGasBound, ChainContract
start_rm = src.index("/-- Exact Cancun gas of the 37 straight-line WOTS blocks")
end_rm = src.index("private theorem reaches_trans_poly")
src = src[:start_rm] + src[end_rm:]

# 4. Rename theorem & add `∧ (s'.memory.readWithPadding 0x60 8).data.toList = p8`
old_thm = """theorem X_wots_contract_of_chain
    (chainGasBound : Nat) (hChain : ChainContract chainGasBound)"""
new_thm = """theorem X_wots_contract_of_chain_wide
    (chainGasBound : Nat) (hChain : ChainContract chainGasBound)"""
assert old_thm in src
src = src.replace(old_thm, new_thm, 1)

old_ret = """      ReturnsWots (Model.wots p8 M.toNat p.toNat base.toNat cdSrc cdWord).1
        (Model.wots p8 M.toNat p.toNat base.toNat cdSrc cdWord).2 rest s' := by"""
new_ret = """      ReturnsWots (Model.wots p8 M.toNat p.toNat base.toNat cdSrc cdWord).1
        (Model.wots p8 M.toNat p.toNat base.toNat cdSrc cdWord).2 rest s' ∧
      (s'.memory.readWithPadding 0x60 8).data.toList = p8 := by"""
assert old_ret in src
src = src.replace(old_ret, new_ret, 1)

old_end = """  refine ⟨sEnd, reaches_trans_poly hR36 hR36f, hPcEnd, ?_, hPres08,
    preservesActiveWords_trans hAw36 hAwEnd, preservesWorld_trans hWorld36 hWorldEnd, ?_⟩
  · have hTot := gasSpent_trans_le hGas36 (by omega : GasSpent s36 sEnd ≤ 186)
    unfold wotsGasBound wotsFrameGas; omega
  · unfold ReturnsWots; rw [hStkEnd, hOkWord, hRootWord]

end Bridge.Subroutines.XReachesWots

#print axioms Bridge.Subroutines.XReachesWots.X_wots_contract_of_chain"""

new_end = """  have hPres60 : (sEnd.memory.readWithPadding 0x60 8).data.toList = p8 := by
    have hp8Len : p8.length = 8 := by rw [← hp8, readWithPadding_toList _ 0 8 (by decide)]; simp
    rw [hMemEnd, readWithPadding_toList _ 0x60 8 (by decide)]
    apply List.ext_getElem (by simp [hp8Len])
    intro i hi1 hi2
    have hi8 : i < 8 := by simp at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range]
    have hwi := congrArg (fun l => l[i]?) hMemFinalWide
    rw [readWithPadding_toList _ 0x60 0x2b0 (by decide), List.getElem?_map,
      List.getElem?_range (by omega : i < 0x2b0), Option.map_some,
      List.getElem?_eq_getElem (by simp [hp8Len]; omega), Option.some.injEq,
      List.getElem_append_left (by simp [hp8Len]; omega),
      List.getElem_append_left (by omega)] at hwi
    simpa using hwi
  refine ⟨sEnd, reaches_trans_poly hR36 hR36f, hPcEnd, ?_, hPres08,
    preservesActiveWords_trans hAw36 hAwEnd, preservesWorld_trans hWorld36 hWorldEnd, ?_, hPres60⟩
  · have hTot := gasSpent_trans_le hGas36 (by omega : GasSpent s36 sEnd ≤ 186)
    unfold wotsGasBound wotsFrameGas; omega
  · unfold ReturnsWots; rw [hStkEnd, hOkWord, hRootWord]

end Bridge.Subroutines.XReachesWotsWide

#print axioms Bridge.Subroutines.XReachesWotsWide.X_wots_contract_of_chain_wide"""

assert old_end in src
src = src.replace(old_end, new_end, 1)

OUT.write_text(src)
print(f"Wrote {OUT} ({src.count(chr(10))} lines)")
