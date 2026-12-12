import Bridge.Subroutines.SubroutineContracts
import Bridge.Subroutines.XReachesFors
import Bridge.Subroutines.XReachesPath5
import Bridge.Subroutines.XReachesPath18
import Bridge.Subroutines.XReachesChain
import Bridge.Subroutines.XReachesWotsWide

/-!
# `Hyp_fors` / `Hyp_path` / `Hyp_wots` from the five proved `XReaches` leaves

Delegates directly to the five kernel-checked, `0 sorry` subroutine proofs:
- `Bridge.Subroutines.XReachesFors.X_fors_contract_general`
- `Bridge.Subroutines.XReachesPath5.X_path5_contract`
- `Bridge.Subroutines.XReachesPath18.X_path18_contract`
- `Bridge.Subroutines.XReachesChain.X_chain_contract`
- `Bridge.Subroutines.XReachesWotsWide.X_wots_contract_wide`
-/

namespace Bridge.Subroutines.SubroutineHypBridge

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Statement
open Bridge.Subroutines.SubroutineContracts

private theorem head_of_cons {w : Nat} {rest : List UInt256} {s' : EVM.State}
    (h : s'.stack = ⟨w⟩ :: rest) : s'.stack.head? = some ⟨w⟩ := by
  simp [h]

theorem hyp_fors : Bridge.Statement.Hyp_fors := by
  intro s retPc t base p hE hpBound
  rcases hE with ⟨hcode, hpc, hstk, hJ, haw, hgas⟩
  set p8 : SpecBytes := (s.memory.readWithPadding 0 8).data.toList
  set leafWord : Nat := (uInt256OfByteArray (s.executionEnv.calldata.readBytes p.toNat 32)).toNat
  set src : Nat → PhysByte := fun i =>
    ⟨(s.executionEnv.calldata.data.getD i 0).toNat, (s.executionEnv.calldata.data.getD i 0).toBitVec.isLt⟩
  obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
    XReachesFors.X_fors_contract_general s retPc [] t base p p8 leafWord src
      ⟨hcode, hpc, hJ, haw⟩ (by simpa using hstk) (by decide)
      (by unfold forsBudget forsGas at *; omega) haw rfl rfl
      (fun i _ => UInt8.ofNat_toNat) hpBound
  refine ⟨fuel0, fuel1, s', XReachesFors.forsWord p8 t.toNat base.toNat p.toNat leafWord src, hR, ?_⟩
  exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet,
    by unfold GasSpent forsBudget forsGas at *; omega⟩

theorem hyp_path : Bridge.Statement.Hyp_path := by
  intro s retPc h0 e p base hE
  set p8 : SpecBytes := (s.memory.readWithPadding 0 8).data.toList
  set src : Nat → PhysByte := fun i =>
    ⟨(s.executionEnv.calldata.data.getD i 0).toNat, (s.executionEnv.calldata.data.getD i 0).toBitVec.isLt⟩
  rcases hE with ⟨h5, hpBound⟩ | ⟨h18, hpBound⟩
  · rcases h5 with ⟨hcode, hpc, hstk, hJ, haw, hgas⟩
    obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
      XReachesPath5.X_path5_contract s retPc [] h0 e p base p8 src
        ⟨hcode, hpc, hJ, haw⟩ (by simpa using hstk) (by decide)
        (by unfold path5Budget pathGas at *; omega) haw rfl
        (fun i _ => UInt8.ofNat_toNat) hpBound
    refine ⟨fuel0, fuel1, s', Model.path5 p8 base.toNat e.toNat h0.toNat p.toNat src, hR, ?_⟩
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet,
      by unfold GasSpent path5Budget pathGas at *; omega⟩
  · rcases h18 with ⟨hcode, hpc, hstk, hJ, haw, hgas⟩
    obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
      XReachesPath18.X_path18_contract s retPc [] h0 e p base p8 src
        ⟨hcode, hpc, hJ, haw⟩ (by simpa using hstk) (by decide)
        (by unfold path18Budget pathGas at *; omega) haw rfl
        (fun i _ => UInt8.ofNat_toNat) hpBound
    refine ⟨fuel0, fuel1, s', Model.path18 p8 base.toNat e.toNat h0.toNat p.toNat src, hR, ?_⟩
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet,
      by unfold GasSpent path18Budget pathGas at *; omega⟩

theorem hyp_wots : Bridge.Statement.Hyp_wots := by
  intro s retPc hE
  rcases hE with ⟨d, v, hChain⟩ | ⟨M, p, base, hWots, hpBound, hp8Wide⟩
  · rcases hChain with ⟨hcode, hpc, hstk, hJ, haw, hgas⟩
    set prefix39 : SpecBytes := (s.memory.readWithPadding 0 39).data.toList
    have hChainLe := XReachesChain.chainGasExact_le (d.toNat / 2 ^ 252)
    obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, _, hW, hRet⟩ :=
      XReachesChain.X_chain_contract s retPc [] d v prefix39
        ⟨hcode, hpc, hJ, haw⟩ (by simpa using hstk) (by decide)
        (by unfold Bridge.Statement.wotsGas at hgas; omega) haw rfl
    refine ⟨fuel0, fuel1, s',
      Model.chain prefix39 v.toNat (d.toNat / 2 ^ 252) (15 - d.toNat / 2 ^ 252), hR, ?_⟩
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet,
      by unfold GasSpent Bridge.Statement.wotsGas at *; omega⟩
  · rcases hWots with ⟨hcode, hpc, hstk, hJ, haw, hgas⟩
    set p8 : SpecBytes := (s.memory.readWithPadding 0 8).data.toList
    set cdSrc : Nat → PhysByte := fun i =>
      ⟨(s.executionEnv.calldata.data.getD i 0).toNat, (s.executionEnv.calldata.data.getD i 0).toBitVec.isLt⟩
    set cdWord : Nat → Nat := fun i =>
      (uInt256OfByteArray (s.executionEnv.calldata.readBytes i 32)).toNat
    have hMaxEq : XReachesWotsWide.wotsGasMax = Bridge.Statement.wotsGas := by decide
    obtain ⟨s', hRpoly, hpc', hGas, _, _, _, hW, hRet, _⟩ :=
      XReachesWotsWide.X_wots_contract_wide s retPc [] M p base p8 cdSrc cdWord
        ⟨hcode, hpc, hJ, by omega⟩ (by simpa using hstk) (by decide)
        (by rw [hMaxEq]; exact hgas) haw rfl hp8Wide
        (fun i _ => UInt8.ofNat_toNat) (fun i _ => rfl) hpBound
    obtain ⟨fuel0, hR⟩ := hRpoly 0
    let okWord :=
      Compiler.CompilationModel.Denote.boolWord
        (Model.wots p8 M.toNat p.toNat base.toNat cdSrc cdWord).1
    refine ⟨fuel0, 1, s', okWord, hR, ?_⟩
    have hTop : s'.stack.head? = some ⟨okWord⟩ := by
      have hEq : s'.stack = ⟨okWord⟩ :: _ := hRet
      exact head_of_cons hEq
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, hTop,
      by unfold GasSpent at hGas; rw [hMaxEq] at hGas; exact hGas⟩

end Bridge.Subroutines.SubroutineHypBridge
