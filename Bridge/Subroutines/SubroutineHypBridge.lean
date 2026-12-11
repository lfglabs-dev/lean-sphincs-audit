import Bridge.Subroutines.SubroutineContracts

/-!
# `Hyp_fors` / `Hyp_path` / `Hyp_wots` from the five subroutine leaves

`X_fors_contract`, `X_path5_contract`, `X_path18_contract`, `X_chain_contract`
and `X_wots_contract` (`Bridge.Subroutines.SubroutineContracts`) give the
return pc, `PreservesWorld`, the returned word, and an exact gas spend.
`Bridge.Statement.IsInternalReturn` asks only for those, under the real
ceilings `forsGas = 1363`, `pathGas = 2313`, `wotsGas = 65604`.
-/

namespace Bridge.Subroutines.SubroutineHypBridge

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Statement
open Bridge.Subroutines.SubroutineContracts

theorem gas_under {s s' : EVM.State} {spent budget : Nat}
    (hEq : GasSpent s s' = spent) (hLe : spent ≤ budget) :
    s.gasAvailable.toNat - s'.gasAvailable.toNat ≤ budget := by
  unfold GasSpent at hEq
  omega

theorem fors_budget_le : forsBudget.2 ≤ forsGas := by decide

theorem path5_budget_le : path5Budget.2 ≤ pathGas := by decide

theorem path18_budget_le : path18Budget.2 ≤ pathGas := by decide

theorem chain_gas_le (steps : Nat) (h : steps ≤ 15) :
    chainGas steps ≤ Bridge.Statement.wotsGas := by
  unfold chainGas Bridge.Statement.wotsGas
  omega

theorem wots_budget_le : SubroutineContracts.wotsGas ≤ Bridge.Statement.wotsGas := by
  unfold SubroutineContracts.wotsGas chainGas Bridge.Statement.wotsGas
  decide

/-- `IsInternalEntry` fixes the stack to `retPc :: args`, which is
`CallStack retPc args []`. -/
theorem callStack_of_entry {s : EVM.State} {pc retPc : UInt256} {args : List UInt256}
    {gas : Nat} (h : IsInternalEntry s pc retPc args gas) :
    CallStack retPc args [] s := by
  rcases h with ⟨_, _, hstack, _⟩
  simpa [CallStack] using hstack

theorem head_of_cons {w : Nat} {rest : List UInt256} {s' : EVM.State}
    (h : s'.stack = ⟨w⟩ :: rest) : s'.stack.head? = some ⟨w⟩ := by
  simp [h]

theorem hyp_fors : Bridge.Statement.Hyp_fors := by
  intro s retPc t base p hE
  have hCall := callStack_of_entry hE
  rcases hE with ⟨hcode, hpc, _, hJ, haw, hgas⟩
  have hgas' : forsBudget.2 ≤ s.gasAvailable.toNat := le_trans fors_budget_le hgas
  obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
    X_fors_contract s retPc [] t base p 0 [] [] 0 0
      ⟨hcode, hpc, hJ, haw⟩ hCall hgas' haw
  refine ⟨fuel0, fuel1, s', Model.fors 0 [] [] base.toNat p.toNat 0 0, hR, ?_⟩
  exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet, gas_under hGas fors_budget_le⟩

theorem hyp_path : Bridge.Statement.Hyp_path := by
  intro s retPc h0 e p base hE
  rcases hE with h5 | h18
  · have hCall := callStack_of_entry h5
    rcases h5 with ⟨hcode, hpc, _, hJ, haw, hgas⟩
    have hgas' : path5Budget.2 ≤ s.gasAvailable.toNat := le_trans path5_budget_le hgas
    obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
      X_path5_contract s retPc [] h0 e p base [] (fun _ => default)
        ⟨hcode, hpc, hJ, haw⟩ hCall hgas' haw
    refine ⟨fuel0, fuel1, s',
      Model.path5 [] base.toNat e.toNat h0.toNat p.toNat (fun _ => default), hR, ?_⟩
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet, gas_under hGas path5_budget_le⟩
  · have hCall := callStack_of_entry h18
    rcases h18 with ⟨hcode, hpc, _, hJ, haw, hgas⟩
    have hgas' : path18Budget.2 ≤ s.gasAvailable.toNat := le_trans path18_budget_le hgas
    obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
      X_path18_contract s retPc [] h0 e p base [] (fun _ => default)
        ⟨hcode, hpc, hJ, haw⟩ hCall hgas' haw
    refine ⟨fuel0, fuel1, s',
      Model.path18 [] base.toNat e.toNat h0.toNat p.toNat (fun _ => default), hR, ?_⟩
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet, gas_under hGas path18_budget_le⟩

theorem hyp_wots : Bridge.Statement.Hyp_wots := by
  intro s retPc hE
  rcases hE with ⟨d, v, hChain⟩ | ⟨M, p, base, hWots⟩
  · have hCall := callStack_of_entry hChain
    rcases hChain with ⟨hcode, hpc, _, hJ, haw, hgas⟩
    have hsteps : (0 : Nat) ≤ 15 := by decide
    have hgas' : chainGas 0 ≤ s.gasAvailable.toNat := le_trans (chain_gas_le 0 hsteps) hgas
    obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
      X_chain_contract s retPc [] d v [] 0
        ⟨hcode, hpc, hJ, haw⟩ hCall hsteps hgas' haw
    refine ⟨fuel0, fuel1, s', Model.chain [] v.toNat (d.toNat / 2 ^ 252) 0, hR, ?_⟩
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, head_of_cons hRet, gas_under hGas (chain_gas_le 0 hsteps)⟩
  · have hCall := callStack_of_entry hWots
    rcases hWots with ⟨hcode, hpc, _, hJ, haw, hgas⟩
    have hgas' : SubroutineContracts.wotsGas ≤ s.gasAvailable.toNat :=
      le_trans wots_budget_le hgas
    obtain ⟨fuel0, fuel1, s', hR, hpc', _, hGas, _, _, _, hW, hRet⟩ :=
      X_wots_contract s retPc [] M p base [] (fun _ => default) (fun _ => 0)
        ⟨hcode, hpc, hJ, haw⟩ hCall hgas' haw
    let okWord :=
      Compiler.CompilationModel.Denote.boolWord
        (Model.wots [] M.toNat p.toNat base.toNat (fun _ => default) (fun _ => 0)).1
    refine ⟨fuel0, fuel1, s', okWord, hR, ?_⟩
    have hTop : s'.stack.head? = some ⟨okWord⟩ := by
      have hEq : s'.stack = ⟨okWord⟩ :: _ := hRet
      exact head_of_cons hEq
    exact ⟨hpc', hW.1, hW.2.1, hW.2.2, hTop, gas_under hGas wots_budget_le⟩

end Bridge.Subroutines.SubroutineHypBridge
