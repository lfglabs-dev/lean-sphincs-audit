import Bridge.Subroutines.XReachesDispatcherFull

/-!
# Certified `EvmYul.EVM.X` Invalid-ABI Revert Paths (`Bridge.Subroutines.XReachesDispatcherReverts`)

Remaining 5 ABI-validation revert paths (`0x0053`, `0x0071`, `0x007c`, `0x0091`, `0x009d`)
jumping to `0x00a6` (`REVERT(0, 0)`) in `≤ 274` Cancun execution gas.
Currently tracked as explicit `sorry` leaves on `feat/spec-bridge` until `Hyp_dispatcher` is closed.
-/

namespace Bridge.Subroutines.XReachesDispatcherReverts

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Subroutines.XReachesDispatcherProof
open Bridge.Subroutines.XReachesDispatcherFull

/-- **Case 4 (`calldata.size < 164` after valid selector and `weiValue = 0`)**:
    reverts at `0x00a6` with `ByteArray.empty` in `122` gas. -/
theorem X_short_abi_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ s0.executionEnv.calldata.size)
    (hszLt164 : s0.executionEnv.calldata.size < 164)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 122 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 35) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 122 := by
  sorry

/-- **Case 5 (`relOff > 2^64 - 1`)**: reverts at `0x00a6` with `ByteArray.empty` in `174` gas. -/
theorem X_bad_relOff_bound_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelOver : 0xffffffffffffffff < (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 174 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 50) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 174 := by
  sorry

/-- **Case 6 (`relOff ≤ 2^64 - 1`, `relOff + 36 > calldata.size`)**:
    reverts at `0x00a6` with `ByteArray.empty` in `204` gas. -/
theorem X_bad_relOff_fit_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelNoFit : s0.executionEnv.calldata.size < (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 204 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 58) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 204 := by
  sorry

/-- **Case 7 (`sigLen > 2^64 - 1`)**: reverts at `0x00a6` with `ByteArray.empty` in `241` gas. -/
theorem X_bad_sigLen_bound_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelFit : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤ s0.executionEnv.calldata.size)
    (hLenOver : 0xffffffffffffffff < (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
      ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 241 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 68) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 241 := by
  sorry

/-- **Case 8 (`sigLen ≤ 2^64 - 1`, `relOff + 36 + sigLen > calldata.size`)**:
    reverts at `0x00a6` with `ByteArray.empty` in `274` gas. -/
theorem X_bad_sigLen_fit_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelFit : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤ s0.executionEnv.calldata.size)
    (hLenBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
      ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤ 0xffffffffffffffff)
    (hLenNoFit : s0.executionEnv.calldata.size <
      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
        ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 274 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 77) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 274 := by
  sorry

end Bridge.Subroutines.XReachesDispatcherReverts
