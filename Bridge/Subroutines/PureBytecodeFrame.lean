import Bridge.Subroutines.BytecodeJumpdestCert

/-!
# Executable-Prefix Purity & `JUMPDEST` Closure (`Bridge.Subroutines.PureBytecodeFrame`)

Certifies over the exact 11,582-byte deployed runtime bytecode of unmodified `LeanSphincs.sol`
(`Bridge.Subroutines.deployedCodeList`, compiled by pinned `solc 0.8.33+commit.64118f21`,
`viaIR=true`, `optimizer.runs=1000000`, `evmVersion="cancun"`):
1. All executable instructions lie strictly in `[0x0000, 0x2d08)` (followed by `0xfe` `INVALID`
   and the 53-byte CBOR IPFS metadata suffix).
2. Every instruction in `[0x0000, 0x2d08)` (skipping `PUSH1..PUSH32` immediate data via
   `EvmYul.EVM.nextPcAfterOp`) belongs to the strictly pure, non-state-mutating opcode set
   (zero `SSTORE`, `TSTORE`, `LOG0..LOG4`, `CALL*`, `CREATE*`, `SELFDESTRUCT`).
3. Every certified `JUMPDEST` in `deployedCodeList` lies strictly inside `[0x0000, 0x2d08)`.
4. `isPureOpcodeByte_not_state_mutating`: proves that no byte satisfying `isPureOpcodeByte`
   can be `SSTORE` (`0x55`), `TSTORE` (`0x5d`), `LOG0..LOG4` (`0xa0..0xa4`), `CREATE`/`CREATE2`
   (`0xf0`/`0xf5`), `CALL`/`CALLCODE`/`DELEGATECALL`/`STATICCALL` (`0xf1`/`0xf2`/`0xf4`/`0xfa`),
   or `SELFDESTRUCT` (`0xff`).
-/

namespace Bridge.Subroutines.PureBytecodeFrame

open EvmYul.EVM
open Bridge.Subroutines
open Compiler.Proofs.YulGeneration.BytecodeTranslationValidation

/-- End of the executable bytecode prefix (just before `0xfe` + 53-byte CBOR IPFS metadata). -/
def execPrefixEnd : Nat := 0x2d08

/-- Strictly pure, non-state-mutating EVM opcode byte predicate (never touches `accountMap`
    or `logSeries`). -/
def isPureOpcodeByte (b : UInt8) : Bool :=
  b == 0x01 || b == 0x02 || b == 0x03 ||                                -- ADD, MUL, SUB
  b == 0x10 || b == 0x11 || b == 0x12 || b == 0x14 || b == 0x15 ||      -- LT, GT, SLT, EQ, ISZERO
  b == 0x16 || b == 0x17 || b == 0x1a || b == 0x1b || b == 0x1c ||      -- AND, OR, BYTE, SHL, SHR
  b == 0x20 ||                                                          -- KECCAK256
  b == 0x34 || b == 0x35 || b == 0x36 || b == 0x37 ||                   -- CALLVALUE, CALLDATALOAD/SIZE/COPY
  b == 0x50 || b == 0x52 || b == 0x56 || b == 0x57 || b == 0x5b ||      -- POP, MSTORE, JUMP, JUMPI, JUMPDEST
  b == 0x5f || (0x60 ≤ b && b ≤ 0x7f) ||                                -- PUSH0..PUSH32
  (0x80 ≤ b && b ≤ 0x8f) ||                                             -- DUP1..DUP16
  (0x90 ≤ b && b ≤ 0x9f) ||                                             -- SWAP1..SWAP16
  b == 0xf3 || b == 0xfd                                                -- RETURN, REVERT

/-- Any opcode byte satisfying `isPureOpcodeByte` is strictly excluded from all state-mutating,
    log-emitting, and external-call EVM opcodes. -/
theorem isPureOpcodeByte_not_state_mutating (b : UInt8) (hpure : isPureOpcodeByte b = true) :
    b ≠ 0x55 ∧ b ≠ 0x5d ∧
    b ≠ 0xa0 ∧ b ≠ 0xa1 ∧ b ≠ 0xa2 ∧ b ≠ 0xa3 ∧ b ≠ 0xa4 ∧
    b ≠ 0xf0 ∧ b ≠ 0xf1 ∧ b ≠ 0xf2 ∧ b ≠ 0xf4 ∧ b ≠ 0xf5 ∧ b ≠ 0xfa ∧ b ≠ 0xff := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; subst h; simp [isPureOpcodeByte] at hpure)

/-- Walk instructions in `code` from `pc` up to `limit` using `nextPcAfterOp`, verifying every
    opcode byte satisfies `isPureOpcodeByte`. -/
def checkPurePrefixAux (code : List UInt8) (limit pc fuel : Nat) : Bool :=
  match fuel with
  | 0 => pc ≥ limit
  | fuel' + 1 =>
      if pc ≥ limit then true
      else
        match code[pc]? with
        | none => false
        | some opByte =>
            isPureOpcodeByte opByte &&
              checkPurePrefixAux code limit (nextPcAfterOp opByte pc) fuel'

/-- Pure executable-prefix check over `code[0..limit)`. -/
def checkPurePrefix (code : List UInt8) (limit : Nat) : Bool :=
  checkPurePrefixAux code limit 0 limit

-- Certify over the exact 11,582-byte `deployedCodeList`:
-- 1. Every instruction in `[0x0000, 0x2d08)` is strictly pure.
-- 2. Byte `0x2d08` is `0xfe` (`INVALID`), sealing the CBOR IPFS metadata suffix.
-- 3. All 83 certified `JUMPDEST`s lie strictly inside `[0x0000, 0x2d08)`.
#guard checkPurePrefix deployedCodeList execPrefixEnd == true
#guard deployedCodeList[execPrefixEnd]? == some 0xfe
#guard (scanValidJumpdests deployedCodeList).all (fun pc => decide (pc < execPrefixEnd)) == true

end Bridge.Subroutines.PureBytecodeFrame
