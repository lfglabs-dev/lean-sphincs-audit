/-
  Auto-generated from `artifacts/LeanSphincs.irOptimizedAst.json` (`solc 0.8.33+commit.64118f21`).
  Includes pure Lean Yul pretty-printer (`printYulDeployedObject`) for normalized round-trip
  verification against `artifacts/LeanSphincs.irOptimized.yul` in `scripts/check_pins.py`.
-/
import Mathlib.Data.Finmap
import EvmYul.Yul.Ast

namespace Bridge.Artifact

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- Render a Yul `PrimOp` as its canonical Yul builtin identifier. -/
def primOpYulName : PrimOp → String
  | .ADD => "add"
  | .AND => "and"
  | .BYTE => "byte"
  | .CALLDATACOPY => "calldatacopy"
  | .CALLDATALOAD => "calldataload"
  | .CALLDATASIZE => "calldatasize"
  | .CALLVALUE => "callvalue"
  | .EQ => "eq"
  | .GT => "gt"
  | .ISZERO => "iszero"
  | .KECCAK256 => "keccak256"
  | .LT => "lt"
  | .MLOAD => "mload"
  | .MSTORE => "mstore"
  | .MSTORE8 => "mstore8"
  | .MUL => "mul"
  | .OR => "or"
  | .RETURN => "return"
  | .REVERT => "revert"
  | .SHL => "shl"
  | .SHR => "shr"
  | .SLT => "slt"
  | .SUB => "sub"
  | op => toString op

/-- Render a `UInt256` literal in decimal (canonical normalized form). -/
def litToDecString (v : UInt256) : String := toString v.toNat

/-- Pure Lean Yul expression pretty-printer. -/
partial def printYulExpr : Expr → String
  | .Lit v => litToDecString v
  | .Var x => x
  | .Call (.inl op) args =>
      let as := ", ".intercalate (args.map printYulExpr)
      s!"{primOpYulName op}({as})"
  | .Call (.inr fn) args =>
      let as := ", ".intercalate (args.map printYulExpr)
      s!"{fn}({as})"

mutual
  /-- Pure Lean Yul statement pretty-printer tracking declared identifiers to distinguish `let x := e` from `x := e`. -/
  partial def printYulStmt (declared : List Identifier) (indent : Nat) : Stmt → String × List Identifier
    | .Block stmts =>
        let pad := String.ofList (List.replicate indent ' ')
        let (bodyStr, _) := printYulStmtList declared (indent + 4) stmts
        (s!"{pad}\{\n{bodyStr}{pad}}\n", declared)
    | .Let vars none =>
        let pad := String.ofList (List.replicate indent ' ')
        let vs := ", ".intercalate vars
        (s!"{pad}let {vs}\n", declared ++ vars)
    | .Let vars (some e) =>
        let pad := String.ofList (List.replicate indent ' ')
        let vs := ", ".intercalate vars
        let es := printYulExpr e
        if vars.all (fun v => declared.contains v) then
          (s!"{pad}{vs} := {es}\n", declared)
        else
          (s!"{pad}let {vs} := {es}\n", declared ++ vars)
    | .ExprStmtCall e =>
        let pad := String.ofList (List.replicate indent ' ')
        (s!"{pad}{printYulExpr e}\n", declared)
    | .If cond body =>
        let pad := String.ofList (List.replicate indent ' ')
        let (bodyStr, _) := printYulStmtList declared (indent + 4) body
        (s!"{pad}if {printYulExpr cond}\n{pad}\{\n{bodyStr}{pad}}\n", declared)
    | .Leave =>
        let pad := String.ofList (List.replicate indent ' ')
        (s!"{pad}leave\n", declared)
    | .Break =>
        let pad := String.ofList (List.replicate indent ' ')
        (s!"{pad}break\n", declared)
    | .Continue =>
        let pad := String.ofList (List.replicate indent ' ')
        (s!"{pad}continue\n", declared)
    | .For cond post body =>
        let pad := String.ofList (List.replicate indent ' ')
        let (postStr, _) := printYulStmtList declared (indent + 4) post
        let (bodyStr, _) := printYulStmtList declared (indent + 4) body
        (s!"{pad}for \{ } {printYulExpr cond} \{\n{postStr}{pad}} \{\n{bodyStr}{pad}}\n", declared)
    | .Switch cond _ defaultBody =>
        let pad := String.ofList (List.replicate indent ' ')
        let (defStr, _) := printYulStmtList declared (indent + 4) defaultBody
        (s!"{pad}switch {printYulExpr cond} default \{\n{defStr}{pad}}\n", declared)

  partial def printYulStmtList (declared : List Identifier) (indent : Nat) : List Stmt → String × List Identifier
    | [] => ("", declared)
    | s :: ss =>
        let (s1, decl1) := printYulStmt declared indent s
        let (s2, decl2) := printYulStmtList decl1 indent ss
        (s1 ++ s2, decl2)
end

/-- Pretty-print a Yul `FunctionDefinition` under `name`. -/
def printYulFunctionDef (name : YulFunctionName) (fn : FunctionDefinition) : String :=
  let ps := ", ".intercalate fn.params
  let retClause := if fn.rets.isEmpty then "" else " -> " ++ ", ".intercalate fn.rets
  let (bodyStr, _) := printYulStmtList (fn.params ++ fn.rets) 16 fn.body
  s!"            function {name}({ps}){retClause}\n            \{\n{bodyStr}            }\n"

/-- Runtime dispatcher `Stmt` of `LeanSphincs_20_deployed`. -/
def leanSphincsDispatcher : Stmt :=
  .Block [
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 64), .Lit (.ofNat 128)]),
    .If (.Call (.inl .ISZERO) [.Call (.inl .LT) [.Call (.inl .CALLDATASIZE) [], .Lit (.ofNat 4)]]) [
      .If (.Call (.inl .EQ) [.Lit (.ofNat 0xf2fd7e98), .Call (.inl .SHR) [.Lit (.ofNat 224), .Call (.inl .CALLDATALOAD) [.Lit (.ofNat 0)]]]) [
        .If (.Call (.inl .CALLVALUE) []) [
          .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
        ],
        .If (.Call (.inl .SLT) [.Call (.inl .ADD) [.Call (.inl .CALLDATASIZE) [], .Lit (.ofNat 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc)], .Lit (.ofNat 160)]) [
          .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
        ],
        .Let ["value0"] (some (.Call (.inr "abi_decode_bytes32_4449") [])),
        .Let ["value1"] (some (.Call (.inr "abi_decode_bytes32") [])),
        .Let ["value2"] (some (.Call (.inr "abi_decode_t_bytes32") [])),
        .Let ["value3"] (some (.Call (.inr "abi_decode_bytes32_4452") [])),
        .Let ["offset"] (some (.Call (.inl .CALLDATALOAD) [.Lit (.ofNat 132)])),
        .If (.Call (.inl .GT) [.Var "offset", .Lit (.ofNat 0xffffffffffffffff)]) [
          .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
        ],
        .If (.Call (.inl .ISZERO) [.Call (.inl .SLT) [.Call (.inl .ADD) [.Var "offset", .Lit (.ofNat 35)], .Call (.inl .CALLDATASIZE) []]]) [
          .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
        ],
        .Let ["length"] (some (.Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Lit (.ofNat 4), .Var "offset"]])),
        .If (.Call (.inl .GT) [.Var "length", .Lit (.ofNat 0xffffffffffffffff)]) [
          .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
        ],
        .If (.Call (.inl .GT) [.Call (.inl .ADD) [.Call (.inl .ADD) [.Var "offset", .Var "length"], .Lit (.ofNat 36)], .Call (.inl .CALLDATASIZE) []]) [
          .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
        ],
        .ExprStmtCall (.Call (.inr "fun_verify") [.Var "value0", .Var "value1", .Var "value2", .Var "value3", .Call (.inl .ADD) [.Var "offset", .Lit (.ofNat 36)], .Var "length"])
      ]
    ],
    .ExprStmtCall (.Call (.inl .REVERT) [.Lit (.ofNat 0), .Lit (.ofNat 0)])
  ]

/-- Outlined Yul helper `abi_decode_bytes32_4449` in `LeanSphincs_20_deployed`. -/
def yulFn_abi_decode_bytes32_4449 : FunctionDefinition :=
  .Def [] ["value"] [
    .Let ["value"] (some (.Call (.inl .CALLDATALOAD) [.Lit (.ofNat 4)]))
  ]

/-- Outlined Yul helper `abi_decode_bytes32` in `LeanSphincs_20_deployed`. -/
def yulFn_abi_decode_bytes32 : FunctionDefinition :=
  .Def [] ["value"] [
    .Let ["value"] (some (.Call (.inl .CALLDATALOAD) [.Lit (.ofNat 36)]))
  ]

/-- Outlined Yul helper `abi_decode_t_bytes32` in `LeanSphincs_20_deployed`. -/
def yulFn_abi_decode_t_bytes32 : FunctionDefinition :=
  .Def [] ["value"] [
    .Let ["value"] (some (.Call (.inl .CALLDATALOAD) [.Lit (.ofNat 68)]))
  ]

/-- Outlined Yul helper `abi_decode_bytes32_4452` in `LeanSphincs_20_deployed`. -/
def yulFn_abi_decode_bytes32_4452 : FunctionDefinition :=
  .Def [] ["value"] [
    .Let ["value"] (some (.Call (.inl .CALLDATALOAD) [.Lit (.ofNat 100)]))
  ]

/-- Outlined Yul helper `usr$fors` in `LeanSphincs_20_deployed`. -/
def yulFn_usr_fors : FunctionDefinition :=
  .Def ["usr$t", "usr$base", "usr$p"] ["usr$h"] [
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Call (.inl .CALLDATALOAD) [.Var "usr$p"]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Var "usr$base", .Var "usr$t"]]),
    .Let ["usr$b"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 18)], .Lit (.ofNat 18)]),
    .Let ["usr$t_1"] (some (.Call (.inl .SHR) [.Lit (.ofNat 1), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_1"], .Lit (.ofNat 0x100000000)]]),
    .Let ["usr$b_1"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_1", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_1", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_1"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 36)], .Lit (.ofNat 18)]),
    .Let ["usr$t_2"] (some (.Call (.inl .SHR) [.Lit (.ofNat 2), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_2"], .Lit (.ofNat 0x200000000)]]),
    .Let ["usr$b_2"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_2", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_2", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_2"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 54)], .Lit (.ofNat 18)]),
    .Let ["usr$t_3"] (some (.Call (.inl .SHR) [.Lit (.ofNat 3), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_3"], .Lit (.ofNat 0x300000000)]]),
    .Let ["usr$b_3"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_3", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_3", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_3"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 72)], .Lit (.ofNat 18)]),
    .Let ["usr$t_4"] (some (.Call (.inl .SHR) [.Lit (.ofNat 4), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_4"], .Lit (.ofNat 0x400000000)]]),
    .Let ["usr$b_4"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_4", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_4", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_4"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 90)], .Lit (.ofNat 18)]),
    .Let ["usr$t_5"] (some (.Call (.inl .SHR) [.Lit (.ofNat 5), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_5"], .Lit (.ofNat 0x500000000)]]),
    .Let ["usr$b_5"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_5", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_5", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_5"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 108)], .Lit (.ofNat 18)]),
    .Let ["usr$t_6"] (some (.Call (.inl .SHR) [.Lit (.ofNat 6), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_6"], .Lit (.ofNat 0x600000000)]]),
    .Let ["usr$b_6"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_6", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_6", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_6"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 126)], .Lit (.ofNat 18)]),
    .Let ["usr$t_7"] (some (.Call (.inl .SHR) [.Lit (.ofNat 7), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_7"], .Lit (.ofNat 0x700000000)]]),
    .Let ["usr$b_7"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_7", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_7", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_7"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 144)], .Lit (.ofNat 18)]),
    .Let ["usr$t_8"] (some (.Call (.inl .SHR) [.Lit (.ofNat 8), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_8"], .Lit (.ofNat 0x800000000)]]),
    .Let ["usr$b_8"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_8", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_8", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_8"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 162)], .Lit (.ofNat 18)]),
    .Let ["usr$t_9"] (some (.Call (.inl .SHR) [.Lit (.ofNat 9), .Var "usr$t"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$t_9"], .Lit (.ofNat 0x900000000)]]),
    .Let ["usr$b_9"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$t_9", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_9", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_9"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 180)], .Lit (.ofNat 18)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Call (.inl .SHR) [.Lit (.ofNat 10), .Var "usr$t"]], .Lit (.ofNat 0xa00000000)]]),
    .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]))
  ]

/-- Outlined Yul helper `usr$chain` in `LeanSphincs_20_deployed`. -/
def yulFn_usr_chain : FunctionDefinition :=
  .Def ["usr$d", "usr$v"] ["usr$h"] [
    .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0xb000000000000000000000000000000000000000000000000000000000000000)]) [
      .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x7000000000000000000000000000000000000000000000000000000000000000)]) [
        .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x4000000000000000000000000000000000000000000000000000000000000000)]) [
          .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x2000000000000000000000000000000000000000000000000000000000000000)]) [
            .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x1000000000000000000000000000000000000000000000000000000000000000)]) [
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
              .Let ["usr$v_1"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x100000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_1"]),
              .Let ["usr$v_2"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x200000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_2"]),
              .Let ["usr$v_3"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x300000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_3"]),
              .Let ["usr$v_4"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x400000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_4"]),
              .Let ["usr$v_5"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x500000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_5"]),
              .Let ["usr$v_6"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_6"]),
              .Let ["usr$v_7"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_7"]),
              .Let ["usr$v_8"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_8"]),
              .Let ["usr$v_9"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_9"]),
              .Let ["usr$v_10"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_10"]),
              .Let ["usr$v_11"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_11"]),
              .Let ["usr$v_12"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_12"]),
              .Let ["usr$v_13"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_13"]),
              .Let ["usr$v_14"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
              .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_14"]),
              .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
              .Leave
            ],
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x100000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
            .Let ["usr$v_15"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x200000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_15"]),
            .Let ["usr$v_16"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x300000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_16"]),
            .Let ["usr$v_17"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x400000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_17"]),
            .Let ["usr$v_18"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x500000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_18"]),
            .Let ["usr$v_19"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_19"]),
            .Let ["usr$v_20"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_20"]),
            .Let ["usr$v_21"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_21"]),
            .Let ["usr$v_22"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_22"]),
            .Let ["usr$v_23"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_23"]),
            .Let ["usr$v_24"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_24"]),
            .Let ["usr$v_25"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_25"]),
            .Let ["usr$v_26"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_26"]),
            .Let ["usr$v_27"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_27"]),
            .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .Leave
          ],
          .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x3000000000000000000000000000000000000000000000000000000000000000)]) [
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x200000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
            .Let ["usr$v_28"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x300000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_28"]),
            .Let ["usr$v_29"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x400000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_29"]),
            .Let ["usr$v_30"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x500000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_30"]),
            .Let ["usr$v_31"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_31"]),
            .Let ["usr$v_32"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_32"]),
            .Let ["usr$v_33"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_33"]),
            .Let ["usr$v_34"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_34"]),
            .Let ["usr$v_35"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_35"]),
            .Let ["usr$v_36"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_36"]),
            .Let ["usr$v_37"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_37"]),
            .Let ["usr$v_38"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_38"]),
            .Let ["usr$v_39"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_39"]),
            .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .Leave
          ],
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x300000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
          .Let ["usr$v_40"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x400000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_40"]),
          .Let ["usr$v_41"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x500000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_41"]),
          .Let ["usr$v_42"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_42"]),
          .Let ["usr$v_43"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_43"]),
          .Let ["usr$v_44"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_44"]),
          .Let ["usr$v_45"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_45"]),
          .Let ["usr$v_46"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_46"]),
          .Let ["usr$v_47"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_47"]),
          .Let ["usr$v_48"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_48"]),
          .Let ["usr$v_49"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_49"]),
          .Let ["usr$v_50"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_50"]),
          .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .Leave
        ],
        .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x6000000000000000000000000000000000000000000000000000000000000000)]) [
          .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x5000000000000000000000000000000000000000000000000000000000000000)]) [
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x400000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
            .Let ["usr$v_51"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x500000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_51"]),
            .Let ["usr$v_52"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_52"]),
            .Let ["usr$v_53"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_53"]),
            .Let ["usr$v_54"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_54"]),
            .Let ["usr$v_55"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_55"]),
            .Let ["usr$v_56"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_56"]),
            .Let ["usr$v_57"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_57"]),
            .Let ["usr$v_58"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_58"]),
            .Let ["usr$v_59"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_59"]),
            .Let ["usr$v_60"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
            .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_60"]),
            .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
            .Leave
          ],
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x500000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
          .Let ["usr$v_61"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_61"]),
          .Let ["usr$v_62"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_62"]),
          .Let ["usr$v_63"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_63"]),
          .Let ["usr$v_64"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_64"]),
          .Let ["usr$v_65"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_65"]),
          .Let ["usr$v_66"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_66"]),
          .Let ["usr$v_67"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_67"]),
          .Let ["usr$v_68"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_68"]),
          .Let ["usr$v_69"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_69"]),
          .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .Leave
        ],
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
        .Let ["usr$v_70"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_70"]),
        .Let ["usr$v_71"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_71"]),
        .Let ["usr$v_72"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_72"]),
        .Let ["usr$v_73"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_73"]),
        .Let ["usr$v_74"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_74"]),
        .Let ["usr$v_75"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_75"]),
        .Let ["usr$v_76"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_76"]),
        .Let ["usr$v_77"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_77"]),
        .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .Leave
      ],
      .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x9000000000000000000000000000000000000000000000000000000000000000)]) [
        .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0x8000000000000000000000000000000000000000000000000000000000000000)]) [
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
          .Let ["usr$v_78"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_78"]),
          .Let ["usr$v_79"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_79"]),
          .Let ["usr$v_80"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_80"]),
          .Let ["usr$v_81"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_81"]),
          .Let ["usr$v_82"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_82"]),
          .Let ["usr$v_83"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_83"]),
          .Let ["usr$v_84"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_84"]),
          .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .Leave
        ],
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
        .Let ["usr$v_85"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_85"]),
        .Let ["usr$v_86"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_86"]),
        .Let ["usr$v_87"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_87"]),
        .Let ["usr$v_88"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_88"]),
        .Let ["usr$v_89"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_89"]),
        .Let ["usr$v_90"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_90"]),
        .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .Leave
      ],
      .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0xa000000000000000000000000000000000000000000000000000000000000000)]) [
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
        .Let ["usr$v_91"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_91"]),
        .Let ["usr$v_92"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_92"]),
        .Let ["usr$v_93"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_93"]),
        .Let ["usr$v_94"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_94"]),
        .Let ["usr$v_95"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_95"]),
        .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .Leave
      ],
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
      .Let ["usr$v_96"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_96"]),
      .Let ["usr$v_97"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_97"]),
      .Let ["usr$v_98"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_98"]),
      .Let ["usr$v_99"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_99"]),
      .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .Leave
    ],
    .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0xe000000000000000000000000000000000000000000000000000000000000000)]) [
      .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0xd000000000000000000000000000000000000000000000000000000000000000)]) [
        .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0xc000000000000000000000000000000000000000000000000000000000000000)]) [
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
          .Let ["usr$v_100"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_100"]),
          .Let ["usr$v_101"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_101"]),
          .Let ["usr$v_102"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
          .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_102"]),
          .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
          .Leave
        ],
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
        .Let ["usr$v_103"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_103"]),
        .Let ["usr$v_104"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
        .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_104"]),
        .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
        .Leave
      ],
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
      .Let ["usr$v_105"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v_105"]),
      .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .Leave
    ],
    .If (.Call (.inl .LT) [.Var "usr$d", .Lit (.ofNat 0xf000000000000000000000000000000000000000000000000000000000000000)]) [
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 39), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$v"]),
      .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 58)])),
      .Leave
    ],
    .Let ["usr$h"] (some (.Var "usr$v"))
  ]

/-- Outlined Yul helper `usr$wots` in `LeanSphincs_20_deployed`. -/
def yulFn_usr_wots : FunctionDefinition :=
  .Def ["usr$M", "usr$p", "usr$base"] ["usr$h", "usr$ok"] [
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Var "usr$base", .Lit (.ofNat 0x7000000000000000000000000)]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 40), .Var "usr$M"]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Lit (.ofNat 58), .Var "usr$p", .Lit (.ofNat 4)]),
    .Let ["usr$digits"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 62)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 104), .Call (.inl .OR) [.Var "usr$base", .Lit (.ofNat 0x1000000000000000000000000)]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Var "usr$base"]),
    .Let ["usr$d"] (some (.Call (.inl .ADD) [.Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 112), .Var "usr$digits"], .Lit (.ofNat 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)], .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 116), .Var "usr$digits"], .Lit (.ofNat 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)]])),
    .Let ["usr$ok"] (some (.Call (.inl .EQ) [.Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 128), .Call (.inl .MUL) [.Call (.inl .ADD) [.Call (.inl .AND) [.Var "usr$d", .Lit (.ofNat 0xff00ff00ff00ff00ff00ff00ff00ff00ff)], .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 8), .Var "usr$d"], .Lit (.ofNat 0xff00ff00ff00ff00ff00ff00ff00ff00ff)]], .Lit (.ofNat 0x100010001000100010001000100010001)]], .Lit (.ofNat 0xffff)], .Lit (.ofNat 340)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 136), .Call (.inr "usr$chain") [.Var "usr$digits", .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 4)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x100000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 154), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 4), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 22)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x200000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 172), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 8), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 40)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x300000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 190), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 12), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 58)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x400000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 208), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 16), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 76)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x500000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 226), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 20), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 94)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x600000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 244), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 24), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 112)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x700000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 262), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 28), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 130)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x800000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 280), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 32), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 148)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x900000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 298), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 36), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 166)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0xa00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 316), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 40), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 184)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0xb00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 334), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 44), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 202)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0xc00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 352), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 48), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 220)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0xd00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 370), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 52), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 238)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0xe00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 388), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 56), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 256)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0xf00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 406), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 60), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 274)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1000000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 424), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 64), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 292)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1100000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 442), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 68), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 310)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1200000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 460), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 72), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 328)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1300000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 478), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 76), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 346)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1400000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 496), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 80), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 364)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1500000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 514), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 84), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 382)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1600000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 532), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 88), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 400)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1700000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 550), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 92), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 418)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1800000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 568), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 96), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 436)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1900000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 586), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 100), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 454)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1a00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 604), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 104), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 472)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1b00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 622), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 108), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 490)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1c00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 640), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 112), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 508)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1d00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 658), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 116), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 526)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1e00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 676), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 120), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 544)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x1f00000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 694), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 124), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 562)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x2000000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 712), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 128), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 580)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x2100000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 730), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 132), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 598)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x2200000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 748), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 136), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 616)]]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 35), .Lit (.ofNat 0x2300000000000000000000000000000000000000000000000000000000000000)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 766), .Call (.inr "usr$chain") [.Call (.inl .SHL) [.Lit (.ofNat 140), .Var "usr$digits"], .Call (.inl .CALLDATALOAD) [.Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 634)]]]]),
    .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 96), .Lit (.ofNat 688)]))
  ]

/-- Outlined Yul helper `usr$path5` in `LeanSphincs_20_deployed`. -/
def yulFn_usr_path5 : FunctionDefinition :=
  .Def ["usr$h0", "usr$e", "usr$p", "usr$base"] ["usr$h"] [
    .Let ["usr$b"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b", .Var "usr$h0"]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b"], .Var "usr$p", .Lit (.ofNat 18)]),
    .Let ["usr$e_1"] (some (.Call (.inl .SHR) [.Lit (.ofNat 1), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_1"], .Lit (.ofNat 0x100000000)]]),
    .Let ["usr$b_1"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_1", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_1", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_1"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 18)], .Lit (.ofNat 18)]),
    .Let ["usr$e_2"] (some (.Call (.inl .SHR) [.Lit (.ofNat 2), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_2"], .Lit (.ofNat 0x200000000)]]),
    .Let ["usr$b_2"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_2", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_2", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_2"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 36)], .Lit (.ofNat 18)]),
    .Let ["usr$e_3"] (some (.Call (.inl .SHR) [.Lit (.ofNat 3), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_3"], .Lit (.ofNat 0x300000000)]]),
    .Let ["usr$b_3"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_3", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_3", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_3"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 54)], .Lit (.ofNat 18)]),
    .Let ["usr$e_4"] (some (.Call (.inl .SHR) [.Lit (.ofNat 4), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_4"], .Lit (.ofNat 0x400000000)]]),
    .Let ["usr$b_4"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_4", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_4", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_4"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 72)], .Lit (.ofNat 18)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Call (.inl .SHR) [.Lit (.ofNat 5), .Var "usr$e"]], .Lit (.ofNat 0x500000000)]]),
    .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]))
  ]

/-- Outlined Yul helper `usr$path18` in `LeanSphincs_20_deployed`. -/
def yulFn_usr_path18 : FunctionDefinition :=
  .Def ["usr$h0", "usr$e", "usr$p", "usr$base"] ["usr$h"] [
    .Let ["usr$b"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b", .Var "usr$h0"]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b"], .Var "usr$p", .Lit (.ofNat 18)]),
    .Let ["usr$e_1"] (some (.Call (.inl .SHR) [.Lit (.ofNat 1), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_1"], .Lit (.ofNat 0x100000000)]]),
    .Let ["usr$b_1"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_1", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_1", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_1"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 18)], .Lit (.ofNat 18)]),
    .Let ["usr$e_2"] (some (.Call (.inl .SHR) [.Lit (.ofNat 2), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_2"], .Lit (.ofNat 0x200000000)]]),
    .Let ["usr$b_2"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_2", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_2", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_2"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 36)], .Lit (.ofNat 18)]),
    .Let ["usr$e_3"] (some (.Call (.inl .SHR) [.Lit (.ofNat 3), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_3"], .Lit (.ofNat 0x300000000)]]),
    .Let ["usr$b_3"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_3", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_3", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_3"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 54)], .Lit (.ofNat 18)]),
    .Let ["usr$e_4"] (some (.Call (.inl .SHR) [.Lit (.ofNat 4), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_4"], .Lit (.ofNat 0x400000000)]]),
    .Let ["usr$b_4"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_4", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_4", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_4"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 72)], .Lit (.ofNat 18)]),
    .Let ["usr$e_5"] (some (.Call (.inl .SHR) [.Lit (.ofNat 5), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_5"], .Lit (.ofNat 0x500000000)]]),
    .Let ["usr$b_5"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_5", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_5", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_5"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 90)], .Lit (.ofNat 18)]),
    .Let ["usr$e_6"] (some (.Call (.inl .SHR) [.Lit (.ofNat 6), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_6"], .Lit (.ofNat 0x600000000)]]),
    .Let ["usr$b_6"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_6", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_6", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_6"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 108)], .Lit (.ofNat 18)]),
    .Let ["usr$e_7"] (some (.Call (.inl .SHR) [.Lit (.ofNat 7), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_7"], .Lit (.ofNat 0x700000000)]]),
    .Let ["usr$b_7"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_7", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_7", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_7"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 126)], .Lit (.ofNat 18)]),
    .Let ["usr$e_8"] (some (.Call (.inl .SHR) [.Lit (.ofNat 8), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_8"], .Lit (.ofNat 0x800000000)]]),
    .Let ["usr$b_8"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_8", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_8", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_8"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 144)], .Lit (.ofNat 18)]),
    .Let ["usr$e_9"] (some (.Call (.inl .SHR) [.Lit (.ofNat 9), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_9"], .Lit (.ofNat 0x900000000)]]),
    .Let ["usr$b_9"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_9", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_9", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_9"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 162)], .Lit (.ofNat 18)]),
    .Let ["usr$e_10"] (some (.Call (.inl .SHR) [.Lit (.ofNat 10), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_10"], .Lit (.ofNat 0xa00000000)]]),
    .Let ["usr$b_10"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_10", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_10", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_10"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 180)], .Lit (.ofNat 18)]),
    .Let ["usr$e_11"] (some (.Call (.inl .SHR) [.Lit (.ofNat 11), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_11"], .Lit (.ofNat 0xb00000000)]]),
    .Let ["usr$b_11"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_11", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_11", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_11"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 198)], .Lit (.ofNat 18)]),
    .Let ["usr$e_12"] (some (.Call (.inl .SHR) [.Lit (.ofNat 12), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_12"], .Lit (.ofNat 0xc00000000)]]),
    .Let ["usr$b_12"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_12", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_12", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_12"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 216)], .Lit (.ofNat 18)]),
    .Let ["usr$e_13"] (some (.Call (.inl .SHR) [.Lit (.ofNat 13), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_13"], .Lit (.ofNat 0xd00000000)]]),
    .Let ["usr$b_13"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_13", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_13", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_13"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 234)], .Lit (.ofNat 18)]),
    .Let ["usr$e_14"] (some (.Call (.inl .SHR) [.Lit (.ofNat 14), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_14"], .Lit (.ofNat 0xe00000000)]]),
    .Let ["usr$b_14"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_14", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_14", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_14"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 252)], .Lit (.ofNat 18)]),
    .Let ["usr$e_15"] (some (.Call (.inl .SHR) [.Lit (.ofNat 15), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_15"], .Lit (.ofNat 0xf00000000)]]),
    .Let ["usr$b_15"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_15", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_15", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_15"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 270)], .Lit (.ofNat 18)]),
    .Let ["usr$e_16"] (some (.Call (.inl .SHR) [.Lit (.ofNat 16), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_16"], .Lit (.ofNat 0x1000000000)]]),
    .Let ["usr$b_16"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_16", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_16", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_16"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 288)], .Lit (.ofNat 18)]),
    .Let ["usr$e_17"] (some (.Call (.inl .SHR) [.Lit (.ofNat 17), .Var "usr$e"])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Var "usr$e_17"], .Lit (.ofNat 0x1100000000)]]),
    .Let ["usr$b_17"] (some (.Call (.inl .BYTE) [.Call (.inl .AND) [.Var "usr$e_17", .Lit (.ofNat 1)], .Lit (.ofNat 0x283a000000000000000000000000000000000000000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Var "usr$b_17", .Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]]),
    .ExprStmtCall (.Call (.inl .CALLDATACOPY) [.Call (.inl .SUB) [.Lit (.ofNat 98), .Var "usr$b_17"], .Call (.inl .ADD) [.Var "usr$p", .Lit (.ofNat 306)], .Lit (.ofNat 18)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 8), .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$base", .Call (.inl .SHR) [.Lit (.ofNat 18), .Var "usr$e"]], .Lit (.ofNat 0x1200000000)]]),
    .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 76)]))
  ]

/-- Outlined Yul helper `fun_verify` in `LeanSphincs_20_deployed`. -/
def yulFn_fun_verify : FunctionDefinition :=
  .Def ["var_P", "var_root", "var_m0", "var_m1", "var_sig_offset", "var_sig_length"] [] [
    .If (.Call (.inl .ISZERO) [.Call (.inl .EQ) [.Var "var_sig_length", .Lit (.ofNat 5646)]]) [
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 0), .Lit (.ofNat 0)]),
      .ExprStmtCall (.Call (.inl .RETURN) [.Lit (.ofNat 0), .Lit (.ofNat 32)])
    ],
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 0), .Call (.inl .CALLDATALOAD) [.Var "var_sig_offset"]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 18), .Var "var_P"]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 36), .Var "var_root"]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 54), .Lit (.ofNat 0x286c65616e535048494e43533a6e31383a68352e352e31383a6b3136613130)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 64), .Lit (.ofNat 0x4e43533a6e31383a68352e352e31383a6b313661313077313676333654333430)]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 96), .Var "var_m0"]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 128), .Var "var_m1"]),
    .Let ["usr$d0"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 0), .Lit (.ofNat 132)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 0), .Var "var_P"]),
    .Let ["usr$tail"] (some (.Call (.inl .AND) [.Call (.inl .SHL) [.Lit (.ofNat 64), .Var "var_P"], .Lit (.ofNat 0xffffffffffffffffffff00000000000000000000000000000000000000000000)])),
    .Let ["usr$lay"] (some (.Call (.inl .OR) [.Var "usr$tail", .Call (.inl .AND) [.Call (.inl .SHL) [.Lit (.ofNat 32), .Var "usr$d0"], .Lit (.ofNat 0x7fffff00000000000000000000000000)]])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 96), .Var "var_P"]),
    .Let ["_1"] (some (.Call (.inl .OR) [.Var "usr$lay", .Call (.inl .AND) [.Var "usr$d0", .Lit (.ofNat 0x1f0000000000000000)]])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 104), .Call (.inl .OR) [.Var "_1", .Lit (.ofNat 0x4000000000000000000000000)]]),
    .Let ["usr$base"] (some (.Call (.inl .OR) [.Var "_1", .Lit (.ofNat 0x3000000000000000000000000)])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 136), .Call (.inr "usr$fors") [.Call (.inl .SHR) [.Lit (.ofNat 246), .Var "usr$d0"], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 18)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 154), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 1024), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 236), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 216)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 172), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 2048), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 226), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 414)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 190), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 3072), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 216), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 612)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 208), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 4096), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 206), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 810)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 226), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 5120), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 196), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 1008)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 244), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 6144), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 186), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 1206)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 262), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 7168), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 176), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 1404)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 280), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 8192), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 166), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 1602)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 298), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 9216), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 156), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 1800)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 316), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 0x2800), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 146), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 1998)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 334), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 0x2c00), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 136), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 2196)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 352), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 0x3000), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 126), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 2394)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 370), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 0x3400), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 116), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 2592)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 388), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 0x3800), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 106), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 2790)]]]),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 406), .Call (.inr "usr$fors") [.Call (.inl .OR) [.Lit (.ofNat 0x3c00), .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 96), .Var "usr$d0"], .Lit (.ofNat 1023)]], .Var "usr$base", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 2988)]]]),
    .Let ["usr$h"] (some (.Call (.inl .KECCAK256) [.Lit (.ofNat 96), .Lit (.ofNat 328)])),
    .Let ["usr$w0", "usr$ok0"] (some (.Call (.inr "usr$wots") [.Var "usr$h", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 3186)], .Var "_1"])),
    .If (.Call (.inl .ISZERO) [.Var "usr$ok0"]) [
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 0), .Lit (.ofNat 0)]),
      .ExprStmtCall (.Call (.inl .RETURN) [.Lit (.ofNat 0), .Lit (.ofNat 32)])
    ],
    .Let ["usr$h_1"] (some (.Call (.inr "usr$path5") [.Var "usr$w0", .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 64), .Var "usr$d0"], .Lit (.ofNat 31)], .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 3838)], .Call (.inl .OR) [.Var "usr$lay", .Lit (.ofNat 0x2000000000000000000000000)]])),
    .Let ["_2"] (some (.Call (.inl .OR) [.Var "usr$tail", .Call (.inl .AND) [.Call (.inl .SHL) [.Lit (.ofNat 27), .Var "usr$d0"], .Lit (.ofNat 0x3ffff00000000000000000000000000)]])),
    .Let ["usr$w1", "usr$ok1"] (some (.Call (.inr "usr$wots") [.Var "usr$h_1", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 3928)], .Call (.inl .OR) [.Call (.inl .OR) [.Var "_2", .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 8), .Var "usr$d0"], .Lit (.ofNat 0x1f0000000000000000)]], .Lit (.ofNat 0x1000000000000000000000000000000000000000000)]])),
    .If (.Call (.inl .ISZERO) [.Var "usr$ok1"]) [
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 0), .Lit (.ofNat 0)]),
      .ExprStmtCall (.Call (.inl .RETURN) [.Lit (.ofNat 0), .Lit (.ofNat 32)])
    ],
    .Let ["usr$h_2"] (some (.Call (.inr "usr$path5") [.Var "usr$w1", .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 72), .Var "usr$d0"], .Lit (.ofNat 31)], .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 4580)], .Call (.inl .OR) [.Var "_2", .Lit (.ofNat 0x1000000000000000002000000000000000000000000)]])),
    .Let ["usr$w2", "usr$ok2"] (some (.Call (.inr "usr$wots") [.Var "usr$h_2", .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 4670)], .Call (.inl .OR) [.Call (.inl .OR) [.Var "usr$tail", .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 13), .Var "usr$d0"], .Lit (.ofNat 0x3ffff0000000000000000)]], .Lit (.ofNat 0x2000000000000000000000000000000000000000000)]])),
    .If (.Call (.inl .ISZERO) [.Var "usr$ok2"]) [
      .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 0), .Lit (.ofNat 0)]),
      .ExprStmtCall (.Call (.inl .RETURN) [.Lit (.ofNat 0), .Lit (.ofNat 32)])
    ],
    .Let ["usr$h_3"] (some (.Call (.inr "usr$path18") [.Var "usr$w2", .Call (.inl .AND) [.Call (.inl .SHR) [.Lit (.ofNat 77), .Var "usr$d0"], .Lit (.ofNat 0x3ffff)], .Call (.inl .ADD) [.Var "var_sig_offset", .Lit (.ofNat 5322)], .Call (.inl .OR) [.Var "usr$tail", .Lit (.ofNat 0x2000000000000000002000000000000000000000000)]])),
    .ExprStmtCall (.Call (.inl .MSTORE) [.Lit (.ofNat 0), .Call (.inl .AND) [.Call (.inl .EQ) [.Call (.inl .AND) [.Var "usr$h_3", .Lit (.ofNat 0xffffffffffffffffffffffffffffffffffff0000000000000000000000000000)], .Var "var_root"], .Call (.inl .ISZERO) [.Call (.inl .OR) [.Call (.inl .SHL) [.Lit (.ofNat 144), .Var "var_P"], .Call (.inl .SHL) [.Lit (.ofNat 32), .Var "var_m1"]]]]]),
    .ExprStmtCall (.Call (.inl .RETURN) [.Lit (.ofNat 0), .Lit (.ofNat 32)])
  ]

/-- Canonical ordered function table of `LeanSphincs_20_deployed`. -/
def leanSphincsFunctionList : List (YulFunctionName × FunctionDefinition) := [
  ("abi_decode_bytes32_4449", yulFn_abi_decode_bytes32_4449),
  ("abi_decode_bytes32", yulFn_abi_decode_bytes32),
  ("abi_decode_t_bytes32", yulFn_abi_decode_t_bytes32),
  ("abi_decode_bytes32_4452", yulFn_abi_decode_bytes32_4452),
  ("usr$fors", yulFn_usr_fors),
  ("usr$chain", yulFn_usr_chain),
  ("usr$wots", yulFn_usr_wots),
  ("usr$path5", yulFn_usr_path5),
  ("usr$path18", yulFn_usr_path18),
  ("fun_verify", yulFn_fun_verify)
]

/-- `Finmap` function table for `EvmYul.Yul.Ast.YulContract`. -/
def leanSphincsFunctions : Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition) :=
  leanSphincsFunctionList.foldl (fun acc (k, v) => acc.insert k v) ∅

/-- Complete `EvmYul.Yul.Ast.YulContract` for unmodified `LeanSphincs_20_deployed`. -/
def leanSphincsYulContract : YulContract where
  dispatcher := leanSphincsDispatcher
  functions := leanSphincsFunctions

/-- Pretty-print the deployed Yul `object "LeanSphincs_20_deployed"` from the Lean AST. -/
def printLeanSphincsDeployedYul (cborHex : String) : String :=
  let (dispStr, _) := printYulStmt [] 12 leanSphincsDispatcher
  let fnsStr := "".intercalate (leanSphincsFunctionList.map (fun (k, v) => printYulFunctionDef k v))
  s!"object \"LeanSphincs_20_deployed\" \{\n    code \{\n{dispStr}{fnsStr}    }\n    data \".metadata\" hex\"{cborHex}\"\n}\n"

end Bridge.Artifact
