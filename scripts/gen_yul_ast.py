#!/usr/bin/env python3
"""Deterministically generate `Bridge/Artifact/YulAst.lean` from `artifacts/LeanSphincs.irOptimizedAst.json`."""

from __future__ import annotations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

PRIM_MAP = {
    "add": ".ADD",
    "and": ".AND",
    "byte": ".BYTE",
    "calldatacopy": ".CALLDATACOPY",
    "calldataload": ".CALLDATALOAD",
    "calldatasize": ".CALLDATASIZE",
    "callvalue": ".CALLVALUE",
    "eq": ".EQ",
    "gt": ".GT",
    "iszero": ".ISZERO",
    "keccak256": ".KECCAK256",
    "lt": ".LT",
    "mload": ".MLOAD",
    "mstore": ".MSTORE",
    "mstore8": ".MSTORE8",
    "mul": ".MUL",
    "or": ".OR",
    "return": ".RETURN",
    "revert": ".REVERT",
    "shl": ".SHL",
    "shr": ".SHR",
    "slt": ".SLT",
    "sub": ".SUB",
}


def emit_lit(val_str: str) -> str:
    n = int(val_str, 0)
    assert 0 <= n < (1 << 256)
    if n < 10000:
        return f"(.ofNat {n})"
    return f"(.ofNat 0x{n:x})"


def emit_expr(node: dict, fn_names: set[str]) -> str:
    nt = node["nodeType"]
    if nt == "YulLiteral":
        assert node["kind"] == "number"
        return f".Lit {emit_lit(node['value'])}"
    if nt == "YulIdentifier":
        return f'.Var "{node["name"]}"'
    if nt == "YulFunctionCall":
        fn = node["functionName"]["name"]
        args_str = ", ".join(emit_expr(a, fn_names) for a in node["arguments"])
        if fn in fn_names:
            target = f'.inr "{fn}"'
        else:
            target = f".inl {PRIM_MAP[fn]}"
        return f".Call ({target}) [{args_str}]"
    raise ValueError(f"Unsupported Yul expr nodeType: {nt}")


def emit_stmt(node: dict, fn_names: set[str], indent: int = 2) -> str:
    pad = " " * indent
    nt = node["nodeType"]
    if nt == "YulVariableDeclaration":
        vs = ", ".join(f'"{v["name"]}"' for v in node["variables"])
        val = node.get("value")
        val_s = f"(some ({emit_expr(val, fn_names)}))" if val is not None else "none"
        return f"{pad}.Let [{vs}] {val_s}"
    if nt == "YulAssignment":
        vs = ", ".join(f'"{v["name"]}"' for v in node["variableNames"])
        val_s = emit_expr(node["value"], fn_names)
        return f"{pad}.Let [{vs}] (some ({val_s}))"
    if nt == "YulExpressionStatement":
        return f"{pad}.ExprStmtCall ({emit_expr(node['expression'], fn_names)})"
    if nt == "YulLeave":
        return f"{pad}.Leave"
    if nt == "YulIf":
        cond_s = emit_expr(node["condition"], fn_names)
        body_items = [emit_stmt(s, fn_names, indent + 2) for s in node["body"]["statements"]]
        body_s = ",\n".join(body_items)
        return f"{pad}.If ({cond_s}) [\n{body_s}\n{pad}]"
    if nt == "YulBlock":
        body_items = [emit_stmt(s, fn_names, indent + 2) for s in node["statements"]]
        body_s = ",\n".join(body_items)
        return f"{pad}.Block [\n{body_s}\n{pad}]"
    raise ValueError(f"Unsupported Yul stmt nodeType: {nt}")


def lean_ident_for_fn(name: str) -> str:
    clean = name.replace("$", "_")
    return f"yulFn_{clean}"


def main(output: Path = ROOT) -> None:
    ast_path = output / "artifacts" / "LeanSphincs.irOptimizedAst.json"
    ast = json.loads(ast_path.read_text())
    dep = [s for s in ast["subObjects"] if s["name"] == "LeanSphincs_20_deployed"][0]
    stmts = dep["code"]["block"]["statements"]
    disp_node = stmts[0]
    assert disp_node["nodeType"] == "YulBlock"
    fn_nodes = stmts[1:]
    for f in fn_nodes:
        assert f["nodeType"] == "YulFunctionDefinition"

    fn_names = {f["name"] for f in fn_nodes}

    out: list[str] = []
    out.append("/-")
    out.append("  Auto-generated from `artifacts/LeanSphincs.irOptimizedAst.json` (`solc 0.8.33+commit.64118f21`).")
    out.append("  Includes pure Lean Yul pretty-printer (`printYulDeployedObject`) for normalized round-trip")
    out.append("  verification against `artifacts/LeanSphincs.irOptimized.yul` in `scripts/check_pins.py`.")
    out.append("-/")
    out.append("import Mathlib.Data.Finmap")
    out.append("import EvmYul.Yul.Ast")
    out.append("")
    out.append("namespace Bridge.Artifact")
    out.append("")
    out.append("open EvmYul EvmYul.Yul EvmYul.Yul.Ast")
    out.append("")
    out.append("/-- Render a Yul `PrimOp` as its canonical Yul builtin identifier. -/")
    out.append("def primOpYulName : PrimOp → String")
    for yul_name, ctor in sorted(PRIM_MAP.items()):
        out.append(f'  | {ctor} => "{yul_name}"')
    out.append('  | op => toString op')
    out.append("")
    out.append("/-- Render a `UInt256` literal in decimal (canonical normalized form). -/")
    out.append("def litToDecString (v : UInt256) : String := toString v.toNat")
    out.append("")
    out.append("/-- Pure Lean Yul expression pretty-printer. -/")
    out.append("partial def printYulExpr : Expr → String")
    out.append("  | .Lit v => litToDecString v")
    out.append("  | .Var x => x")
    out.append("  | .Call (.inl op) args =>")
    out.append('      let as := ", ".intercalate (args.map printYulExpr)')
    out.append('      s!"{primOpYulName op}({as})"')
    out.append("  | .Call (.inr fn) args =>")
    out.append('      let as := ", ".intercalate (args.map printYulExpr)')
    out.append('      s!"{fn}({as})"')
    out.append("")
    out.append("mutual")
    out.append("  /-- Pure Lean Yul statement pretty-printer tracking declared identifiers to distinguish `let x := e` from `x := e`. -/")
    out.append("  partial def printYulStmt (declared : List Identifier) (indent : Nat) : Stmt → String × List Identifier")
    out.append("    | .Block stmts =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append("        let (bodyStr, _) := printYulStmtList declared (indent + 4) stmts")
    out.append('        (s!"{pad}\\{\\n{bodyStr}{pad}}\\n", declared)')
    out.append("    | .Let vars none =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append('        let vs := ", ".intercalate vars')
    out.append('        (s!"{pad}let {vs}\\n", declared ++ vars)')
    out.append("    | .Let vars (some e) =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append('        let vs := ", ".intercalate vars')
    out.append("        let es := printYulExpr e")
    out.append("        if vars.all (fun v => declared.contains v) then")
    out.append('          (s!"{pad}{vs} := {es}\\n", declared)')
    out.append("        else")
    out.append('          (s!"{pad}let {vs} := {es}\\n", declared ++ vars)')
    out.append("    | .ExprStmtCall e =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append('        (s!"{pad}{printYulExpr e}\\n", declared)')
    out.append("    | .If cond body =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append("        let (bodyStr, _) := printYulStmtList declared (indent + 4) body")
    out.append('        (s!"{pad}if {printYulExpr cond}\\n{pad}\\{\\n{bodyStr}{pad}}\\n", declared)')
    out.append("    | .Leave =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append('        (s!"{pad}leave\\n", declared)')
    out.append("    | .Break =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append('        (s!"{pad}break\\n", declared)')
    out.append("    | .Continue =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append('        (s!"{pad}continue\\n", declared)')
    out.append("    | .For cond post body =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append("        let (postStr, _) := printYulStmtList declared (indent + 4) post")
    out.append("        let (bodyStr, _) := printYulStmtList declared (indent + 4) body")
    out.append('        (s!"{pad}for \\{ } {printYulExpr cond} \\{\\n{postStr}{pad}} \\{\\n{bodyStr}{pad}}\\n", declared)')
    out.append("    | .Switch cond _ defaultBody =>")
    out.append('        let pad := String.ofList (List.replicate indent \' \')')
    out.append("        let (defStr, _) := printYulStmtList declared (indent + 4) defaultBody")
    out.append('        (s!"{pad}switch {printYulExpr cond} default \\{\\n{defStr}{pad}}\\n", declared)')
    out.append("")
    out.append("  partial def printYulStmtList (declared : List Identifier) (indent : Nat) : List Stmt → String × List Identifier")
    out.append('    | [] => ("", declared)')
    out.append("    | s :: ss =>")
    out.append("        let (s1, decl1) := printYulStmt declared indent s")
    out.append("        let (s2, decl2) := printYulStmtList decl1 indent ss")
    out.append("        (s1 ++ s2, decl2)")
    out.append("end")
    out.append("")
    out.append("/-- Pretty-print a Yul `FunctionDefinition` under `name`. -/")
    out.append("def printYulFunctionDef (name : YulFunctionName) (fn : FunctionDefinition) : String :=")
    out.append("  let ps := \", \".intercalate fn.params")
    out.append("  let retClause := if fn.rets.isEmpty then \"\" else \" -> \" ++ \", \".intercalate fn.rets")
    out.append("  let (bodyStr, _) := printYulStmtList (fn.params ++ fn.rets) 16 fn.body")
    out.append('  s!"            function {name}({ps}){retClause}\\n            \\{\\n{bodyStr}            }\\n"')
    out.append("")

    # Emit dispatcher
    out.append("/-- Runtime dispatcher `Stmt` of `LeanSphincs_20_deployed`. -/")
    out.append("def leanSphincsDispatcher : Stmt :=")
    out.append(emit_stmt(disp_node, fn_names, indent=2))
    out.append("")

    fn_ident_pairs: list[tuple[str, str]] = []
    for f in fn_nodes:
        fname = f["name"]
        lident = lean_ident_for_fn(fname)
        fn_ident_pairs.append((fname, lident))
        params_s = ", ".join(f'"{p["name"]}"' for p in f.get("parameters", []))
        rets_s = ", ".join(f'"{r["name"]}"' for r in f.get("returnVariables", []))
        body_items = [emit_stmt(s, fn_names, indent=4) for s in f["body"]["statements"]]
        body_s = ",\n".join(body_items)
        out.append(f"/-- Outlined Yul helper `{fname}` in `LeanSphincs_20_deployed`. -/")
        out.append(f"def {lident} : FunctionDefinition :=")
        out.append(f"  .Def [{params_s}] [{rets_s}] [")
        out.append(body_s)
        out.append("  ]")
        out.append("")

    out.append("/-- Canonical ordered function table of `LeanSphincs_20_deployed`. -/")
    out.append("def leanSphincsFunctionList : List (YulFunctionName × FunctionDefinition) := [")
    for idx, (fname, lident) in enumerate(fn_ident_pairs):
        comma = "," if idx + 1 < len(fn_ident_pairs) else ""
        out.append(f'  ("{fname}", {lident}){comma}')
    out.append("]")
    out.append("")
    out.append("/-- `Finmap` function table for `EvmYul.Yul.Ast.YulContract`. -/")
    out.append("def leanSphincsFunctions : Finmap (fun (_ : YulFunctionName) ↦ FunctionDefinition) :=")
    out.append("  leanSphincsFunctionList.foldl (fun acc (k, v) => acc.insert k v) ∅")
    out.append("")
    out.append("/-- Complete `EvmYul.Yul.Ast.YulContract` for unmodified `LeanSphincs_20_deployed`. -/")
    out.append("def leanSphincsYulContract : YulContract where")
    out.append("  dispatcher := leanSphincsDispatcher")
    out.append("  functions := leanSphincsFunctions")
    out.append("")
    out.append("/-- Pretty-print the deployed Yul `object \"LeanSphincs_20_deployed\"` from the Lean AST. -/")
    out.append("def printLeanSphincsDeployedYul (cborHex : String) : String :=")
    out.append("  let (dispStr, _) := printYulStmt [] 12 leanSphincsDispatcher")
    out.append('  let fnsStr := "".intercalate (leanSphincsFunctionList.map (fun (k, v) => printYulFunctionDef k v))')
    out.append('  s!"object \\"LeanSphincs_20_deployed\\" \\{\\n    code \\{\\n{dispStr}{fnsStr}    }\\n    data \\".metadata\\" hex\\"{cborHex}\\"\\n}\\n"')
    out.append("")
    out.append("end Bridge.Artifact")
    out.append("")

    target_path = output / "Bridge" / "Artifact" / "YulAst.lean"
    target_path.write_text("\n".join(out))
    print(f"Wrote {target_path} ({len(out)} lines)")


if __name__ == "__main__":
    main()
