"""Rebuild compiler artifacts in isolation without modifying the checkout."""

from pathlib import Path
from tempfile import TemporaryDirectory

import analyze_bytecode_cfg
import gen_artifacts
import gen_yul_ast


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    with TemporaryDirectory() as temp:
        output = Path(temp)
        gen_artifacts.main(output)
        gen_yul_ast.main(output)
        analyze_bytecode_cfg.main(output)
        for name in (
            "artifacts/LeanSphincs.deployed.hex",
            "artifacts/LeanSphincs.irOptimized.yul",
            "artifacts/LeanSphincs.irOptimizedAst.json",
            "artifacts/LeanSphincs.cfg.json",
            "Bridge/Artifact/Bytecode.lean",
            "Bridge/Artifact/YulAst.lean",
        ):
            if (root / name).read_bytes() != (output / name).read_bytes():
                raise SystemExit(f"Generated output differs: {name}")
    print("[OK] Compiler artifacts, CFG, runtime prefix and Yul AST reproduce exactly.")


if __name__ == "__main__":
    main()
