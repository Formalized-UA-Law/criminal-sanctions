#!/usr/bin/env python3
"""Check the sanction slice against the pinned corpus and skeleton.

Re-parses ``text.md``, compares the result with ``data/sanctions.json`` and
``CriminalSanctions/Generated.lean``, and checks the SHA-256 of ``source.htm``.
The numeric proofs are ``lake build``.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import build_sanctions as sanctions


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else sanctions.DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else sanctions.DEFAULT_SKELETON
    fresh = sanctions.build(corpus, skeleton)
    saved_path = sanctions.ROOT / "data" / "sanctions.json"
    saved = sanctions.json.loads(saved_path.read_text(encoding="utf-8"))
    if fresh != saved:
        raise SystemExit("data/sanctions.json does not match a fresh parse")
    generated_path = sanctions.ROOT / "CriminalSanctions" / "Generated.lean"
    if sanctions.emit_lean(fresh) != generated_path.read_text(encoding="utf-8"):
        raise SystemExit("CriminalSanctions/Generated.lean does not match a fresh parse")
    paths = list((sanctions.ROOT / "CriminalSanctions").rglob("*.lean"))
    paths.append(sanctions.ROOT / "CriminalSanctions.lean")
    for path in paths:
        text = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|native_decide)\b", text):
            raise SystemExit(f"sorry, admit, or native_decide in {path}")
    print("verify ok")
    print(fresh["corpusCommit"])
    print(fresh["counts"])


if __name__ == "__main__":
    main()
