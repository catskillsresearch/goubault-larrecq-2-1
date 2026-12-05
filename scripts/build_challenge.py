#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build Mathlib-only Challenge.lean from core definition modules + Main statements.

Keeps class/structure/def/abbrev/inductive/instance; drops theorem/lemma.
Appends the four compared Main theorems with `sorry` proofs.
"""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "GoubaultLarrecq21"
OUT = ROOT / "Challenge.lean"

CORE = [
    "Dcpo",
    "ScottContinuous",
    "WayBelow",
    "ContinuousDcpo",
    "DirectedHelpers",
    "IsFinitelySeparated",
    "ScottOpen",
    "ContValuation",
    "IsFSDomain",
    "SubprobSet",
    "SubprobValuation",
    "ProbValuation",
]

DECL = re.compile(
    r"^(?P<indent>)(?P<head>(?:(?:public|private|protected|noncomputable|scoped|local)\s+)*)"
    r"(?P<kind>theorem|lemma|def|structure|class|abbrev|inductive|instance)\s+",
)

DROP_KINDS = {"theorem", "lemma"}


def strip_theorems(text: str) -> str:
    lines = text.splitlines(True)
    out: list[str] = []
    i = 0
    while i < len(lines):
        m = DECL.match(lines[i])
        if m and m.group("kind") in DROP_KINDS and not lines[i].startswith(" "):
            i += 1
            while i < len(lines):
                if DECL.match(lines[i]) and not lines[i].startswith(" "):
                    break
                if lines[i].startswith(
                    ("namespace ", "end ", "section", "open ", "variable ", "noncomputable section")
                ):
                    break
                if lines[i].startswith("/--") or lines[i].startswith("/-!"):
                    # possible doc of next decl — leave for next iteration
                    break
                i += 1
            continue
        out.append(lines[i])
        i += 1
    return "".join(out)


def clean_module(text: str) -> str:
    text = re.sub(r"(?m)^module\n", "", text)
    text = re.sub(r"(?m)^public import .*\n", "", text)
    text = re.sub(r"(?m)^@\[expose\] public section\n", "", text)
    text = re.sub(
        r"/\-\nCopyright.*?\-/\n+",
        "",
        text,
        count=1,
        flags=re.S,
    )
    return strip_theorems(text)


def discrete_bool_block() -> str:
    """Inductive + order/Dcpo instances needed for V_one_twoPoint_not_FS's type."""
    main = (LIB / "Main.lean").read_text(encoding="utf-8")
    # Extract from inductive DiscreteBool through end of namespace DiscreteBool's instances
    # before bernoulli / scott helpers that need more defs — actually Dcpo instance is enough
    # for ProbValuation DiscreteBool.
    m = re.search(
        r"(inductive DiscreteBool\n.*?noncomputable instance : Dcpo DiscreteBool where\n.*?"
        r"simpa \[hle\.symm\] using Classical\.choose_spec hne\n)",
        main,
        re.S,
    )
    if not m:
        raise SystemExit("could not extract DiscreteBool Dcpo instance from Main.lean")
    return m.group(1) + "\n"


HEADER = '''/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson.
-/
import Mathlib

/-!
# Goubault-Larrecq Problem 2.1 (Palomar statement of record)

Compared theorems (see `comparator.json`):

* `V_isFS` — $\\mathbf{V}(D)$ is an FS-domain for every FS-domain $D$
* `V_le_one_isFS` — $\\mathbf{V}_{\\le 1}(D)$ is an FS-domain
* `V_one_isFS_of_pointed` — pointed $\\mathbf{V}_1(D)$ is an FS-domain
  (informal prior: Xi–Shen–Zhao, arXiv:2610.25051, Theorem 1.1)
* `V_one_twoPoint_not_FS` — unpointed obstruction on the two-point antichain

This file imports Mathlib only. Definitions needed for the theorem *types* are
inlined below (theorems/lemmas of the library are omitted). Proofs live in
`GoubaultLarrecq21/` and are compared via `Solution.lean`.
-/

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

'''

FOOTER = '''
/-- Continuous valuations on an FS-domain form an FS-domain. -/
theorem V_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (ContValuation D) := by
  sorry

/-- Subprobability valuations on an FS-domain form an FS-domain. -/
theorem V_le_one_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (SubprobValuation D) := by
  sorry

/-- Probability valuations on a pointed FS-domain form an FS-domain. -/
theorem V_one_isFS_of_pointed {D : Type*} [Dcpo D] [OrderBot D] (hFS : IsFSDomain D) :
    IsFSDomain (ProbValuation D) := by
  sorry

/-- Probability valuations on the discrete two-point antichain are not an FS-domain. -/
theorem V_one_twoPoint_not_FS : ¬ IsFSDomain (ProbValuation DiscreteBool) := by
  sorry

end GoubaultLarrecq21
'''


def main() -> int:
    parts = [HEADER]
    for mod in CORE:
        body = clean_module((LIB / f"{mod}.lean").read_text(encoding="utf-8"))
        # Drop nested `namespace GoubaultLarrecq21` / matching end to avoid double wrap
        body = re.sub(r"(?m)^namespace GoubaultLarrecq21\n", "", body)
        # Only strip a final end GoubaultLarrecq21 if present
        body = re.sub(r"(?m)^end GoubaultLarrecq21\n?\Z", "", body)
        parts.append(f"\n/-! ### from {mod}.lean -/\n")
        parts.append(body)
        if not body.endswith("\n"):
            parts.append("\n")
    parts.append("\n/-! ### DiscreteBool (from Main.lean) -/\n")
    parts.append(discrete_bool_block())
    parts.append(FOOTER)
    text = "".join(parts)
    # Collapse excessive blank lines
    text = re.sub(r"\n{3,}", "\n\n", text)
    OUT.write_text(text, encoding="utf-8")
    lines = text.count("\n") + 1
    bytes_ = OUT.stat().st_size
    print(f"wrote {OUT.relative_to(ROOT)} ({lines} lines, {bytes_} bytes)")
    if lines > 1000:
        print("WARNING: exceeds Palomar 1000-line Challenge soft/hard audit limit")
    if bytes_ > 100 * 1024:
        print("WARNING: exceeds Palomar 100 KiB Challenge limit")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
