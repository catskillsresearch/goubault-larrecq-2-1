---
name: prove-hole
description: >-
  Prove the next open Lean tip on the GoubaultLarrecq21 holes board. Use when
  closing sorries, working an open/blocked tip, demoting a false statement, or
  the user asks to prove holes / advance the board.
---

# Prove a holes-board tip

## Loop

1. Read open tip from `holes-graph.json` / `HOLES.md` / http://127.0.0.1:8772/holes.html (prefer lowest unfinished difficulty among open subgoals when choosing work).
2. Read the Lean statement and any paper note in `passs1.md` / module docstring.
3. Prove honestly, or demote with a recorded reason (counterexample / missing API / false hyp). Prefer fixing the statement over “proving” a false one.
4. `lake build` the touched module (+ importers). Keep the build green before moving on.
5. Sync board: `python3 scripts/axioms_check.py && python3 scripts/build_holes.py` (and add module id to `VERIFIED` when the whole file is sorry-free).
6. Tip the next open frontier along hard edges; continue unless the user asked for a single tip.

## Constraints

- Lean toolchain in `lean-toolchain`; do not bump casually.
- No `axiom` for paper results — use `theorem`/`lemma` with `sorry` while open.
- Helpers a goal needs must be named subgoals on the board (`**Subgoal** (…)` docstring).
- Do not revive retired demotions without a corrected hyp and a green proof.
- Audit sorry deps: edit `#findsorry` targets in `scripts/find_sorry_deps.lean`, then `lake env lean scripts/find_sorry_deps.lean`.

## Conventions

See `AGENTS.md` (file-per-def, `XXX.YYY` in `namespace XXX`, shake + board refresh after green builds).
