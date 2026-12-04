---
name: holes-board
description: >-
  Refresh and validate the GoubaultLarrecq21 Lean holes board (HOLES.md,
  holes-graph.json, holes.html, axioms). Use when updating the board, marking
  modules verified, running axioms_check/build_holes, serving holes.html, or
  after closing a sorry/tip.
---

# Holes board (GoubaultLarrecq21)

## Refresh (after `lake build` is green)

```bash
python3 scripts/axioms_check.py   # #print axioms → holes-axioms.json
python3 scripts/build_holes.py    # HOLES.md, holes-graph.json, holes-edges.txt, holes.html, DIFFICULTY.md
python3 scripts/check_board.py    # consistency (optional; prefer after status edits)
python3 scripts/check_board_view.py
```

Serve: `scripts/serve_holes.sh` → http://127.0.0.1:8772/holes.html

## Marking done

- A **module** is done only when its id is in `VERIFIED` in `scripts/build_holes.py`, all hard import-deps are done, and the file has no `sorry`.
- A **subgoal** is done iff `sorryAx` is absent from `#print axioms` (via `axioms_check.py`). Do not mark done with remaining `sorry` in the body.
- After a successful module build: shake unused opens/imports, add the short id to `VERIFIED`, then run axioms_check + build_holes in the same turn.

## Board sources

- Goals = files under `GoubaultLarrecq21/`; edges = direct `import GoubaultLarrecq21.…` (root barrel excluded).
- Subgoals = helper `theorem`/`lemma` (and `**Subgoal**`-tagged defs); docstring should open with `**Subgoal** (…)` or a bold paper label.
- Optional legacy: `scripts/board_cascade.py` (one-hop CASCADE-BLOCKED); prefer `build_holes.py`.

## Extra hygiene (from ananova)

```bash
python3 scripts/binder_audit.py          # binder precedence smells in GoubaultLarrecq21/
python3 scripts/check-lean-sources.py    # module header + 10k-line cap (exits 1 on fail)
```
