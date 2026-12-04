# Agent notes (GoubaultLarrecq21)

Proof-board conventions adapted from the aec / ananova holes workflow.

## Conventions (binding)

* Every paper definition is a Lean `def` or `structure` (never `axiom`, `opaque` or
  notation only), each in its **own** `.lean` file named after it under `GoubaultLarrecq21/`.
* Related items `XXX_YYY` of a definition `XXX` go in `XXX`'s file as `YYY` inside
  `namespace XXX` (referenced as `XXX.YYY`).
* Paper theorems / propositions / lemmas / corollaries are `theorem` or `lemma`
  with proofs (`sorry` while open), never `axiom`.
* Reuse: unmodified borrowed code stays in `vendor/`; modified code moves into the
  main body with origin recorded if/when `PROVENANCE.md` is added.
* No paper-specific content from other formalizations (statements, prose, board data).

## After a successful `lake build` of a module

In the **same turn**:

1. **Shake** the file: drop unused `open` / `open scoped` / redundant imports; keep the
   minimal preamble that still builds cleanly.
2. Re-run `lake build` on that module if the shake changed anything.
3. Add its short id to `VERIFIED` in `scripts/build_holes.py` when the file is sorry-free.
4. Run `python3 scripts/axioms_check.py`, then `python3 scripts/build_holes.py`.

Do not mark verified on a failed or incomplete build.

## Subgoals (binding)

Any helper a goal depends on must be labelled and on the board:

* docstring opening with `**Subgoal** (<paper item>)`, e.g.
  `/-- **Subgoal** (Component 2 anchor): ... -/`;
* `scripts/build_holes.py` turns helper `theorem`/`lemma` (and `**Subgoal**`-tagged
  `def`s) into nodes `Module::Name`; untagged helpers still appear and are warned —
  fix those before committing.

## Holes board vs imports

One node per file under `GoubaultLarrecq21/`, edges from direct
`import GoubaultLarrecq21…` only (root barrel `GoubaultLarrecq21.lean` excluded).
Keep a direct `import` for any dependency you want shown as a hard edge.

Subgoal status comes from the **axiom check**: after `lake build`, run
`python3 scripts/axioms_check.py`. A subgoal is **done** when `sorryAx` is not among
its axioms; **open** when its body has `sorry`; **blocked** when it uses `sorry` only
through lemmas it cites.

Live board: `scripts/serve_holes.sh` → http://127.0.0.1:8772/holes.html

Cursor skills: `.cursor/skills/holes-board`, `.cursor/skills/prove-hole`.
