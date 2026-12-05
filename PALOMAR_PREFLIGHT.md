# Palomar preflight

Mathlib-only Challenge/Solution packaging (no `vendor/`), modeled on
`archive/scott1982`.

```bash
bash scripts/palomar_preflight.sh
```

Mechanical checks:

1. `Challenge.lean` imports no `GoubaultLarrecq21` module.
2. `comparator.json` keys and unique names.
3. `lake build`.
4. Challenge vs Solution type comparison (`scripts/compare_challenge_solution_types.sh`).
5. No `sorry` in `GoubaultLarrecq21/` or `Solution.lean`.
6. Compared theorems use only `permitted_axioms`.
7. `git diff --check`.

`Challenge.lean` is the hand-maintained Mathlib-only statement surface
(modeled on `archive/scott1982`). After changing compared types, re-run
`scripts/compare_challenge_solution_types.sh` (also part of preflight).

Palomar registration ID/version: **TBD**.
