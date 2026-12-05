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
4. Challenge vs Solution type comparison and strict closure fingerprint
   (`scripts/compare_challenge_solution_types.sh`, including
   `compare_challenge_solution_strict.sh` — Palomar compares supporting
   constant *values*, not only types; see PalomarPolicy `CONTRIBUTING.md`
   §2.2–2.3).
5. No `sorry` in `GoubaultLarrecq21/` or `Solution.lean`.
6. Compared theorems use only `permitted_axioms`.
7. `git diff --check`.

`Challenge.lean` is the hand-maintained Mathlib-only statement surface
(modeled on `archive/scott1982` / ananova). After changing compared types or
supporting instances, re-run the compare scripts (also part of preflight).
Do not leave `sorry` in non-hole supporting defs reachable from theorem types.

Palomar registration: [`PALOMAR-2026-12-05-000089`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000089&version=1) (version 1).
