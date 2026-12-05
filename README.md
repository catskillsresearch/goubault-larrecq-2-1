[![Lean 4](https://img.shields.io/github/actions/workflow/status/catskillsresearch/goubault-larrecq-2-1/build.yml?label=Lean%204)](https://github.com/catskillsresearch/goubault-larrecq-2-1/actions/workflows/build.yml)
[![Palomar](https://img.shields.io/badge/Palomar-2026--12--05--000089-0f766e.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000089&version=1)

# GoubaultLarrecq21

Lean 4 / Mathlib formalization of answers to Jean Goubault-Larrecq's
[Problem 2.1](sources/goubault-larrecq_2.1.md): whether the continuous-valuation
functors $\mathbf{V}$, $\mathbf{V}_{\le 1}$ and $\mathbf{V}_1$ preserve FS-domains.

Xi–Shen–Zhao ([arXiv:2610.25051](https://arxiv.org/abs/2610.25051), Theorem 1.1)
prove the pointed cases of $\mathbf{V}_{\le 1}$ and $\mathbf{V}_1$ informally;
whether theirs is the first informal proof is unknown. This development **adapts**
their finite-batch square-saturation argument and recovers those pointed cases as
the $K_0=1$ / Scott-retraction specializations of a single approximating operator
$Q$ on $\mathbf{V}(D)$. Relative to that preprint (not a priority or uniqueness
claim), the Lean account also treats extended valuations and unpointed FS-domains;
whether a prior formalization of this combined material exists is unknown.
Chen–Kou–Lyu ([arXiv:2608.03073](https://arxiv.org/abs/2608.03073),
$\omega\mathbf{FVA}$) are cited as related Jung–Tix background, not as the compared
Main theorems.

Mathlib is the only Lake dependency. **No `vendor/` tree.** Palomar packaging
follows the Mathlib-only template of `archive/scott1982`.

**Palomar registry:**
[`PALOMAR-2026-12-05-000089`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000089&version=1)
(version 1).

## Files (Palomar)

| File | Role |
|---|---|
| `GoubaultLarrecq21.md` / `Writeup/` | Formalization narrative (five-act blueprint) |
| `GoubaultLarrecq21/` | Sorry-free Lean library |
| `Challenge.lean` | Palomar statement of record (Mathlib only; deliberate `sorry`s) |
| `Solution.lean` | Imports `GoubaultLarrecq21.Main` proofs |
| `comparator.json` | Comparator targets |
| `formalization.yaml` | Palomar / formalization.yaml v0.4 metadata |
| `PROVENANCE.md` | Compared claims and endorsement note |
| `PALOMAR_PREFLIGHT.md` | How to run mechanical checks |
| `GoubaultLarrecq21.pdf` | Built writeup PDF |

## Build

```bash
lake build
bash scripts/palomar_preflight.sh   # Challenge/Solution + comparator checks
bash scripts/build_pdf.sh           # → GoubaultLarrecq21.pdf
```

## Compared theorems

- `V_isFS` — $\mathbf{V}(D)$ is FS
- `V_le_one_isFS` — $\mathbf{V}_{\le 1}(D)$ is FS
- `V_one_isFS_of_pointed` — pointed $\mathbf{V}_1(D)$ is FS
- `V_one_twoPoint_not_FS` — unpointed two-point obstruction for $\mathbf{V}_1$

Jean Goubault-Larrecq, Xi–Shen–Zhao and Chen–Kou–Lyu did not participate in or
endorse this formalization.
