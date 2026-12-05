# Provenance

## Compared claims

Palomar Comparator targets (`comparator.json`):

| Declaration | Informal prior / relationship |
|---|---|
| `V_isFS` | Goubault-Larrecq Problem 2.1 (extended $\mathbf{V}$). **Adapts** Xi–Shen–Zhao Lemma 2.3 (finite-batch square saturation) inside the extended-$Q$ architecture; two-sided tent and $\psi$ are absent from that preprint (comparison only—not an absolute novelty claim). |
| `V_le_one_isFS` | **Adapts** / recovers the pointed case of Xi–Shen–Zhao Theorem 1.1 for $\mathbf{V}_{\le 1}$ (as the $K_0=1$ / lower-set specialization of `V_isFS`); unpointed case also treated. |
| `V_one_isFS_of_pointed` | **Adapts** / recovers Xi–Shen–Zhao Theorem 1.1 for pointed $\mathbf{V}_1$, via their Scott retraction $N$ from $\mathbf{V}_{\le 1}$. |
| `V_one_twoPoint_not_FS` | Unpointed obstruction (this development / `passs1.md`); not claimed in Xi–Shen–Zhao. |

Chen–Kou–Lyu, arXiv:2608.03073 ($\omega\mathbf{FVA}$), is related Jung–Tix **background** and is **not** a compared claim.

Whether Xi–Shen–Zhao were first to prove the pointed theorems informally, or whether a prior formalization of this combined material exists, is **unknown**. Structured record: `formalization.yaml` (`relationship: adapts` for Xi–Shen–Zhao; result-level `literature_dependencies`).

## Dependencies

- Lean / Mathlib only (`lake-manifest.json`). **No `vendor/` tree.**
- Challenge packaging follows the Mathlib-only Palomar template of `archive/scott1982`.

## Palomar registration

- ID: `PALOMAR-2026-12-05-000089`
- Version: `1`
- Entry: <https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000089&version=1>

## Endorsement

Jean Goubault-Larrecq, Xi–Shen–Zhao, and Chen–Kou–Lyu did not participate in, review, or endorse this formalization.
