# Abstract

We formalize, in Lean 4 on Mathlib, answers to Goubault-Larrecq's Problem 2.1 on
whether the continuous-valuation functors $\mathbf{V}$, $\mathbf{V}_{\le 1}$ and
$\mathbf{V}_1$ preserve FS-domains. Xi–Shen–Zhao (arXiv:2610.25051, Theorem 1.1)
prove the pointed cases of $\mathbf{V}_{\le 1}$ and $\mathbf{V}_1$ informally;
whether theirs is the first informal proof is unknown. This development adapts their
finite-batch square-saturation argument and recovers those pointed cases as the
$K_0=1$ / Scott-retraction specializations of a single approximating operator $Q$ on
$\mathbf{V}(D)$. Relative to that preprint (not a priority or uniqueness claim), the
Lean account also treats unbounded valuations and unpointed FS-domains; whether a
prior formalization of this combined material exists is unknown. Chen–Kou–Lyu's
$\omega\mathbf{FVA}$ (arXiv:2608.03073) is cited as related Jung–Tix background, not
as a compared Main theorem. The development is organized as a five-act blueprint:
square saturation; profile–cell geometry; two-sided log tent and buffers; Scott
continuity of $Q$ via elementary transport; batch reaching and readout. The library
is sorry-free. Palomar registry:
[`PALOMAR-2026-12-05-000089`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000089&version=1)
(version 1).
