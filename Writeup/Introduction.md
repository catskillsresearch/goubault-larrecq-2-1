# Introduction

@import "GoubaultLarrecq21.svg" {code_block=false, caption="Chapter dependencies from the Lean import graph: arrows point from a prerequisite chapter to the chapter that uses it; edges implied by longer paths are omitted. Reverse imports are omitted here so the diagram follows narrative order; they appear in the per-chapter module graphs."}

This note is a Lean 4 [@lean4; @gh-lean4] / Mathlib [@mathlib2020; @gh-mathlib4]
formalization of answers to Goubault-Larrecq's Problem 2.1 [@GoubaultLarrecqProblems].

## Problem statement

Following Goubault-Larrecq [@GoubaultLarrecqProblems], let
$\overline{\mathbb{R}}_+ = \mathbb{R}_+ \cup \{\infty\}$ with $\infty$ largest. A
*continuous valuation* on a topological space $X$ is a map
$\nu : \mathcal{O}X \to \overline{\mathbb{R}}_+$ that is *strict*
($\nu(\emptyset)=0$), *Scott-continuous* (monotonic, and
$\nu\bigl(\bigcup_i U_i\bigr)=\sup_i\nu(U_i)$ for every directed family of opens),
and *modular*
($\nu(U)+\nu(V)=\nu(U\cup V)+\nu(U\cap V)$).

Write $\mathbf{V}X$ for the dcpo of all continuous valuations on $X$, ordered
pointwise on opens (the stochastic order). Equipping every dcpo with its Scott
topology turns $\mathbf{V}$ into an endofunctor on $\mathbf{Dcpo}$, acting on
morphisms by
$\mathbf{V}f(\nu)(V)=\nu(f^{-1}(V))$. Restricting to valuations of total mass
$1$ or at most $1$ yields the probability and subprobability functors
$\mathbf{V}_1$ and $\mathbf{V}_{\le 1}$.

For higher-order probabilistic semantics one wants a Cartesian-closed full
subcategory of continuous dcpos closed under these functors. Continuous lattices
and bc-domains fail for $\mathbf{V}$; continuous dcpos are not Cartesian-closed.
Two remaining candidates are the categories $\mathbf{FS}$ of FS-domains and
$\mathbf{RB}$ of RB-domains (retracts of bifinite domains).

Jung and Tix [@JungTix1998] posed this as an *open* question in their account of
the “troublesome probabilistic powerdomain”: they did **not** prove that
$\mathbf{V}$, $\mathbf{V}_{\le 1}$ or $\mathbf{V}_1$ preserve FS-domains (nor did
they settle the RB case). Goubault-Larrecq recorded the same open problem as:

> **Problem 2.1.** Does $\mathbf{V}$ define an endofunctor on $\mathbf{FS}$?
> What about $\mathbf{V}_{\le 1}$, $\mathbf{V}_1$?

(The local transcription is `sources/goubault-larrecq_2.1.md`.) Partial English
answers came later (see the next subsection). For the compared Main theorems, this
Lean development treats both the pointed and unpointed readings of $\mathbf{FS}$,
with extended valuations $\mathbf{V}$ alongside $\mathbf{V}_{\le 1}$ and
$\mathbf{V}_1$ (see `formalization.yaml` / `comparator.json`).

## Prior English proofs and what is new

**Chen–Kou–Lyu** [@ChenKouLyuFVA] (arXiv:2608.03073) introduce the Cartesian-closed
class $\omega\mathbf{FVA}$ of finite-valuation approximable domains and prove it is
closed under $\mathbf{V}_{\le 1}$ and $\mathbf{V}_1$. That answers a *category-existence*
form of the Jung–Tix problem. It is **not** the same theorem as “for every pointed
FS-domain $D$, $\mathbf{V}_{\le 1}(D)$ is FS.”

**Xi–Shen–Zhao** [@XiShenZhao2026] (arXiv:2610.25051, October 2026) prove that for every
*pointed* FS-domain $D$, both $\mathbf{V}_{\le 1}(D)$ and $\mathbf{V}_1(D)$ are FS-domains
(Theorem 1.1). That is the direct informal prior for those two functors on pointed FS.
Their square-saturation lemma (Lemma 2.3) is related to Chen–Kou–Lyu's square-refinement
argument [@ChenKouLyuFVA, Lemma 4.4].

**This development** formalizes pointed $\mathbf{V}_{\le 1}$ / $\mathbf{V}_1$ as the
$K_0=1$ / Scott-retraction specializations of a *single* extended approximating operator
$Q$ on $\mathbf{V}(D)$ (values in $[0,\infty]$), adapting Xi–Shen–Zhao's square-saturation
argument in the extended-$\mathbf{V}$ architecture. Relative to that preprint (not a
priority or uniqueness claim), the Lean account also treats:

* extended $\mathbf{V}$ (two-sided logarithmic tent and self-taper buffer $\psi$);
* unpointed FS-domains ($\mathbf{V}$ and $\mathbf{V}_{\le 1}$ still FS; $\mathbf{V}_1$ fails
  on the discrete two-point antichain);
* a sorry-free Lean 4 proof of the compared Main theorems.

Where a claim already has an English proof in a cited source, we cite that proof as prior
and still describe our Lean route when it differs. Whether Xi–Shen–Zhao were first to prove
the pointed theorems informally, or whether a prior formalization of this combined material
exists, is unknown to us. Chen–Kou–Lyu's $\omega\mathbf{FVA}$ result is cited as related
Jung–Tix work, not as our Main theorem.

## Five-act blueprint

One machine, three specializations: build $Q$ on $\mathbf{V}(D)$, then read off the
functors.

1. **FS closing lemma** — finite-batch square saturation (Act 1).
2. **Geometry of a separator** — profiles, anchors, cell valuations (Act 2).
3. **Weights** — two-sided tent and buffers; $K_0=1$ recovers Xi–Shen–Zhao (Act 3).
4. **The operator $Q$** — capacity, finite separation, transport, Scott continuity (Act 4).
5. **Reaching and readout** — batch reaching; $\mathbf{V}$ / $\mathbf{V}_{\le 1}$ /
   pointed $\mathbf{V}_1$ / unpointed obstruction (Act 5).

Preliminaries (dcpos, valuations, Jones's simple basis) support Acts 1–2; they are not a
sixth act.

## How to read this note

Each act opens with a module-dependency SVG for that chapter, then one subsection per
Lean file. The mathematical-English accounts of Lean definitions, theorem statements,
and proofs in those subsections are AI-generated from the Lean source (and its
docstrings), not from informal English proof writeups; the human author reviews them.
Where a declaration is tied to Goubault-Larrecq's Problem 2.1 statement or to a
reference theorem we formalize, a green box quotes that source **exactly**. Material
absent from a cited preprint is marked comparatively in the English account (not as
an absolute novelty claim). The complete Lean source of each module is reproduced
with a link to GitHub [@gh-goubault-larrecq-2-1]. This development is registered as
Palomar entry [@palomar-goubault-larrecq-2-1]
(`PALOMAR-2026-12-05-000089`, version 1).

The library `GoubaultLarrecq21` is sorry-free and declares no Lean `axiom` beyond Lean's
standard `propext`, `Classical.choice` and `Quot.sound`. Jean Goubault-Larrecq, Xi–Shen–Zhao,
and Chen–Kou–Lyu did not participate in or endorse this formalization.

Lars Warren Ericson directed and reviewed the development and takes responsibility for the
mathematical claims. AI assistance is recorded in `scripts/ai_model_cards.py` and expanded in
the Acknowledgments section of the PDF (COPE guidance [@COPE24]: no AI system is listed as an
author).
