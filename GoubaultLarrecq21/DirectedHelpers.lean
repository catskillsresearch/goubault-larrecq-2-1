/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Finite subsets of a nonempty directed set have an upper bound in it. -/
theorem directedOn_finset_ub {X : Type*} [Preorder X] {s : Set X}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (A : Finset X) (hA : ∀ a ∈ A, a ∈ s) :
    ∃ d ∈ s, ∀ a ∈ A, a ≤ d := sorry

/-- Finite-cover cofinality on a directed set (pigeonhole). -/
theorem directed_finset_cover_cofinal {X Y : Type*} [Preorder X]
    {s : Set X} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (M : Finset Y) (P : X → Y → Prop)
    (hcover : ∀ d ∈ s, ∃ m ∈ M, P d m) :
    ∃ m ∈ M, ∀ d ∈ s, ∃ d' ∈ s, d ≤ d' ∧ P d' m := sorry

end GoubaultLarrecq21
