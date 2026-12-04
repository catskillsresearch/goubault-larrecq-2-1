/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo

@[expose] public section

namespace GoubaultLarrecq21

/-- **Subgoal** (directed helpers): finite subsets of a nonempty directed set have an upper
bound in it. -/
theorem directedOn_finset_ub {X : Type*} [Preorder X] {s : Set X}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (A : Finset X) (hA : ∀ a ∈ A, a ∈ s) :
    ∃ d ∈ s, ∀ a ∈ A, a ≤ d := by
  classical
  induction A using Finset.induction with
  | empty =>
    obtain ⟨d, hd⟩ := hne
    exact ⟨d, hd, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a A ha ih =>
    have ha_s : a ∈ s := hA a (Finset.mem_insert_self a A)
    have hA' : ∀ x ∈ A, x ∈ s := fun x hx => hA x (Finset.mem_insert_of_mem hx)
    obtain ⟨d, hd, hdA⟩ := ih hA'
    obtain ⟨e, he, hae, hde⟩ := hdir a ha_s d hd
    refine ⟨e, he, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact hae
    · exact (hdA x hxA).trans hde

/-- Finite-cover cofinality on a directed set (pigeonhole). -/
theorem directed_finset_cover_cofinal {X Y : Type*} [Preorder X]
    {s : Set X} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (M : Finset Y) (P : X → Y → Prop)
    (hcover : ∀ d ∈ s, ∃ m ∈ M, P d m) :
    ∃ m ∈ M, ∀ d ∈ s, ∃ d' ∈ s, d ≤ d' ∧ P d' m := sorry

end GoubaultLarrecq21
