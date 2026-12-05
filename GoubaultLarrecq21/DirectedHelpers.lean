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

/-- **Subgoal** (directed helpers): finite-cover cofinality on a directed set (pigeonhole).
If every `d ∈ s` satisfies `P d m` for some `m ∈ M`, then some `m ∈ M` works cofinally in `s`. -/
theorem directed_finset_cover_cofinal {X Y : Type*} [Preorder X]
    {s : Set X} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (M : Finset Y) (P : X → Y → Prop)
    (hcover : ∀ d ∈ s, ∃ m ∈ M, P d m) :
    ∃ m ∈ M, ∀ d ∈ s, ∃ d' ∈ s, d ≤ d' ∧ P d' m := by
  classical
  by_contra hfail
  push Not at hfail
  -- For each `m ∈ M`, pick a witness `d_m ∈ s` above which `P · m` never holds.
  let D : Finset X :=
    M.attach.image fun m : { x // x ∈ M } => Classical.choose (hfail m.1 m.2)
  have hD_s : ∀ x ∈ D, x ∈ s := by
    intro x hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Classical.choose_spec (hfail m.1 m.2)).1
  obtain ⟨e, he, heub⟩ := directedOn_finset_ub hne hdir D hD_s
  obtain ⟨m, hm, hPm⟩ := hcover e he
  let d_m := Classical.choose (hfail m hm)
  have hd_mem : d_m ∈ D :=
    Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach M ⟨m, hm⟩, rfl⟩
  exact (Classical.choose_spec (hfail m hm)).2 e he (heub d_m hd_mem) hPm

/-- **Subgoal** (directed helpers): `Filter.atTop` on a directed subtype is nontrivial. -/
theorem directed_subtype_atTop_neBot {X : Type*} [PartialOrder X] {s : Set X}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    @Filter.NeBot s Filter.atTop := by
  haveI : Nonempty s := hne.to_subtype
  haveI : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  exact Filter.atTop_neBot

end GoubaultLarrecq21
