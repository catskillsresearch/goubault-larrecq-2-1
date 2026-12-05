/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.WayBelow

@[expose] public section

namespace GoubaultLarrecq21

/-- A continuous dcpo (domain). -/
class ContinuousDcpo (α : Type*) extends Dcpo α where
  wayBelow_nonempty : ∀ x : α, {u : α | u ≪ x}.Nonempty
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) {u : α | u ≪ x}
  wayBelow_dSup : ∀ x : α,
    Dcpo.dSup {u : α | u ≪ x} (wayBelow_nonempty x) (wayBelow_directed x) = x

namespace WayBelow

/-- **Subgoal** (continuous dcpo): interpolation — `u ≪ x` implies some `z` with `u ≪ z ≪ x`.
Standard argument: `I = {w | ∃ z, w ≪ z ∧ z ≪ x}` is nonempty, directed, and `dSup I = x`. -/
theorem interpolation {X : Type*} [ContinuousDcpo X] {u x : X} (h : u ≪ x) :
    ∃ z : X, u ≪ z ∧ z ≪ x := by
  let I : Set X := {w | ∃ z, w ≪ z ∧ z ≪ x}
  have hneI : I.Nonempty := by
    obtain ⟨z, hz⟩ := ContinuousDcpo.wayBelow_nonempty x
    obtain ⟨w, hw⟩ := ContinuousDcpo.wayBelow_nonempty z
    exact ⟨w, z, hw, hz⟩
  have hdirI : DirectedOn (· ≤ ·) I := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨z₁, hw₁z₁, hz₁x⟩ := hw₁
    obtain ⟨z₂, hw₂z₂, hz₂x⟩ := hw₂
    obtain ⟨z, hz, hz₁z, hz₂z⟩ := ContinuousDcpo.wayBelow_directed x z₁ hz₁x z₂ hz₂x
    have hw₁z : w₁ ≪ z := WayBelow.trans_le hw₁z₁ hz₁z
    have hw₂z : w₂ ≪ z := WayBelow.trans_le hw₂z₂ hz₂z
    obtain ⟨w, hw, hw₁w, hw₂w⟩ := ContinuousDcpo.wayBelow_directed z w₁ hw₁z w₂ hw₂z
    exact ⟨w, ⟨z, hw, hz⟩, hw₁w, hw₂w⟩
  have hI_le : Dcpo.dSup I hneI hdirI ≤ x := by
    refine Dcpo.dSup_le I hneI hdirI fun w hw => ?_
    obtain ⟨z, hwz, hzx⟩ := hw
    exact (WayBelow.le hwz).trans (WayBelow.le hzx)
  have hx_le : x ≤ Dcpo.dSup I hneI hdirI := by
    have hx_eq := ContinuousDcpo.wayBelow_dSup (α := X) x
    have hne_x := ContinuousDcpo.wayBelow_nonempty (α := X) x
    have hdir_x := ContinuousDcpo.wayBelow_directed (α := X) x
    have hle : Dcpo.dSup {v | v ≪ x} hne_x hdir_x ≤ Dcpo.dSup I hneI hdirI := by
      refine Dcpo.dSup_le _ _ _ fun v hvx => ?_
      have hne_v := ContinuousDcpo.wayBelow_nonempty (α := X) v
      have hdir_v := ContinuousDcpo.wayBelow_directed (α := X) v
      have hv_eq := ContinuousDcpo.wayBelow_dSup (α := X) v
      have hsub : ∀ w ∈ {w | w ≪ v}, w ≤ Dcpo.dSup I hneI hdirI := fun w hw =>
        Dcpo.le_dSup I hneI hdirI ⟨v, hw, hvx⟩
      have : Dcpo.dSup {w | w ≪ v} hne_v hdir_v ≤ Dcpo.dSup I hneI hdirI :=
        Dcpo.dSup_le _ _ _ hsub
      rwa [hv_eq] at this
    rwa [hx_eq] at hle
  have hdSup : Dcpo.dSup I hneI hdirI = x := le_antisymm hI_le hx_le
  have hxI : x ≤ Dcpo.dSup I hneI hdirI := le_of_eq hdSup.symm
  obtain ⟨w, hwI, huw⟩ := h I hneI hdirI hxI
  obtain ⟨z, hwz, hzx⟩ := hwI
  exact ⟨z, WayBelow.le_trans huw hwz, hzx⟩

end WayBelow

namespace ContinuousDcpo

private theorem wayBelow_forall_le_iff_le {D : Type*} [ContinuousDcpo D] {x a : D} :
    (∀ u, u ≪ x → u ≤ a) ↔ x ≤ a := by
  constructor
  · intro hall
    rw [← ContinuousDcpo.wayBelow_dSup (α := D) x]
    exact Dcpo.dSup_le _ (ContinuousDcpo.wayBelow_nonempty x) (ContinuousDcpo.wayBelow_directed x) hall
  · intro hxa u hu
    exact (WayBelow.le hu).trans hxa

theorem not_le_iff_exists_wayBelow_not_le {D : Type*} [ContinuousDcpo D] {x a : D} :
    ¬ x ≤ a ↔ ∃ u, u ≪ x ∧ ¬ u ≤ a := by
  constructor
  · intro hxna
    by_contra hall
    push_neg at hall
    have hxa : x ≤ a := by
      rw [← ContinuousDcpo.wayBelow_dSup (α := D) x]
      exact Dcpo.dSup_le _ (ContinuousDcpo.wayBelow_nonempty x) (ContinuousDcpo.wayBelow_directed x) hall
    exact hxna hxa
  · intro ⟨u, hu, huna⟩ hxa
    exact huna ((WayBelow.le hu).trans hxa)

/-- **Subgoal** (continuous dcpo): if `x ≤ dSup s`, some element of `s` lies above `x`. -/
private theorem finite_wayBelow_bounds_exist {D : Type*} [ContinuousDcpo D] {x : D} {s : Set D}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) (hx : x ≤ Dcpo.dSup s hne hdir) :
    ∀ (F : Finset D), (∀ u ∈ F, u ≪ x) → ∃ y ∈ s, ∀ u ∈ F, u ≤ y := by
  classical
  haveI : DecidableEq D := Classical.decEq D
  intro F
  induction F using Finset.induction with
  | empty =>
    intro _
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun u hu => (Finset.notMem_empty u hu).elim⟩
  | @insert a F ha ih =>
    intro haF
    have haWB : a ≪ x := haF a (Finset.mem_insert_self a F)
    have hF : ∀ u ∈ F, u ≪ x := fun u hu => haF u (Finset.mem_insert_of_mem hu)
    obtain ⟨y₀, hy₀, hFle⟩ := ih hF
    obtain ⟨a', ha', hale⟩ := haWB s hne hdir hx
    obtain ⟨y, hy, hy₀y, haly⟩ := hdir y₀ hy₀ a' ha'
    refine ⟨y, hy, fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huF
    · exact hale.trans haly
    · exact (hFle u huF).trans hy₀y

/-- **Subgoal** (continuous dcpo): common upper bound in `s` for all `u ≪ x`. -/
private theorem exists_bound_forall_wayBelow {D : Type*} [ContinuousDcpo D] {x : D} {s : Set D}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) (hx : x ≤ Dcpo.dSup s hne hdir) :
    ∃ y ∈ s, ∀ u, u ≪ x → u ≤ y := by
  classical
  haveI : DecidableEq D := Classical.decEq D
  let I : Set D := {u | u ≪ x}
  have hfin :=
    finite_wayBelow_bounds_exist (x := x) (s := s) hne hdir hx
  by_cases hI : I.Finite
  · let F := hI.toFinset
    have hFeq : (F : Set D) = I := hI.coe_toFinset
    have hFwb : ∀ u ∈ F, u ≪ x := fun u hu => by
      have huI : u ∈ I := hFeq ▸ Finset.mem_coe.mpr hu
      exact (Set.mem_ofPred.mp huI)
    rcases hfin F hFwb with ⟨y, hy, hle⟩
    refine ⟨y, hy, fun u hu => ?_⟩
    have huF : u ∈ F :=
      Finset.mem_coe.mp (show u ∈ (F : Set D) from hFeq.symm ▸ Set.mem_ofPred.mpr hu)
    exact hle u huF
  · sorry

/-- **Subgoal** (continuous dcpo): if `x ≤ dSup s`, some element of `s` lies above `x`. -/
theorem exists_ge_of_le_dSup {D : Type*} [ContinuousDcpo D] {x : D} {s : Set D}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) (hx : x ≤ Dcpo.dSup s hne hdir) :
    ∃ y ∈ s, x ≤ y := by
  rcases exists_bound_forall_wayBelow (x := x) (s := s) hne hdir hx with ⟨y, hy, hUb⟩
  exact ⟨y, hy, (wayBelow_forall_le_iff_le (x := x) (a := y)).mp hUb⟩

end ContinuousDcpo

end GoubaultLarrecq21
