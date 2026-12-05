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

end GoubaultLarrecq21
