/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.profile

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Profiles whose anchor lies in `U` (passs1 Layer 5.3). -/
noncomputable def activeProfiles {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (U : ScottOpen D) : Finset (Finset D) := by
  classical
  exact (P.R.attach.filter (fun S => P.h S.1 S.2 ∈ U.carrier)).image Subtype.val

namespace activeProfiles

theorem mem_iff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (U : ScottOpen D)
    (S : Finset D) :
    S ∈ activeProfiles P U ↔ ∃ hS : S ∈ P.R, P.h S hS ∈ U.carrier := by
  classical
  dsimp [activeProfiles]
  constructor
  · intro hSJ
    rcases Finset.mem_image.mp hSJ with ⟨⟨S', hSR⟩, hFilt, rfl⟩
    exact ⟨hSR, (Finset.mem_filter.mp hFilt).2⟩
  · intro ⟨hSR, hsU⟩
    refine Finset.mem_image.mpr ⟨⟨S, hSR⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach P.R ⟨S, hSR⟩, hsU⟩

/-- **Subgoal** (activeProfiles): upward closure data (passs1 `active_upperClosure_props`). -/
theorem upperClosure_props {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (U : ScottOpen D) :
    ∃ (W : Finset (Finset D)) (UW : ScottOpen D),
      activeProfiles P U ⊆ W ∧
      W ⊆ P.R ∧
      (∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) ∧
      (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) ∧
      (UW : Set D) ⊆ (U : Set D) ∧
      (∀ S ∈ activeProfiles P U, (P.A S : Set D) ⊆ (UW : Set D)) := by
  classical
  set J := activeProfiles P U
  set W := P.R.filter (fun T => ∃ S ∈ J, S ⊆ T)
  set UW : ScottOpen D := {
    carrier := P.k ⁻¹' (W : Set (Finset D))
    isUpper := fun x y hxy hx => by
      simp only [Set.mem_preimage, Finset.mem_coe, W, Finset.mem_filter] at hx ⊢
      rcases hx with ⟨_, S, hSJ, hST⟩
      refine ⟨P.mem_R y, S, hSJ, ?_⟩
      exact hST.trans (P.k_mono hxy)
    scott := fun s hne hdir hsup => by
      obtain ⟨d, hds, hd⟩ := profile.attains_dSup P.M f P.hCont hne hdir
      exact ⟨d, hds, by simpa [Set.mem_preimage, ProfileData.k_eq_profile, hd] using hsup⟩ }
  refine
    ⟨W, UW, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro S hSJ
    simp only [W, Finset.mem_filter]
    refine ⟨(mem_iff P U S).mp hSJ |>.1, S, hSJ, Finset.Subset.refl _⟩
  · intro T hT
    simpa [W] using (Finset.mem_filter.mp hT).1
  · intro S hSW T hTR hST
    simp only [W, Finset.mem_filter]
    obtain ⟨S₀, hS₀J, hS₀le⟩ := (Finset.mem_filter.mp hSW).2
    exact ⟨hTR, S₀, hS₀J, hS₀le.trans hST⟩
  · intro x hx
    change x ∈ UW.carrier at hx
    rw [Set.mem_preimage] at hx
    have hxW : P.k x ∈ (W : Finset _) := by simpa [W] using hx
    rcases Finset.mem_filter.mp hxW with ⟨_, hW⟩
    rcases hW with ⟨S₀, hS₀J, hS₀le⟩
    obtain ⟨hS₀R, hS₀U⟩ := (mem_iff P U S₀).mp hS₀J
    have hsub : S₀ ⊆ P.k x := by simpa [ProfileData.k_eq_profile] using hS₀le
    exact U.isUpper (P.upper_dom S₀ hS₀R x hsub) hS₀U
  · intro S hSJ
    intro x hx'
    change x ∈ (UW : Set D)
    simp only [UW, ScottOpen.carrier, Set.mem_preimage, W, Finset.mem_filter]
    refine Finset.mem_filter.mpr ⟨P.mem_R x, S, hSJ, ?_⟩
    simpa [ProfileData.k_eq_profile] using (P.A_def S x).mp hx'

end activeProfiles

end GoubaultLarrecq21