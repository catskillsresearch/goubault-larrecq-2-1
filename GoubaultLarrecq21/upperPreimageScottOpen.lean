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

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): Scott-open preimage of an upper finset `W ⊆ R`. -/
theorem upper_preimage_scottOpen {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (W : Finset (Finset D)) (hW_sub : W ⊆ P.R)
    (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) :
    ∃ UW : ScottOpen D, (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) := by
  classical
  set UW : ScottOpen D := {
    carrier := P.k ⁻¹' (W : Set (Finset D))
    isUpper := fun x y hxy hx => by
      simp only [Set.mem_preimage] at hx ⊢
      exact hW_up _ hx _ (ProfileData.mem_R P y) (P.k_mono hxy)
    scott := fun s hne hdir hsup => by
      obtain ⟨d, hds, hd⟩ := profile.attains_dSup P.M f P.hCont hne hdir
      refine ⟨d, hds, ?_⟩
      simpa [Set.mem_preimage, ProfileData.k_eq_profile P, hd] using hsup }
  exact ⟨UW, rfl⟩

end GoubaultLarrecq21