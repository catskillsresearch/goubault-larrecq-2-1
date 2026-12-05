/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ProfileData

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Profiles whose anchor lies in `U` (passs1 Layer 5.3). -/
noncomputable def activeProfiles {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (U : ScottOpen D) : Finset (Finset D) := by
  classical
  exact (P.R.attach.filter (fun S => P.h S.1 S.2 ∈ U.carrier)).image Subtype.val

namespace activeProfiles

/-- **Subgoal** (activeProfiles): upward closure data (passs1 `active_upperClosure_props`). -/
theorem upperClosure_props {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (U : ScottOpen D) :
    ∃ (W : Finset (Finset D)) (UW : ScottOpen D),
      activeProfiles P U ⊆ W ∧
      W ⊆ P.R ∧
      (∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) ∧
      (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) ∧
      (UW : Set D) ⊆ (U : Set D) ∧
      (∀ S ∈ activeProfiles P U, (P.A S : Set D) ⊆ (UW : Set D)) := sorry

end activeProfiles

end GoubaultLarrecq21