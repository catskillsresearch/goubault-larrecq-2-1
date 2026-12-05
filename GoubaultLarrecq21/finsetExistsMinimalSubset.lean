/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): a `⊆`-minimal element of a nonempty finite set of finsets. -/
theorem finset_exists_minimal_subset {D : Type*} (W : Finset (Finset D)) (hne : W.Nonempty) :
    ∃ S ∈ W, ∀ T ∈ W, T ⊆ S → T = S := by
  classical
  let cs := W.image Finset.card
  have hcne : cs.Nonempty := Finset.image_nonempty.mpr hne
  rcases Finset.mem_image.mp (Finset.min'_mem cs hcne) with ⟨S, hS, hSm⟩
  refine ⟨S, hS, fun T hT hTS => ?_⟩
  have hTcard : T.card ∈ cs := Finset.mem_image.mpr ⟨T, hT, rfl⟩
  have hSle : S.card ≤ T.card := by simpa [hSm] using Finset.min'_le cs T.card hTcard
  exact Finset.eq_of_subset_of_card_le hTS hSle

end GoubaultLarrecq21