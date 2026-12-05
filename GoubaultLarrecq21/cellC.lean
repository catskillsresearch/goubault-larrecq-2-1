/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.DirectedHelpers
public import GoubaultLarrecq21.ScottContinuous
public import GoubaultLarrecq21.WayBelow
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.IsFinitelySeparated
public import GoubaultLarrecq21.IsFSDomain
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.SubprobSet
public import GoubaultLarrecq21.SubprobValuation
public import GoubaultLarrecq21.ProbValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.diffVal
public import GoubaultLarrecq21.profile
public import GoubaultLarrecq21.profileRange
public import GoubaultLarrecq21.preimageUpperScottOpen
public import GoubaultLarrecq21.openA
public import GoubaultLarrecq21.openB

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- `C_S = {x | k x = S}` (the profile cell of `S`). -/
def cellC {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (S : Finset D) : Set D :=
  {x | profile M f x = S}

namespace openA

/-- **Subgoal** (openA): `A_S \ B_S = C_S`. -/
theorem sdiff_B_eq_C {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) :
    (openA M f hf S : Set D) \ (openB M f hf S : Set D) = cellC M f S := by
  ext x
  simp only [cellC, Set.mem_ofPred_eq, Set.mem_sdiff]
  have memA : x ∈ (openA M f hf S : Set D) ↔ S ⊆ profile M f x := by
    change x ∈ (openA M f hf S).carrier ↔ _
    simp [openA, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage]
  have memB : x ∈ (openB M f hf S : Set D) ↔ S ⊂ profile M f x := by
    change x ∈ (openB M f hf S).carrier ↔ _
    simp [openB, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage]
  simp only [memA, memB]
  constructor
  · rintro ⟨hle, hnot⟩
    exact (hle.eq_of_not_ssubset hnot).symm
  · intro h
    rw [h]
    refine ⟨Finset.Subset.refl S, ?_⟩
    intro hlt
    exact hlt.ne rfl

/-- **Subgoal** (openA): larger profiles give smaller `A` sets. -/
theorem antitone {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {S T : Finset D} (hST : S ⊆ T) :
    (openA M f hf T : Set D) ⊆ (openA M f hf S : Set D) := by
  intro x hx
  dsimp [openA, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage, SetLike.mem_coe] at hx ⊢
  exact hST.trans hx

/-- **Subgoal** (openA): strict profile growth swaps `A`/`B` inclusion. -/
theorem subset_B_of_ssubset {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {S T : Finset D} (hST : S ⊂ T) :
    (openA M f hf T : Set D) ⊆ (openB M f hf S : Set D) := by
  intro x hx
  dsimp [openA, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage, SetLike.mem_coe] at hx
  dsimp [openB, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage, SetLike.mem_coe]
  exact hST.trans_le hx

/-- **Subgoal** (openA): upper-set insertion adds exactly `A_S`. -/
theorem preimage_insert_union {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (W₀ : Finset (Finset D)) (S : Finset D)
    (hAbove : ∀ T ∈ profileRange M f, S ⊂ T → T ∈ W₀) :
    (profile M f ⁻¹' ((W₀ ∪ {S}) : Set (Finset D))) =
      (profile M f ⁻¹' (W₀ : Set (Finset D))) ∪ (openA M f hf S : Set D) := sorry

/-- **Subgoal** (openA): overlap of preimage and new `A_S` is `B_S`. -/
theorem preimage_inter_eq_B {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (W₀ : Finset (Finset D)) (S : Finset D)
    (hS_not_mem : S ∉ W₀)
    (hAbove : ∀ T ∈ profileRange M f, S ⊂ T → T ∈ W₀) :
    (profile M f ⁻¹' (W₀ : Set (Finset D))) ∩ (openA M f hf S : Set D) =
      (openB M f hf S : Set D) := sorry

end openA

end GoubaultLarrecq21