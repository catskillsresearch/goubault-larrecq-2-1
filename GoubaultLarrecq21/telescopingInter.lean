/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.finsetExistsMinimalSubset
public import GoubaultLarrecq21.upperEraseMinimalProps
public import GoubaultLarrecq21.upperPreimageScottOpen
public import GoubaultLarrecq21.ennrealEqAddTsubOfAddEq

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): unified upper-set telescoping (passs1 `telescoping_inter`). -/
theorem telescoping_inter {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (V : ScottOpen D) :
    ∀ (n : ℕ) (W : Finset (Finset D)), W.card = n →
      W ⊆ P.R →
      (∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) →
      ∀ (UW : ScottOpen D), (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) →
      μ (UW.inter V) < ⊤ →
      ∑ S ∈ W, (μ ((P.A S).inter V) - μ ((P.B S).inter V)) = μ (UW.inter V) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hcard hW_sub hW_up UW hUW hfin
    rcases W.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty]
      symm
      exact μ.strict _ (by
        ext x
        simp only [ScottOpen.inter, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, _⟩; rw [show UW.carrier = P.k ⁻¹' ↑(∅ : Finset (Finset D)) from hUW,
          Set.mem_preimage, Finset.mem_coe] at hx; simp at hx)
    · obtain ⟨S, hSW, hS_min⟩ := finset_exists_minimal_subset W hne
      obtain ⟨hW₀_sub, hW₀_up, hAbove, hW_eq, hS_notin, hcard_lt⟩ :=
        upper_erase_minimal_props P W hW_sub hW_up hSW hS_min
      set W₀ := W.erase S
      obtain ⟨UW₀, hUW₀⟩ := upper_preimage_scottOpen P W₀ hW₀_sub hW₀_up
      have hWcoe : (↑W : Set (Finset D)) = ↑(W₀ ∪ {S}) := by
        rw [hW_eq]; ext; simp [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      have hcoeUnion : (↑W₀ : Set (Finset D)) ∪ {S} = ↑(W₀ ∪ {S}) := by
        ext T; simp [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton]
      have hcup : (UW.inter V).carrier =
          (UW₀.inter V).carrier ∪ ((P.A S).inter V).carrier := by
        simp only [ScottOpen.inter]
        rw [show UW.carrier = P.k ⁻¹' ↑W from hUW, show UW₀.carrier = P.k ⁻¹' ↑W₀ from hUW₀, hWcoe,
          show P.k ⁻¹' ↑(W₀ ∪ {S}) = P.k ⁻¹' (↑W₀ ∪ {S}) from congr_arg _ hcoeUnion.symm,
          ProfileData.preimage_insert_union_A P W₀ S hAbove, Set.union_inter_distrib_right]
        congr 1 <;> ext x <;> simp [ScottOpen.inter, Set.mem_inter_iff]
      have hcap : ((P.B S).inter V).carrier =
          (UW₀.inter V).carrier ∩ ((P.A S).inter V).carrier := by
        have hB : (P.B S).carrier = P.k ⁻¹' ↑W₀ ∩ (P.A S).carrier :=
          (ProfileData.preimage_inter_A_eq_B P W₀ S hS_notin hAbove).symm
        ext x
        simp only [ScottOpen.inter, Set.mem_inter_iff, hB, show UW₀.carrier = P.k ⁻¹' ↑W₀ from hUW₀]
        grind
      have hmod : μ (UW₀.inter V) + μ ((P.A S).inter V) =
          μ (UW.inter V) + μ ((P.B S).inter V) :=
        μ.modular (UW₀.inter V) ((P.A S).inter V) (UW.inter V) ((P.B S).inter V) hcup hcap
      have hB_le_A : μ ((P.B S).inter V) ≤ μ ((P.A S).inter V) :=
        μ.mono _ _ (Set.inter_subset_inter_left _ (ProfileData.B_sub_A P S))
      have hB_le_UW : μ ((P.B S).inter V) ≤ μ (UW.inter V) := by
        refine μ.mono _ _ ?_
        intro x hx
        have hx' : x ∈ (UW₀.inter V).carrier ∩ ((P.A S).inter V).carrier := by simpa [hcap] using hx
        rcases hx' with ⟨hx0, _⟩
        exact hcup.symm ▸ Set.mem_union_left _ hx0
      have hB_ne_top : μ ((P.B S).inter V) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hB_le_UW hfin)
      have hstep : μ (UW.inter V) = μ (UW₀.inter V) + (μ ((P.A S).inter V) - μ ((P.B S).inter V)) :=
        ennreal_eq_add_tsub_of_add_eq hmod hB_le_A hB_ne_top
      have hUW₀_fin : μ (UW₀.inter V) < ⊤ :=
        lt_of_le_of_lt (μ.mono _ _ fun x hx => hcup.symm ▸ Set.mem_union_left _ hx) hfin
      have hIH : ∑ T ∈ W₀, (μ ((P.A T).inter V) - μ ((P.B T).inter V)) = μ (UW₀.inter V) :=
        ih W₀.card (hcard ▸ hcard_lt) W₀ rfl hW₀_sub hW₀_up UW₀ hUW₀ hUW₀_fin
      rw [hW_eq, Finset.sum_insert hS_notin, hIH, hstep, add_comm]

end GoubaultLarrecq21