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
public import GoubaultLarrecq21.cellC
public import GoubaultLarrecq21.profileRep
public import GoubaultLarrecq21.anchor

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  M : Finset D
  hCont : ScottContinuous f
  hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x
  k : D → Finset D
  k_def : ∀ x m, m ∈ k x ↔ m ∈ M ∧ ¬ f x ≤ m
  k_mono : Monotone k
  R : Finset (Finset D)
  R_def : ∀ S, S ∈ R ↔ ∃ x, k x = S
  A : Finset D → ScottOpen D
  B : Finset D → ScottOpen D
  A_def : ∀ S x, x ∈ (A S).carrier ↔ S ⊆ k x
  B_def : ∀ S x, x ∈ (B S).carrier ↔ S ⊂ k x
  h : ∀ S, S ∈ R → D
  cell_dom : ∀ S (hS : S ∈ R) (x : D), k x = S → f (f x) ≤ h S hS
  upper_dom : ∀ S (hS : S ∈ R) (y : D), S ⊆ k y → h S hS ≤ y
  h_ssubset : ∀ (S T : Finset D) (hS : S ∈ R) (hT : T ∈ R), S ⊂ T → h T hT ≤ h S hS
  ff_ge_h : ∀ (S : Finset D) (hS : S ∈ R) (x : D), k x = S → h S hS ≤ f (f x)

namespace ProfileData

open Finset

theorem B_sub_A {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (S : Finset D) :
    (P.B S).carrier ⊆ (P.A S).carrier := by
  intro x hx
  have hlt : S ⊂ P.k x := (P.B_def S x).mp hx
  exact (P.A_def S x).mpr (le_of_lt hlt)

theorem k_eq_profile {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (x : D) :
    P.k x = profile P.M f x := by
  classical
  ext m; simp [k_def, profile.mem_iff]

theorem mem_R {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (x : D) : P.k x ∈ P.R :=
  (P.R_def (P.k x)).mpr ⟨x, rfl⟩

/-- **Subgoal** (ProfileData): anchors decrease along strict profile growth (`S ⊂ T ↦ h_T ≤ h_S`). -/
theorem h_le_of_ssubset {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {S T : Finset D} (hSR : S ∈ P.R) (hTR : T ∈ P.R) (hST : S ⊂ T) :
    P.h T hTR ≤ P.h S hSR :=
  P.h_ssubset S T hSR hTR hST

/-- **Subgoal** (ProfileData): upper insertion splits `k⁻¹(W₀ ∪ {S})` (Component 3). -/
theorem preimage_insert_union_A {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (W₀ : Finset (Finset D)) (S : Finset D)
    (hAbove : ∀ T ∈ P.R, S ⊂ T → T ∈ W₀) :
    P.k ⁻¹' ((W₀ ∪ {S}) : Set (Finset D)) =
      P.k ⁻¹' (W₀ : Set (Finset D)) ∪ (P.A S : Set D) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_union, Finset.mem_coe, SetLike.mem_coe, P.A_def]
  constructor
  · intro hx
    rcases hx with hW₀ | hEq
    · exact Or.inl hW₀
    · refine Or.inr ?_
      exact (P.A_def S x).mpr ((Set.mem_singleton_iff.mp hEq).symm ▸ Finset.Subset.refl S)
  · intro hx
    rcases hx with hW₀ | hA
    · exact Or.inl hW₀
    · rcases eq_or_lt_of_le ((P.A_def S x).mp hA) with heq | hlt
      · exact Or.inr (by simpa [Set.mem_singleton, k_eq_profile] using heq.symm)
      · exact Or.inl (hAbove (P.k x) (mem_R P x) hlt)

/-- **Subgoal** (ProfileData): overlap of `k⁻¹ W₀` with `A_S` is `B_S` (Component 3). -/
theorem preimage_inter_A_eq_B {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (W₀ : Finset (Finset D)) (S : Finset D) (hS_not_mem : S ∉ W₀)
    (hAbove : ∀ T ∈ P.R, S ⊂ T → T ∈ W₀) :
    P.k ⁻¹' (W₀ : Set (Finset D)) ∩ (P.A S : Set D) =
      (P.B S : Set D) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, SetLike.mem_coe]
  constructor
  · rintro ⟨hW₀, hA⟩
    have hne : P.k x ≠ S := fun heq => hS_not_mem (heq ▸ hW₀)
    have hA' : S ⊆ P.k x := (P.A_def S x).mp hA
    exact (P.B_def S x).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hA', hne.symm⟩)
  · rintro hB
    have hlt : S ⊂ P.k x := (P.B_def S x).mp hB
    refine ⟨hAbove (P.k x) (mem_R P x) hlt, (P.A_def S x).mpr (le_of_lt hlt)⟩

end ProfileData

end GoubaultLarrecq21
