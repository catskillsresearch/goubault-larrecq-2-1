/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- Jones crescent mass on opens, bypassing Pettis:
`δ_μ(O, V) := μ(O) - μ(O ∩ V)`. When `μ(V) ≠ ∞` this equals `μ(O ∪ V) - μ(V)`. -/
noncomputable def openDiff {D : Type*} [Dcpo D] (μ : ContValuation D)
    (O V : ScottOpen D) : ℝ≥0∞ :=
  μ O - μ (ScottOpen.inter O V)

namespace openDiff

/-- **Subgoal** (Jones §5.1 / §3.9 note): crescent formulas agree when `μ(V)` is finite. -/
theorem eq_union_sub {D : Type*} [Dcpo D] (μ : ContValuation D)
    (O V : ScottOpen D) (hV : μ V ≠ ∞) :
    openDiff μ O V = μ (ScottOpen.union O V) - μ V := by
  have hmod :
      μ O + μ V =
        μ (ScottOpen.union O V) + μ (ScottOpen.inter O V) :=
    μ.modular O V (ScottOpen.union O V) (ScottOpen.inter O V) rfl rfl
  have hIV : μ (ScottOpen.inter O V) ≠ ∞ :=
    fun h => hV <| top_unique <| by
      rw [← h]; exact μ.mono (ScottOpen.inter O V) V Set.inter_subset_right
  have hIO : μ (ScottOpen.inter O V) ≤ μ O :=
    μ.mono (ScottOpen.inter O V) O Set.inter_subset_left
  have hO : openDiff μ O V + μ (ScottOpen.inter O V) = μ O :=
    tsub_add_cancel_of_le hIO
  have hsum :
      μ (ScottOpen.union O V) + μ (ScottOpen.inter O V) =
        openDiff μ O V + μ V + μ (ScottOpen.inter O V) := by
    calc
      μ (ScottOpen.union O V) + μ (ScottOpen.inter O V)
          = μ O + μ V := hmod.symm
      _ = openDiff μ O V + μ (ScottOpen.inter O V) + μ V := by rw [← hO]
      _ = openDiff μ O V + μ V + μ (ScottOpen.inter O V) := by ac_rfl
  have hunion :
      μ (ScottOpen.union O V) = openDiff μ O V + μ V :=
    (ENNReal.add_left_inj hIV).mp hsum
  exact ENNReal.eq_sub_of_add_eq hV hunion.symm

/-- **Subgoal** (Jones §5.1 note): `δ_μ(-, V)` is monotone in the first open
when `μ(V)` is finite (so `δ` matches `μ(O ∪ V) - μ(V)`). -/
theorem mono_left {D : Type*} [Dcpo D] (μ : ContValuation D)
    {O₁ O₂ V : ScottOpen D} (h : O₁.carrier ⊆ O₂.carrier) (hV : μ V ≠ ∞) :
    openDiff μ O₁ V ≤ openDiff μ O₂ V := by
  rw [eq_union_sub μ O₁ V hV, eq_union_sub μ O₂ V hV]
  exact tsub_le_tsub_right
    (μ.mono _ _ (Set.union_subset_union_left (t := V.carrier) h)) _

/-- **Subgoal** (Jones §5.1 note): crescent mass vanishes when `O ⊆ V`. -/
theorem eq_zero_of_subset {D : Type*} [Dcpo D] (μ : ContValuation D)
    {O V : ScottOpen D} (h : O.carrier ⊆ V.carrier) :
    openDiff μ O V = 0 := by
  have hinter : (ScottOpen.inter O V).carrier = O.carrier := by
    ext x; exact ⟨And.left, fun hx => ⟨hx, h hx⟩⟩
  simp [openDiff, ContValuation.congr_carrier μ hinter]

/-- **Subgoal** (Jones §5.1 note): crescent mass is at most the mass of the first open. -/
theorem le_left {D : Type*} [Dcpo D] (μ : ContValuation D) (O V : ScottOpen D) :
    openDiff μ O V ≤ μ O :=
  tsub_le_self

/-- **Subgoal** (Jones §5.1 note): telescoping for a 3-term nested chain. -/
theorem telescope_pair {D : Type*} [Dcpo D] (μ : ContValuation D)
    (W₀ W₁ W₂ : ScottOpen D)
    (h01 : W₀.carrier ⊆ W₁.carrier) (h12 : W₁.carrier ⊆ W₂.carrier) :
    openDiff μ W₁ W₀ + openDiff μ W₂ W₁ = openDiff μ W₂ W₀ := by
  have hW10 : (ScottOpen.inter W₁ W₀).carrier = W₀.carrier := by
    ext x; exact ⟨And.right, fun hx => ⟨h01 hx, hx⟩⟩
  have hW21 : (ScottOpen.inter W₂ W₁).carrier = W₁.carrier := by
    ext x; exact ⟨And.right, fun hx => ⟨h12 hx, hx⟩⟩
  have hW20 : (ScottOpen.inter W₂ W₀).carrier = W₀.carrier := by
    ext x; exact ⟨And.right, fun hx => ⟨(h01.trans h12) hx, hx⟩⟩
  simp only [openDiff, ContValuation.congr_carrier μ hW10,
    ContValuation.congr_carrier μ hW21, ContValuation.congr_carrier μ hW20]
  exact add_comm (μ W₁ - μ W₀) _ ▸
    tsub_add_tsub_cancel (μ.mono _ _ h12) (μ.mono _ _ h01)

/-- **Subgoal** (Jones §5.1 note): Boolean-atom step
`δ_μ(O₁ ∪ O₂, V) = δ_μ(O₁, V) + δ_μ(O₂, V ∪ O₁)` when `μ(V ∪ O₁)` is finite. -/
theorem add_split {D : Type*} [Dcpo D] (μ : ContValuation D)
    (O₁ O₂ V : ScottOpen D) (hVO₁ : μ (ScottOpen.union V O₁) ≠ ∞) :
    openDiff μ (ScottOpen.union O₁ O₂) V =
      openDiff μ O₁ V + openDiff μ O₂ (ScottOpen.union V O₁) := by
  have hV : μ V ≠ ∞ := fun h =>
    hVO₁ <| top_unique <| by
      rw [← h]; exact μ.mono V (ScottOpen.union V O₁) Set.subset_union_left
  rw [eq_union_sub μ _ _ hV, eq_union_sub μ _ _ hV, eq_union_sub μ _ _ hVO₁]
  have hswap :
      (ScottOpen.union O₁ V).carrier = (ScottOpen.union V O₁).carrier := by
    ext x; simp [ScottOpen.union, Or.comm]
  have hbig :
      (ScottOpen.union (ScottOpen.union O₁ O₂) V).carrier =
        (ScottOpen.union O₂ (ScottOpen.union V O₁)).carrier := by
    ext x
    simp only [ScottOpen.union, Set.mem_union]
    tauto
  set A := μ (ScottOpen.union V O₁)
  set B := μ V
  set C := μ (ScottOpen.union O₂ (ScottOpen.union V O₁))
  have hμA : μ (ScottOpen.union O₁ V) = A := ContValuation.congr_carrier μ hswap
  have hμC : μ (ScottOpen.union (ScottOpen.union O₁ O₂) V) = C :=
    ContValuation.congr_carrier μ hbig
  have hAB : B ≤ A := μ.mono _ _ Set.subset_union_left
  have hAC : A ≤ C := μ.mono _ _ Set.subset_union_right
  rw [hμA, hμC, ← tsub_add_tsub_cancel hAC hAB, add_comm]

end openDiff

end GoubaultLarrecq21
