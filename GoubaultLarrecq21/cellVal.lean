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
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.pushforward

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Cell valuation `μ_S := μ_{A_S \\ B_S}` when `μ (A S) < ⊤`. -/
noncomputable def cellVal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) : ContValuation D :=
  diffVal μ (ProfileData.B_sub_A P S) hfin

namespace cellVal

/-- **Subgoal** (cellVal): mass on the whole domain is `μ(A_S) - μ(B_S)`. -/
theorem univ {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) :
    cellVal P μ S hfin (ScottOpen.univ D) = μ (P.A S) - μ (P.B S) := by
  simp only [cellVal, diffVal]
  congr 1
  · exact μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])
  · exact μ.congr_carrier (by simp [ScottOpen.inter, ScottOpen.univ])

/-- **Subgoal** (cellVal): each open mass is bounded by `μ(A_S)`. -/
theorem le_A {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hfin : μ (P.A S) < ⊤) (U : ScottOpen D) :
    cellVal P μ S hfin U ≤ μ (P.A S) := by
  dsimp [cellVal, diffVal]
  have h := μ.mono (ScottOpen.inter (P.A S) U) (P.A S) Set.inter_subset_left
  rw [tsub_le_iff_right]
  calc _ ≤ μ (P.A S) := h
    _ ≤ μ (P.A S) + μ (ScottOpen.inter (P.B S) U) :=
      le_add_of_nonneg_right bot_le

end cellVal

/-- **Subgoal** (Component 3): anchor domination (passs1 `component3_anchor_dom`). -/
theorem anchor_dom {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hS : S ∈ P.R) (hfin : μ (P.A S) < ⊤)
    (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :
    pushforward (f ∘ f) hg (cellVal P μ S hfin) U ≤
      (μ (P.A S) - μ (P.B S)) * dirac (P.h S hS) U := by
  classical
  dsimp [pushforward, cellVal, diffVal]
  rw [dirac.apply_eq]
  by_cases hmem : P.h S hS ∈ U.carrier
  · simp only [hmem, ↓reduceIte, mul_one]
    rw [← cellVal.univ P μ S hfin]
    exact (cellVal P μ S hfin).mono _ _ fun _ _ => Set.mem_univ _
  · simp only [hmem, ↓reduceIte, mul_zero]
    rw [nonpos_iff_eq_zero]
    change μ (ScottOpen.inter (P.A S) (ScottOpen.preimage (f ∘ f) hg U)) -
        μ (ScottOpen.inter (P.B S) (ScottOpen.preimage (f ∘ f) hg U)) = 0
    have heq : (ScottOpen.inter (P.A S) (ScottOpen.preimage (f ∘ f) hg U)).carrier =
        (ScottOpen.inter (P.B S) (ScottOpen.preimage (f ∘ f) hg U)).carrier := by
      apply Set.Subset.antisymm
      · rintro x ⟨hxA, hxgU⟩
        refine ⟨?_, hxgU⟩
        rw [P.B_def]
        rw [P.A_def] at hxA
        refine lt_of_le_of_ne hxA ?_
        intro hEq
        have hle : f (f x) ≤ P.h S hS := P.cell_dom S hS x hEq.symm
        exact hmem (U.isUpper hle hxgU)
      · intro x ⟨hxB, hxgU⟩
        exact ⟨ProfileData.B_sub_A P S hxB, hxgU⟩
    rw [μ.congr_carrier heq, tsub_self]

end GoubaultLarrecq21