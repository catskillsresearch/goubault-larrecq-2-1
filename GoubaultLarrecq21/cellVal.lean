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

end GoubaultLarrecq21