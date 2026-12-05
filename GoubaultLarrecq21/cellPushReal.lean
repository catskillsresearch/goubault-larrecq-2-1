/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottContinuous
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.indReal

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- Real-valued pushforward cell mass (passs1 Layer 6.2). -/
noncomputable def cellPushReal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (V : Finset D) (U : ScottOpen D) : ℝ := by
  classical
  exact if hfin : μ (P.A V) < ⊤ then
    (pushforward (f ∘ f) hg (cellVal P μ V hfin) U).toReal
  else 0

namespace cellPushReal

/-- **Subgoal** (cellPushReal): matches pushforward mass when `μ(A_V) < ⊤`. -/
theorem pushforward_eq_ofReal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (V : Finset D)
    (hAfin : μ (P.A V) < ⊤) (U : ScottOpen D) :
    pushforward (f ∘ f) hg (cellVal P μ V hAfin) U =
      ENNReal.ofReal (cellPushReal P hg μ V U) := by
  classical
  dsimp [pushforward, cellPushReal]
  simp [hAfin]
  have hle :=
    cellVal.le_A P μ V hAfin (ScottOpen.preimage (f ∘ f) hg U)
  have hne : _ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle hAfin)
  rw [ENNReal.ofReal_toReal hne]

/-- **Subgoal** (cellPushReal): nonnegativity when `μ(univ) < ⊤`. -/
theorem nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (V : Finset D) (U : ScottOpen D) :
    0 ≤ cellPushReal P hg μ V U := by
  classical
  dsimp [cellPushReal]
  split_ifs with hAfin
  · exact ENNReal.toReal_nonneg
  · norm_num

/-- **Subgoal** (cellPushReal): domination by `r_V · 1_{h_V ∈ U}` (passs1 `cellPushReal_bounds`). -/
theorem le_mass_mul_ind {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (V : Finset D) (hV : V ∈ P.R) (U : ScottOpen D) :
    cellPushReal P hg μ V U ≤ (μ (P.A V)).toReal * indReal (P.h V hV) U := sorry

end cellPushReal

end GoubaultLarrecq21