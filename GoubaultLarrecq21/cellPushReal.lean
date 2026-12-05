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
public import GoubaultLarrecq21.dirac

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
    cellPushReal P hg μ V U ≤ (μ (P.A V)).toReal * indReal (P.h V hV) U := by
  classical
  by_cases hAfin : μ (P.A V) < ⊤
  · by_cases hmem : P.h V hV ∈ U.carrier
    · have hdom := anchor_dom P μ V hV hAfin hg U
      have hle : pushforward (f ∘ f) hg (cellVal P μ V hAfin) U ≤ μ (P.A V) := by
        have := hdom
        rw [dirac.apply_eq, ite_eq_left hmem, mul_one] at this
        exact this.trans ((tsub_le_iff_right (α := ℝ≥0∞)).mpr (le_add_of_nonneg_right bot_le))
      have hAne : μ (P.A V) ≠ ⊤ := ne_of_lt hAfin
      have hne : pushforward (f ∘ f) hg (cellVal P μ V hAfin) U ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hle hAfin)
      have h1 := (ENNReal.toReal_le_toReal hne hAne).mpr hle
      simp only [cellPushReal, dite_eq_left hAfin, indReal, hmem, ↓reduceIte]
      simpa [one_mul] using h1
    · have hdom := anchor_dom P μ V hV hAfin hg U
      have hzero : pushforward (f ∘ f) hg (cellVal P μ V hAfin) U = 0 := by
        simpa [dirac.apply_eq, hmem, mul_zero] using hdom
      simp only [cellPushReal, dite_eq_left hAfin, indReal, hmem, ↓reduceIte, hzero, ENNReal.toReal_zero, mul_zero,
        le_rfl]
  · simp only [cellPushReal, dite_eq_right hAfin, ENNReal.toReal_zero, mul_zero, le_rfl]
    dsimp [indReal]
    split_ifs <;> exact mul_nonneg ENNReal.toReal_nonneg (by norm_num)

/-- **Subgoal** (cellPushReal): nonnegativity and mass bound (passs1 `cellPushReal_bounds`). -/
theorem bounds {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) {V : Finset D} (hV : V ∈ P.R) (U : ScottOpen D) :
    0 ≤ cellPushReal P hg μ V U ∧
      cellPushReal P hg μ V U ≤ (μ (P.A V)).toReal * indReal (P.h V hV) U :=
  And.intro (nonneg P hg hfin V U) (le_mass_mul_ind P hg hfin V hV U)

end cellPushReal

end GoubaultLarrecq21