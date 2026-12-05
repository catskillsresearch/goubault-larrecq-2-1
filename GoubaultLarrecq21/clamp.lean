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
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.TentParams

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Continuous monotone clamping `ℝ≥0∞ → ℝ` at finite level `C`, with `⊤ ↦ C`. -/
noncomputable def clamp (C : ℝ) (r : ℝ≥0∞) : ℝ :=
  ENNReal.toReal (min r (ENNReal.ofReal C))

namespace clamp

private theorem min_ofReal_ne_top (C : ℝ) (r : ℝ≥0∞) : min r (ENNReal.ofReal C) ≠ ∞ :=
  ne_top_of_lt (lt_of_le_of_lt (min_le_right r (ENNReal.ofReal C)) ENNReal.ofReal_lt_top)

theorem nonneg (C : ℝ) (r : ℝ≥0∞) : 0 ≤ clamp C r :=
  ENNReal.toReal_nonneg

/-- **Subgoal** (clamp): monotonicity on `ℝ≥0∞`. -/
theorem mono (C : ℝ) : Monotone (clamp C) := by
  intro r₁ r₂ h
  dsimp [clamp]
  exact ENNReal.toReal_mono (min_ofReal_ne_top C r₂) (min_le_min h le_rfl)

/-- **Subgoal** (clamp): continuity on `ℝ≥0∞`. -/
theorem continuous (C : ℝ) : Continuous (clamp C) := by
  unfold clamp
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hne := min_ofReal_ne_top C x
  have hmin : ContinuousAt (fun r => min r (ENNReal.ofReal C)) x :=
    continuousAt_id.inf (continuousAt_const (y := ENNReal.ofReal C))
  have htoNNReal_at : ContinuousAt ENNReal.toNNReal (min x (ENNReal.ofReal C)) :=
    ENNReal.continuousOn_toNNReal.continuousAt (ENNReal.isOpen_ne_top.mem_nhds_iff.mpr hne)
  have hcompose : ContinuousAt (ENNReal.toNNReal ∘ fun r => min r (ENNReal.ofReal C)) x :=
    ContinuousAt.comp htoNNReal_at hmin
  exact ContinuousAt.comp NNReal.continuous_coe.continuousAt hcompose

theorem clamp_eq_of_ofReal_le {C : ℝ} (hC : 0 ≤ C) {r : ℝ≥0∞} (hr : ENNReal.ofReal C ≤ r) :
    clamp C r = C := by
  dsimp [clamp]
  rcases eq_top_or_lt_top r with htop | _
  · rw [htop, min_eq_right (le_of_lt ENNReal.ofReal_lt_top)]
    exact ENNReal.toReal_ofReal hC
  · rw [min_eq_right hr]
    exact ENNReal.toReal_ofReal hC

/-- **Subgoal** (clamp): `clamp C (ofReal x) = min x C` for `x, C ≥ 0`. -/
theorem ofReal {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) :
    clamp C (ENNReal.ofReal x) = min x C := by
  rcases le_total x C with hxC | hCx
  · dsimp [clamp]
    rw [show min (ENNReal.ofReal x) (ENNReal.ofReal C) = ENNReal.ofReal x from
      min_eq_left (ENNReal.ofReal_le_ofReal hxC), ENNReal.toReal_ofReal hx]
    simp [min_eq_left hxC]
  · dsimp [clamp]
    rw [show min (ENNReal.ofReal x) (ENNReal.ofReal C) = ENNReal.ofReal C from
      min_eq_right (ENNReal.ofReal_le_ofReal hCx), ENNReal.toReal_ofReal hC]
    simp [min_eq_right hCx]

/-- **Subgoal** (clamp): if `r ≤ ofReal x` then `clamp C r ≤ x`. -/
theorem le_of_le_ofReal {C x : ℝ} {r : ℝ≥0∞} (_hC : 0 ≤ C) (hx : 0 ≤ x)
    (hr : r ≤ ENNReal.ofReal x) : clamp C r ≤ x := by
  dsimp [clamp]
  have hmin : min r (ENNReal.ofReal C) ≤ ENNReal.ofReal x := (min_le_left r _).trans hr
  have hrne : min r (ENNReal.ofReal C) ≠ ∞ :=
    ne_top_of_lt (lt_of_le_of_lt hmin ENNReal.ofReal_lt_top)
  have hne : r ≠ ∞ := ne_of_lt (lt_of_le_of_lt hr ENNReal.ofReal_lt_top)
  have hrto : r.toReal ≤ x := by
    simpa [ENNReal.toReal_ofReal hx] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  have hminle : ENNReal.toReal (min r (ENNReal.ofReal C)) ≤ r.toReal :=
    ENNReal.toReal_mono hne (min_le_left r (ENNReal.ofReal C))
  exact hminle.trans hrto

/-- **Subgoal** (clamp): `ofReal (clamp C r) ≤ r`. -/

theorem ofReal_le (C : ℝ) (r : ℝ≥0∞) : ENNReal.ofReal (clamp C r) ≤ r := by
  dsimp [clamp]
  rcases eq_top_or_lt_top r with hr | hr
  · subst hr
    have hmin : min (⊤ : ℝ≥0∞) (ENNReal.ofReal C) = ENNReal.ofReal C :=
      min_eq_right (le_of_lt ENNReal.ofReal_lt_top)
    rw [hmin, ENNReal.ofReal_toReal ENNReal.ofReal_lt_top.ne]
    exact le_top
  · have hmin := min_le_left r (ENNReal.ofReal C)
    have hne := min_ofReal_ne_top C r
    calc ENNReal.ofReal (ENNReal.toReal (min r (ENNReal.ofReal C)))
        = min r (ENNReal.ofReal C) := ENNReal.ofReal_toReal hne
      _ ≤ r := hmin

end clamp

end GoubaultLarrecq21