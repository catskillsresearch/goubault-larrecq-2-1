/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.wPlusReal

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace GoubaultLarrecq21

/-- Lifted ramp `w_+` on `ℝ≥0∞` (passs1 Layer 4.5). -/
noncomputable def wPlus (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  wPlusReal p (clamp p.a1 r)

namespace wPlus

theorem nonneg (p : TentParams) (r : ℝ≥0∞) : 0 ≤ wPlus p r := by
  unfold wPlus
  exact wPlusReal.nonneg p _

theorem le_one (p : TentParams) (r : ℝ≥0∞) : wPlus p r ≤ 1 := by
  unfold wPlus
  exact wPlusReal.le_one p _

/-- **Subgoal** (wPlus): continuity on `ℝ≥0∞`. -/
theorem continuous (p : TentParams) : Continuous (wPlus p) :=
  (wPlusReal.continuous p).comp (clamp.continuous p.a1)

/-- **Subgoal** (wPlus): unit value on the plateau `r ≥ a₁`. -/
theorem eq_one_on_plateau (p : TentParams) {r : ℝ≥0∞} (hr : ENNReal.ofReal p.a1 ≤ r) :
    wPlus p r = 1 := by
  unfold wPlus
  rw [clamp.clamp_eq_of_ofReal_le (le_of_lt p.a1_pos) hr]
  exact wPlusReal.eq_one_of_ge_a1 p (le_rfl : p.a1 ≤ p.a1)

end wPlus

end GoubaultLarrecq21