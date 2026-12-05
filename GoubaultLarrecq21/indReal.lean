/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.dirac

@[expose] public section

namespace GoubaultLarrecq21

/-- Real-valued indicator `1_{x ∈ U}` (passs1 Layer 6.2). -/
noncomputable def indReal {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) : ℝ := by
  classical
  exact if x ∈ U.carrier then 1 else 0

namespace indReal

/-- **Subgoal** (indReal): matches `dirac` on `ℝ≥0∞`. -/
theorem dirac_apply_eq {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    dirac x U = ENNReal.ofReal (indReal x U) := by
  classical
  dsimp [dirac, indReal]
  by_cases hx : x ∈ U.carrier <;> simp [dirac, indReal, hx]

theorem nonneg {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) : 0 ≤ indReal x U := by
  dsimp [indReal]
  split_ifs <;> norm_num

end indReal

end GoubaultLarrecq21