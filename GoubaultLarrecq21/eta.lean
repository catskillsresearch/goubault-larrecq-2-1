/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.TentParams

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Damping parameter `η = |R|² · b` (passs1 Layer 5.2). -/
def eta {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (P.R.card : ℝ) ^ 2 * p.b

namespace eta

/-- **Subgoal** (eta): nonnegativity (passs1 `eta_nonneg`). -/
theorem nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) :
    0 ≤ eta P p :=
  mul_nonneg (sq_nonneg _) (le_of_lt p.hb)

/-- **Subgoal** (eta): positivity when `R` is nonempty (passs1 `eta_pos_of_nonempty`). -/
theorem pos_of_nonempty {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hne : P.R.Nonempty) : 0 < eta P p := by
  unfold eta
  have hcard : (0 : ℝ) < (P.R.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact mul_pos (sq_pos_of_pos hcard) p.hb

/-- **Subgoal** (eta): `1 - η > 0` when `η < 1/2` (passs1 `one_sub_eta_pos`). -/
theorem one_sub_pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) : 0 < 1 - eta P p := by linarith

/-- **Subgoal** (eta): `1 - η² > 0` when `η < 1/2` (passs1 `one_sub_eta_sq_pos`). -/
theorem one_sub_sq_pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) : 0 < 1 - (eta P p) ^ 2 := by
  have h0 : 0 ≤ eta P p := nonneg P p
  nlinarith

end eta

end GoubaultLarrecq21