/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.anchorCoeff

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Uniform upper bound `C_max` on anchor coefficients (passs1 Layer 5.2). -/
noncomputable def coeffMax {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (1 - eta P p) * (p.K + p.b * (p.K - p.K0) + (P.R.card : ℝ) * p.b * (p.a1 - p.a))

namespace coeffMax

/-- **Subgoal** (coeffMax): `anchorCoeff ≤ coeffMax` (passs1 `anchorCoeff_le_coeffMax`). -/
theorem anchorCoeff_le {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    anchorCoeff P p μ S ≤ coeffMax P p := by
  unfold anchorCoeff coeffMax
  linarith [rawCoeff.le_cap P p hEta μ S, kappa.le_cap P p hEta μ S]

end coeffMax

end GoubaultLarrecq21
