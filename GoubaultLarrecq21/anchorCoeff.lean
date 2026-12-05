/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.kappa
public import GoubaultLarrecq21.rawCoeff

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Total anchor coefficient `c_S(μ) = rawCoeff + κ` (passs1 Layer 5.2). -/
noncomputable def anchorCoeff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (S : Finset D) : ℝ :=
  rawCoeff P p μ S + kappa P p μ S

namespace anchorCoeff

/-- **Subgoal** (anchorCoeff): nonnegativity (passs1 `anchorCoeff_nonneg`). -/
theorem nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) : 0 ≤ anchorCoeff P p μ S := by
  unfold anchorCoeff
  exact add_nonneg (rawCoeff.nonneg P p hEta μ S) (kappa.nonneg P p hEta μ S)

/-- **Subgoal** (anchorCoeff): vanishes when `μ(A_S) ≤ ofReal a`. -/
theorem eq_zero_of_le_a {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) {S : Finset D} (hr : μ (P.A S) ≤ ENNReal.ofReal p.a) :
    anchorCoeff P p μ S = 0 := by
  simp [anchorCoeff, rawCoeff.eq_zero_of_le_a P p μ hr, kappa.eq_zero_of_le_a P p μ hr]

end anchorCoeff

end GoubaultLarrecq21
