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
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.wPlusReal
public import GoubaultLarrecq21.wTentReal
public import GoubaultLarrecq21.WPlusReal
public import GoubaultLarrecq21.FPlusReal
public import GoubaultLarrecq21.psiReal
public import GoubaultLarrecq21.wPlus
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus
public import GoubaultLarrecq21.psiBuf
public import GoubaultLarrecq21.eta
public import GoubaultLarrecq21.kappa
public import GoubaultLarrecq21.rawTerm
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
