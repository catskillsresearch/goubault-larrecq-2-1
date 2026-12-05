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
public import GoubaultLarrecq21.anchorCoeff
public import GoubaultLarrecq21.coeffMax

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Anchor upper bound `τ(μ) = ∑_{S ∈ R} c_S(μ) δ_{h_S}` (passs1 Layer 5.2). -/
noncomputable def anchorBound {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    ContValuation.smul (ENNReal.ofReal (anchorCoeff P p μ S.1)) (dirac (P.h S.1 S.2))

namespace anchorBound

/-- **Subgoal** (anchorBound): evaluation formula (passs1 finset-sum specialization). -/
theorem apply {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (U : ScottOpen D) :
    anchorBound P p μ U =
      ∑ S ∈ P.R.attach,
        ENNReal.ofReal (anchorCoeff P p μ S.1) * dirac (P.h S.1 S.2) U := by
  dsimp [anchorBound]
  exact ContValuation.finsetSum_apply _ _ U

end anchorBound

end GoubaultLarrecq21