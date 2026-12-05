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
public import GoubaultLarrecq21.rawCoeff
public import GoubaultLarrecq21.kappa

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Raw cell pushforward term `(1 - η) w(r_S) g_* μ_S` (passs1 Layer 5.2). -/
noncomputable def rawTerm {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (S : Finset D) : ContValuation D := by
  classical
  exact if hfin : μ (P.A S) < ENNReal.ofReal p.K then
    ContValuation.smul
      (ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S))))
      (pushforward (f ∘ f) hg (cellVal P μ S (lt_trans hfin ENNReal.ofReal_lt_top)))
  else
    ContValuation.zero

namespace rawTerm

/-- **Subgoal** (rawTerm): dominated by anchor mass at `h_S` (passs1 `rawTerm_le_anchor`). -/
theorem le_anchor {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D)
    (S : Finset D) (hS : S ∈ P.R) (U : ScottOpen D) :
    rawTerm P p hg μ S U ≤ ENNReal.ofReal (rawCoeff P p μ S) * dirac (P.h S hS) U := sorry

end rawTerm

end GoubaultLarrecq21