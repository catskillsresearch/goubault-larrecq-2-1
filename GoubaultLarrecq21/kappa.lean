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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Buffer coefficient `κ_S(μ)` (passs1 Layer 5.2). -/
noncomputable def kappa {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (S : Finset D) : ℝ := by
  classical
  exact (1 - eta P p) *
    (psiBuf p (μ (P.A S)) +
      ∑ T ∈ P.R.filter (fun T => S ⊂ T), FPlus p (μ (P.A S)) (μ (P.A T)))

namespace kappa

/-- **Subgoal** (kappa): nonnegativity when `η < 1/2` (passs1 `kappa_nonneg`). -/
theorem nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) : 0 ≤ kappa P p μ S := by
  classical
  dsimp [kappa]
  have hpos : 0 < 1 - eta P p := eta.one_sub_pos P p hEta
  have hψ : 0 ≤ psiBuf p (μ (P.A S)) := (psiBuf.bound p (μ (P.A S))).1
  have hF : 0 ≤ ∑ T ∈ P.R.filter (fun T => S ⊂ T), FPlus p (μ (P.A S)) (μ (P.A T)) :=
    Finset.sum_nonneg fun T _ => (FPlus.bound p _ _).1
  exact mul_nonneg hpos.le (add_nonneg hψ hF)

/-- **Subgoal** (kappa): linear mass bound (passs1 `kappa_le_linear`). -/
theorem le_linear {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) {S : Finset D} (hS : S ∈ P.R) :
    ENNReal.ofReal (kappa P p μ S) ≤
      ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) * μ (P.A S) := sorry

end kappa

end GoubaultLarrecq21