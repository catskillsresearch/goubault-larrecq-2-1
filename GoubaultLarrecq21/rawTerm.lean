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
    rawTerm P p hg μ S U ≤ ENNReal.ofReal (rawCoeff P p μ S) * dirac (P.h S hS) U := by
  classical
  by_cases hfin : μ (P.A S) < ENNReal.ofReal p.K
  · have hcell : μ (P.A S) < ⊤ := lt_trans hfin ENNReal.ofReal_lt_top
    have hη : 0 < 1 - eta P p := eta.one_sub_pos P p hEta
    have hw : 0 ≤ wTent p (μ (P.A S)) := wTent.nonneg p (μ (P.A S))
    have hsub_ne : μ (P.A S) - μ (P.B S) ≠ ⊤ := ENNReal.sub_ne_top hcell.ne
    have hmass : μ (P.A S) - μ (P.B S) =
        ENNReal.ofReal ((μ (P.A S) - μ (P.B S)).toReal) := by
      rw [ENNReal.ofReal_toReal hsub_ne]
    have hfwd : rawTerm P p hg μ S U =
        ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S))) *
          pushforward (f ∘ f) hg (cellVal P μ S (lt_trans hfin ENNReal.ofReal_lt_top)) U := by
      dsimp [rawTerm]
      simp [hfin, ContValuation.smul, pushforward]
    rw [hfwd, dirac.apply_eq]
    by_cases hmem : P.h S hS ∈ U.carrier
    · simp only [hmem, reduceIte, mul_one]
      have hdom :=
        anchor_dom P μ S hS hcell hg U
      simp only [dirac.apply_eq, hmem, reduceIte, mul_one] at hdom
      refine le_trans (mul_le_mul le_rfl hdom (by positivity) (by positivity)) ?_
      rw [hmass, ← ENNReal.ofReal_mul (mul_nonneg hη.le hw)]
      dsimp [rawCoeff]
      simp only [hfin, reduceIte]
      exact le_rfl
    · simp only [hmem, reduceIte, mul_zero]
      have hdom :=
        anchor_dom P μ S hS hcell hg U
      simp only [dirac.apply_eq, hmem, reduceIte, mul_zero] at hdom
      have hpush := le_antisymm hdom bot_le
      dsimp [ContValuation.smul, pushforward] at hpush ⊢
      rw [hpush, mul_zero]
  · dsimp [rawTerm, rawCoeff]
    have hK : ¬ μ (P.A S) < ENNReal.ofReal p.K := hfin
    simp [hK, ContValuation.zero, dirac.apply_eq]

/-- **Subgoal** (rawTerm): evaluation below the cutoff (passs1 `rawTerm_apply_of_lt_K`). -/
theorem apply_of_lt_K {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (S : Finset D)
    (hfin : μ (P.A S) < ENNReal.ofReal p.K) (U : ScottOpen D) :
    rawTerm P p hg μ S U =
      ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S))) *
        pushforward (f ∘ f) hg (cellVal P μ S (lt_trans hfin ENNReal.ofReal_lt_top)) U := by
  classical
  have hfwd : rawTerm P p hg μ S U =
      ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S))) *
        pushforward (f ∘ f) hg (cellVal P μ S (lt_trans hfin ENNReal.ofReal_lt_top)) U := by
    dsimp [rawTerm]
    simp [hfin, ContValuation.smul, pushforward]
  simpa using hfwd

end rawTerm

end GoubaultLarrecq21