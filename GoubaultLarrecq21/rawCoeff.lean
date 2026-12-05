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
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.kappa

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Raw anchor mass coefficient `(1 - η) w(r_S) β_S` (passs1 Layer 5.2). -/
noncomputable def rawCoeff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (S : Finset D) : ℝ := by
  classical
  exact if μ (P.A S) < ENNReal.ofReal p.K then
    (1 - eta P p) * wTent p (μ (P.A S)) * (μ (P.A S) - μ (P.B S)).toReal
  else 0

namespace rawCoeff

/-- **Subgoal** (rawCoeff): nonnegativity when `η < 1/2` (passs1 `rawCoeff_nonneg`). -/
theorem nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) : 0 ≤ rawCoeff P p μ S := by
  dsimp [rawCoeff]
  split_ifs with hfin
  · have hη : 0 < 1 - eta P p := eta.one_sub_pos P p hEta
    have hw : 0 ≤ wTent p (μ (P.A S)) := wTent.nonneg p (μ (P.A S))
    have hβ : 0 ≤ (μ (P.A S) - μ (P.B S)).toReal := by
      have hleμ : μ (P.B S) ≤ μ (P.A S) :=
        μ.mono (P.B S) (P.A S) (ProfileData.B_sub_A P S)
      simpa using (ENNReal.toReal_mono hleμ).trans (ENNReal.toReal_nonneg (μ (P.A S)))
    exact mul_nonneg (mul_nonneg hη.le hw) hβ
  · norm_num

/-- **Subgoal** (rawCoeff): bound by `(1 - η) · (μ A - μ B)` (passs1 `rawCoeff_le_beta`). -/
theorem le_beta {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    ENNReal.ofReal (rawCoeff P p μ S) ≤
      ENNReal.ofReal (1 - eta P p) * (μ (P.A S) - μ (P.B S)) := by
  dsimp [rawCoeff]
  split_ifs with hfin
  · set d := μ (P.A S) - μ (P.B S)
    have hAfin : μ (P.A S) < ⊤ := lt_trans hfin ENNReal.ofReal_lt_top
    have hsub_ne : d ≠ ⊤ := ENNReal.sub_ne_top hAfin.ne
    have hmass : d = ENNReal.ofReal d.toReal := (ENNReal.ofReal_toReal hsub_ne).symm
    have hη : 0 ≤ 1 - eta P p := le_of_lt (eta.one_sub_pos P p hEta)
    have hw : wTent p (μ (P.A S)) ≤ 1 := wTent.le_one p (μ (P.A S))
    have hβ : 0 ≤ d.toReal := by
      simpa using (ENNReal.toReal_mono (μ.mono (P.B S) (P.A S) (ProfileData.B_sub_A P S))).trans
        ENNReal.toReal_nonneg
    have hηw : (1 - eta P p) * wTent p (μ (P.A S)) ≤ 1 - eta P p := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hw hη
    have hmul :
        (1 - eta P p) * wTent p (μ (P.A S)) * d.toReal ≤ (1 - eta P p) * d.toReal :=
      mul_le_mul_of_nonneg_right hηw hβ
    have hsplit :
        ENNReal.ofReal ((1 - eta P p) * d.toReal) =
          ENNReal.ofReal (1 - eta P p) * ENNReal.ofReal d.toReal :=
      ENNReal.ofReal_mul hη
    calc ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S)) * d.toReal)
        ≤ ENNReal.ofReal ((1 - eta P p) * d.toReal) :=
          ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal (1 - eta P p) * ENNReal.ofReal d.toReal := hsplit
      _ = ENNReal.ofReal (1 - eta P p) * d := by rw [← hmass]
  · have hK : ¬ μ (P.A S) < ENNReal.ofReal p.K := hfin
    simp [hK]

end rawCoeff

end GoubaultLarrecq21