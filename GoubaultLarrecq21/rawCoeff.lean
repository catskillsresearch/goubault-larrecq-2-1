/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus
public import GoubaultLarrecq21.psiBuf
public import GoubaultLarrecq21.eta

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

/-- **Subgoal** (rawCoeff): uniform cap `(1 - η) K` (passs1 `rawCoeff_le_cap`). -/
theorem le_cap {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    rawCoeff P p μ S ≤ (1 - eta P p) * p.K := by
  dsimp [rawCoeff]
  split_ifs with hfin
  · have hη : 0 ≤ 1 - eta P p := le_of_lt (eta.one_sub_pos P p hEta)
    have hw : wTent p (μ (P.A S)) ≤ 1 := wTent.le_one p _
    have hA_fin : μ (P.A S) < ⊤ := lt_trans hfin ENNReal.ofReal_lt_top
    have hsub_le : μ (P.A S) - μ (P.B S) ≤ μ (P.A S) := tsub_le_self
    have hβ : (μ (P.A S) - μ (P.B S)).toReal ≤ p.K := by
      have : (μ (P.A S) - μ (P.B S)).toReal ≤ (μ (P.A S)).toReal :=
        ENNReal.toReal_mono (ne_of_lt hA_fin) hsub_le
      refine this.trans ?_
      rw [← ENNReal.toReal_ofReal (le_of_lt p.K_pos)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt hfin)
    have hηw : (1 - eta P p) * wTent p (μ (P.A S)) ≤ 1 - eta P p := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hw hη
    calc (1 - eta P p) * wTent p (μ (P.A S)) * (μ (P.A S) - μ (P.B S)).toReal
        ≤ (1 - eta P p) * (μ (P.A S) - μ (P.B S)).toReal :=
          mul_le_mul_of_nonneg_right hηw ENNReal.toReal_nonneg
      _ ≤ (1 - eta P p) * p.K := mul_le_mul_of_nonneg_left hβ hη
  · exact mul_nonneg (le_of_lt (eta.one_sub_pos P p hEta)) (le_of_lt p.K_pos)

/-- **Subgoal** (rawCoeff): vanishes when `μ(A_S) ≤ ofReal a` (passs1 `rawCoeff_eq_zero_of_le_a`). -/
theorem eq_zero_of_le_a {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) {S : Finset D} (hr : μ (P.A S) ≤ ENNReal.ofReal p.a) :
    rawCoeff P p μ S = 0 := by
  have haK : p.a < p.K := lt_trans p.a_lt_K0 p.K0_lt_K
  have hfin : μ (P.A S) < ENNReal.ofReal p.K :=
    lt_of_le_of_lt hr ((ENNReal.ofReal_lt_ofReal_iff p.K_pos).mpr haK)
  have hw0 : wTent p (μ (P.A S)) = 0 :=
    (TentParams.zero_le_a_vanishes p (μ (P.B S)) hr).1
  simp [rawCoeff, hfin, hw0]

end rawCoeff

end GoubaultLarrecq21
