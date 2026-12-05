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
      ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) * μ (P.A S) := by
  classical
  set r := μ (P.A S)
  set J := P.R.filter (fun T => S ⊂ T)
  have hηle : 0 ≤ 1 - eta P p := le_of_lt (eta.one_sub_pos P p hEta)
  have hpos : 0 < 1 - eta P p := eta.one_sub_pos P p hEta
  have hψ : ENNReal.ofReal (psiBuf p r) ≤ ENNReal.ofReal p.b * r := (psiBuf.bound p r).2.2
  have hF :
      ∀ T ∈ J, ENNReal.ofReal (FPlus p r (μ (P.A T))) ≤ ENNReal.ofReal p.b * r := fun T _ =>
    (FPlus.bound p r (μ (P.A T))).2.2
  have hsum :
      (∑ T ∈ J, ENNReal.ofReal (FPlus p r (μ (P.A T)))) ≤ ↑(J.card) * (ENNReal.ofReal p.b * r) :=
    calc ∑ T ∈ J, ENNReal.ofReal (FPlus p r (μ (P.A T)))
        ≤ ∑ _T ∈ J, ENNReal.ofReal p.b * r := Finset.sum_le_sum hF
      _ = ↑(J.card) * (ENNReal.ofReal p.b * r) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hFnn : 0 ≤ ∑ T ∈ J, FPlus p r (μ (P.A T)) :=
    Finset.sum_nonneg fun T _ => (FPlus.bound p r (μ (P.A T))).1
  have hinner :
      0 ≤ psiBuf p r + ∑ T ∈ J, FPlus p r (μ (P.A T)) :=
    add_nonneg (psiBuf.bound p r).1 hFnn
  have hsplit :
      ENNReal.ofReal (psiBuf p r + ∑ T ∈ J, FPlus p r (μ (P.A T))) ≤
        ENNReal.ofReal (psiBuf p r) + ENNReal.ofReal (∑ T ∈ J, FPlus p r (μ (P.A T))) :=
    ENNReal.ofReal_add_le
  have hsum' :
      ENNReal.ofReal (∑ T ∈ J, FPlus p r (μ (P.A T))) =
        ∑ T ∈ J, ENNReal.ofReal (FPlus p r (μ (P.A T))) :=
    ENNReal.ofReal_sum_of_nonneg fun T _ => (FPlus.bound p r (μ (P.A T))).1
  have hJsub : J ⊆ P.R := Finset.filter_subset _ _
  have hSnot : S ∉ J := by
    simp [J, Finset.mem_filter, Finset.ssubset_iff_subset_ne]
  have hJne : J ≠ P.R := by
    intro heq
    exact hSnot (heq ▸ hS)
  have hstrict : J ⊂ P.R := Finset.ssubset_iff_subset_ne.mpr ⟨hJsub, hJne⟩
  have hcount : (1 : ℝ≥0∞) + ↑(J.card) ≤ ↑(P.R.card) := by
    have hnat : J.card + 1 ≤ P.R.card := by
      simpa [Nat.succ_eq_add_one] using Nat.succ_le_of_lt (Finset.card_lt_card hstrict)
    exact_mod_cast (show (1 + J.card) ≤ P.R.card by rw [add_comm]; exact hnat)
  have hsumReal :
      ENNReal.ofReal (psiBuf p r + ∑ T ∈ J, FPlus p r (μ (P.A T))) ≤
        ENNReal.ofReal ((P.R.card : ℝ) * p.b) * r := by
    refine hsplit.trans ?_
    rw [hsum']
    refine (add_le_add hψ hsum).trans ?_
    have hnn : 0 ≤ (P.R.card : ℝ) * p.b :=
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt p.hb)
    calc ENNReal.ofReal p.b * r + ↑(J.card) * (ENNReal.ofReal p.b * r)
        = (1 + ↑(J.card)) * (ENNReal.ofReal p.b * r) := by ring
      _ ≤ ↑(P.R.card) * (ENNReal.ofReal p.b * r) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = ENNReal.ofReal ((P.R.card : ℝ) * p.b) * r := by
          simp [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnn, mul_assoc]
  dsimp [kappa]
  have hmul := mul_le_mul_of_nonneg_left hsumReal (le_of_lt (ENNReal.ofReal_pos.mpr hpos))
  rw [ENNReal.ofReal_mul hηle]
  have hbridge :
      ENNReal.ofReal (1 - eta P p) * (ENNReal.ofReal (↑P.R.card * p.b) * r) =
        ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) * r := by
    simp [ENNReal.ofReal_mul hηle, mul_assoc]
  exact hmul.trans (le_of_eq hbridge)

/-- **Subgoal** (kappa): uniform cap from C4 buffer bounds (passs1 `kappa_le_cap`). -/
theorem le_cap {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (S : Finset D) :
    kappa P p μ S ≤
      (1 - eta P p) * (p.b * (p.K - p.K0) + (P.R.card : ℝ) * p.b * (p.a1 - p.a)) := by
  classical
  dsimp [kappa]
  set J := P.R.filter (fun T => S ⊂ T)
  have hη : 0 ≤ 1 - eta P p := le_of_lt (eta.one_sub_pos P p hEta)
  have hψ : psiBuf p (μ (P.A S)) ≤ p.b * (p.K - p.K0) := (psiBuf.bound p _).2.1
  have hF : ∑ T ∈ J, FPlus p (μ (P.A S)) (μ (P.A T)) ≤
      (P.R.card : ℝ) * (p.b * (p.a1 - p.a)) := by
    have hterm : ∀ T ∈ J, FPlus p (μ (P.A S)) (μ (P.A T)) ≤ p.b * (p.a1 - p.a) :=
      fun T _ => (FPlus.bound p _ _).2.1
    have hsum := Finset.sum_le_sum hterm
    have hcard : (J.card : ℝ) ≤ (P.R.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    calc ∑ T ∈ J, FPlus p (μ (P.A S)) (μ (P.A T))
        ≤ ∑ _T ∈ J, p.b * (p.a1 - p.a) := hsum
      _ = (J.card : ℝ) * (p.b * (p.a1 - p.a)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.R.card : ℝ) * (p.b * (p.a1 - p.a)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (le_of_lt p.hb)
            (sub_nonneg.mpr (le_of_lt p.a_lt_a1)))
  have hinner :
      psiBuf p (μ (P.A S)) + ∑ T ∈ J, FPlus p (μ (P.A S)) (μ (P.A T)) ≤
        p.b * (p.K - p.K0) + (P.R.card : ℝ) * p.b * (p.a1 - p.a) := by
    refine add_le_add hψ ?_
    simpa [mul_assoc] using hF
  exact mul_le_mul_of_nonneg_left hinner hη

/-- **Subgoal** (kappa): vanishes when `μ(A_S) ≤ ofReal a` (passs1 `kappa_eq_zero_of_le_a`). -/
theorem eq_zero_of_le_a {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) {S : Finset D} (hr : μ (P.A S) ≤ ENNReal.ofReal p.a) :
    kappa P p μ S = 0 := by
  classical
  dsimp [kappa]
  have hψ : psiBuf p (μ (P.A S)) = 0 :=
    (TentParams.zero_le_a_vanishes p (0 : ℝ≥0∞) hr).2.1
  have hF : ∀ T ∈ P.R.filter (fun T => S ⊂ T),
      FPlus p (μ (P.A S)) (μ (P.A T)) = 0 :=
    fun T _ => (TentParams.zero_le_a_vanishes p (μ (P.A T)) hr).2.2
  simp [hψ, Finset.sum_eq_zero hF]

end kappa

end GoubaultLarrecq21