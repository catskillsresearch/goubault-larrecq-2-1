/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wPlusReal
public import GoubaultLarrecq21.WPlusReal
public import GoubaultLarrecq21.wTentReal

@[expose] public section

open scoped BigOperators Topology

namespace GoubaultLarrecq21

/-- Real-domain cross-profile buffer `F_+(R,t) = u·w_+(R) - W_+(u)` with `u = min(min t R) a₁` (passs1 Layer 4.4). -/
noncomputable def FPlusReal (p : TentParams) (R t : ℝ) : ℝ :=
  let u := min (min t R) p.a1
  u * wPlusReal p R - WPlusReal p u

namespace FPlusReal

/-- **Subgoal** (FPlusReal): continuity on `ℝ × ℝ`. -/
theorem continuous (p : TentParams) : Continuous (fun x : ℝ × ℝ => FPlusReal p x.1 x.2) := by
  dsimp only [FPlusReal]
  have hu : Continuous (fun x : ℝ × ℝ => min (min x.2 x.1) p.a1) :=
  ((continuous_snd.min continuous_fst).min continuous_const)
  exact (hu.mul ((wPlusReal.continuous p).comp continuous_fst)).sub
    ((WPlusReal.continuous p).comp hu)

/-- Monotonicity of `F_+(R, t)` in `t` (passs1 `FPlusReal_mono_right`). -/
theorem mono_right (p : TentParams) {R t₁ t₂ : ℝ}
    (hR : 0 ≤ R) (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    FPlusReal p R t₁ ≤ FPlusReal p R t₂ := by
  unfold FPlusReal
  set u₁ := min (min t₁ R) p.a1
  set u₂ := min (min t₂ R) p.a1
  have hu₁_nonneg : 0 ≤ u₁ := le_min (le_min ht₁ hR) (le_of_lt p.a1_pos)
  have hu₁₂ : u₁ ≤ u₂ := min_le_min_right _ (min_le_min_right _ hle)
  have hu₂_a1 : u₂ ≤ p.a1 := min_le_right _ _
  have hu₂_R : u₂ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have hconv := WPlusReal.convex_upper p hu₁_nonneg hu₁₂ hu₂_a1
  have hw := wPlusReal.mono p hu₂_R
  have hstep := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hu₁₂)
  linarith

/-- Monotonicity of `F_+(R, t)` in `R` (passs1 `FPlusReal_mono_left`). -/
theorem mono_left (p : TentParams) {R₁ R₂ t : ℝ}
    (hR₁ : 0 ≤ R₁) (ht : 0 ≤ t) (hle : R₁ ≤ R₂) :
    FPlusReal p R₁ t ≤ FPlusReal p R₂ t := by
  unfold FPlusReal
  set u₁ := min (min t R₁) p.a1
  set u₂ := min (min t R₂) p.a1
  have hu₁_nonneg : 0 ≤ u₁ := le_min (le_min ht hR₁) (le_of_lt p.a1_pos)
  have hu₁₂ : u₁ ≤ u₂ := min_le_min_right _ (min_le_min_left _ hle)
  have hu₂_a1 : u₂ ≤ p.a1 := min_le_right _ _
  have hu₂_R₂ : u₂ ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h1 := mul_le_mul_of_nonneg_left (wPlusReal.mono p hle) hu₁_nonneg
  have hconv := WPlusReal.convex_upper p hu₁_nonneg hu₁₂ hu₂_a1
  have hw := wPlusReal.mono p hu₂_R₂
  have hstep := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hu₁₂)
  linarith

/-- Nonnegativity of `F_+(R, t)` (passs1 `FPlusReal_nonneg`). -/
theorem nonneg (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) : 0 ≤ FPlusReal p R t := by
  have h0 : FPlusReal p R 0 = 0 := by
    dsimp [FPlusReal, WPlusReal, wPlusReal]
    simp [min_eq_left hR, min_eq_left (le_of_lt p.a1_pos), le_of_lt p.ha]
  rw [← h0]
  exact mono_right p hR le_rfl ht

/-- Upper bound `F_+(R, t) ≤ F_+(R, R)` (passs1 `FPlusReal_le_diag`). -/
theorem le_diag (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ FPlusReal p R R := by
  by_cases h : t ≤ R
  · exact mono_right p hR ht h
  · push Not at h
    simp [FPlusReal, min_eq_right (le_of_lt h)]

private theorem diagonal_le_cap (p : TentParams) {R : ℝ} :
    FPlusReal p R R ≤ p.b * (p.a1 - p.a) := by
  have hF :
      FPlusReal p R R = min R p.a1 * wPlusReal p R - WPlusReal p (min R p.a1) := by
    dsimp [FPlusReal]
    simp only [min_self]
  by_cases hRa : R ≤ p.a
  · have hmin : min R p.a1 ≤ p.a := by
      rw [min_eq_left (hRa.trans (le_of_lt p.a_lt_a1))]
      exact hRa
    rw [hF, wPlusReal.eq_zero_of_le_a (p := p) (x := R) hRa,
      WPlusReal.eq_zero_of_le_a (p := p) (x := min R p.a1) hmin]
    simp
    exact mul_nonneg p.hb.le (sub_nonneg.mpr (le_of_lt (TentParams.a_lt_a1 p)))
  · by_cases hRa1 : R ≤ p.a1
    · have hta : p.a < R := lt_of_not_ge hRa
      have hu : min R p.a1 = R := min_eq_left hRa1
      have hw := wPlusReal.eq_log_of_mem_Ioo (p := p) (x := R) hta hRa1
      have hW : WPlusReal p R = p.b * (R * Real.log (R / p.a) - R + p.a) := by
        dsimp [WPlusReal]
        simp [not_le.mpr hta, hRa1]
      rw [hF, hu, hw, hW]
      have hle : R - p.a ≤ p.a1 - p.a := by linarith [hRa1, hta, p.ha.le]
      ring_nf
      nlinarith [hle, p.hb.le]
    · have ha1lt : p.a1 < R := lt_of_not_ge hRa1
      have hu : min R p.a1 = p.a1 := min_eq_right (le_of_lt ha1lt)
      rw [hF, hu, wPlusReal.eq_one_of_gt_a1 (p := p) (x := R) ha1lt, WPlusReal.WPlusReal_at_a1 p]
      ring_nf
      exact le_rfl

/-- **Subgoal** (FPlusReal): uniform cap bound (passs1 `FPlusReal_le_cap`). -/
theorem le_cap (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ p.b * (p.a1 - p.a) :=
  (le_diag p hR ht).trans (diagonal_le_cap (p := p) (R := R))

private theorem diagonal_le_b_mul_R (p : TentParams) {R : ℝ} (hR : 0 ≤ R) :
    FPlusReal p R R ≤ p.b * R := by
  have hF :
      FPlusReal p R R = min R p.a1 * wPlusReal p R - WPlusReal p (min R p.a1) := by
    dsimp [FPlusReal]
    simp only [min_self]
  by_cases hRa : R ≤ p.a
  · have hmin : min R p.a1 ≤ p.a := by
      rw [min_eq_left (hRa.trans (le_of_lt p.a_lt_a1))]
      exact hRa
    rw [hF, wPlusReal.eq_zero_of_le_a (p := p) (x := R) hRa,
      WPlusReal.eq_zero_of_le_a (p := p) (x := min R p.a1) hmin]
    simp
    exact mul_nonneg p.hb.le hR
  · by_cases hRa1 : R ≤ p.a1
    · have hta : p.a < R := lt_of_not_ge hRa
      have hu : min R p.a1 = R := min_eq_left hRa1
      have hw := wPlusReal.eq_log_of_mem_Ioo (p := p) (x := R) hta hRa1
      have hW : WPlusReal p R = p.b * (R * Real.log (R / p.a) - R + p.a) := by
        dsimp [WPlusReal]
        simp [not_le.mpr hta, hRa1]
      rw [hF, hu, hw, hW]
      ring_nf
      nlinarith [p.hb.le, p.ha.le, hta]
    · have hta : p.a < R := lt_of_not_ge hRa
      have ha1lt : p.a1 < R := lt_of_not_ge hRa1
      have hu : min R p.a1 = p.a1 := min_eq_right (le_of_lt ha1lt)
      rw [hF, hu, wPlusReal.eq_one_of_gt_a1 (p := p) (x := R) ha1lt, WPlusReal.WPlusReal_at_a1 p]
      have hcap : p.a1 - p.a ≤ R := by linarith [hta, ha1lt, p.ha.le]
      ring_nf
      nlinarith [p.hb.le, hcap]

/-- **Subgoal** (FPlusReal): linear-in-`R` bound (passs1 `FPlusReal_le_b_mul_R`). -/
theorem le_b_mul_R (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ p.b * R :=
  (le_diag p hR ht).trans (diagonal_le_b_mul_R p hR)

/-- **Subgoal** (FPlusReal): vanishing when `R ≤ a` (passs1 `FPlusReal_eq_zero_of_le_a`). -/
theorem eq_zero_of_le_a (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) (hRa : R ≤ p.a) :
    FPlusReal p R t = 0 := by
  dsimp [FPlusReal]
  have hR' : wPlusReal p R = 0 := wPlusReal.eq_zero_of_le_a p hRa
  have hu : min (min t R) p.a1 ≤ p.a :=
    le_trans (min_le_left (min t R) p.a1) (le_trans (min_le_right t R) hRa)
  have hW : WPlusReal p (min (min t R) p.a1) = 0 := WPlusReal.eq_zero_of_le_a p hu
  simp [hR', hW]

/-- **Subgoal** (FPlusReal): cross-profile transport (passs1 `FPlusReal_cross_transport`). -/
theorem cross_transport (p : TentParams) {t q R : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hle : t + q ≤ R) :
    FPlusReal p R (t + q) - FPlusReal p R t ≥
      q * max (wTentReal p R - wTentReal p (t + q)) 0 := by
  have hR : 0 ≤ R := (add_nonneg ht hq).trans hle
  by_cases hK0 : p.K0 < t + q
  · have hw := wTentReal.antitone_on_Ici_K0 p (le_of_lt hK0) hle
    have hmax : max (wTentReal p R - wTentReal p (t + q)) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hw)
    rw [hmax, mul_zero]
    exact sub_nonneg.mpr (mono_right p hR ht (le_add_of_nonneg_right hq))
  · push Not at hK0
    by_cases ha1 : p.a1 ≤ t + q
    · have h1 : wTentReal p (t + q) = 1 := by
        rw [wTentReal.eq_wPlus_of_le_K0 p hK0, wPlusReal.eq_one_of_ge_a1 p ha1]
      have h2 : wTentReal p R ≤ 1 :=
        (wTentReal.le_wPlus p R).trans (wPlusReal.le_one p R)
      have hmax : max (wTentReal p R - wTentReal p (t + q)) 0 = 0 :=
        max_eq_right (by linarith)
      rw [hmax, mul_zero]
      exact sub_nonneg.mpr (mono_right p hR ht (le_add_of_nonneg_right hq))
    · push Not at ha1
      have hu1 : min (min t R) p.a1 = t := by
        rw [min_eq_left (le_trans (le_add_of_nonneg_right hq) hle),
          min_eq_left (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right hq) ha1))]
      have hu2 : min (min (t + q) R) p.a1 = t + q := by
        rw [min_eq_left hle, min_eq_left (le_of_lt ha1)]
      have hdiff : FPlusReal p R (t + q) - FPlusReal p R t ≥
          q * (wPlusReal p R - wPlusReal p (t + q)) := by
        have hconv := WPlusReal.convex_upper p ht (le_add_of_nonneg_right hq) (le_of_lt ha1)
        simp only [FPlusReal, hu1, hu2]
        have : t + q - t = q := by ring
        rw [this] at hconv
        linarith
      have hnonneg : 0 ≤ FPlusReal p R (t + q) - FPlusReal p R t :=
        sub_nonneg.mpr (mono_right p hR ht (le_add_of_nonneg_right hq))
      have hbound : wTentReal p R - wTentReal p (t + q) ≤ wPlusReal p R - wPlusReal p (t + q) := by
        rw [wTentReal.eq_wPlus_of_le_K0 p hK0]
        linarith [wTentReal.le_wPlus p R]
      have hle_max : q * max (wTentReal p R - wTentReal p (t + q)) 0 ≤
          FPlusReal p R (t + q) - FPlusReal p R t := by
        rcases le_total (wTentReal p R - wTentReal p (t + q)) 0 with hneg | hpos
        · rw [max_eq_right hneg, mul_zero]; exact hnonneg
        · rw [max_eq_left hpos]
          exact (mul_le_mul_of_nonneg_left hbound hq).trans hdiff
      exact hle_max

end FPlusReal

end GoubaultLarrecq21