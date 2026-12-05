/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wPlusReal

@[expose] public section

open Set
open scoped BigOperators Topology

namespace GoubaultLarrecq21

/-- Two-sided logarithmic tent `w` on `ℝ` (passs1 Layer 4.2). -/
noncomputable def wTentReal (p : TentParams) (x : ℝ) : ℝ :=
  if x ≤ p.K0 then wPlusReal p x
  else if x ≤ p.K then p.b * Real.log (p.K / x)
  else 0

namespace wTentReal

private theorem eq_of_mem_frontier_Iic {a x : ℝ} (hx : x ∈ frontier (Iic a)) : x = a :=
  mem_singleton_iff.1 (frontier_Iic_subset a hx)

theorem a1_le_K0 (p : TentParams) : p.a1 ≤ p.K0 := by simpa [TentParams.a1] using p.hK0

private theorem wPlusReal_eq_one_of_ge_a1 (p : TentParams) {x : ℝ} (hx : p.a1 ≤ x) : wPlusReal p x = 1 := by
  unfold wPlusReal
  rcases eq_or_lt_of_le hx with rfl | hxgt
  · simp [not_le.mpr (TentParams.a_lt_a1 p), wPlusReal.b_mul_log_a1_a]
  · simp [not_le.mpr (lt_trans (TentParams.a_lt_a1 p) hxgt), not_le.mpr hxgt]

theorem b_mul_log_K_K0 (p : TentParams) : p.b * Real.log (p.K / p.K0) = 1 := by
  dsimp [TentParams.K]
  have hK0pos : 0 < p.K0 * Real.exp (1 / p.b) := mul_pos p.K0_pos (Real.exp_pos _)
  rw [Real.log_div hK0pos.ne' p.K0_pos.ne', Real.log_mul p.K0_pos.ne' (Real.exp_ne_zero _),
    Real.log_exp]
  ring_nf
  field_simp [p.hb.ne']

/-- **Subgoal** (wTentReal): continuity on `ℝ` (passs1 `continuous_wTentReal`). -/
theorem continuous (p : TentParams) : Continuous (wTentReal p) := by
  unfold wTentReal
  let g1 (x : ℝ) : ℝ :=
    if x ≤ p.K0 then wPlusReal p x
    else p.b * Real.log (p.K / x)
  have hlogOn : ContinuousOn (fun x => p.b * Real.log (p.K / x)) (closure {x | ¬ x ≤ p.K0}) := by
    have hdiv : ContinuousOn (fun x => p.K / x) (Ici p.K0) :=
      ContinuousOn.div continuousOn_const continuousOn_id fun _ hx =>
        ne_of_gt (lt_of_lt_of_le p.K0_pos hx)
    have hset : {x | ¬ x ≤ p.K0} = Ioi p.K0 := by ext x; simp [not_le]
    have hdom : closure {x | ¬ x ≤ p.K0} = Ici p.K0 := by rw [hset, closure_Ioi]
    rw [hdom]
    refine ContinuousOn.mul continuousOn_const <|
      ContinuousOn.comp Real.continuousOn_log hdiv fun _ hx =>
        (div_pos p.K_pos (lt_of_lt_of_le p.K0_pos hx)).ne'
  have hg1 : Continuous g1 :=
    continuous_if
      (fun x hx => by
        have hx' : x = p.K0 :=
          eq_of_mem_frontier_Iic (show x ∈ frontier (Iic p.K0) from by simpa [Iic] using hx)
        subst hx'
        show wPlusReal p p.K0 = p.b * Real.log (p.K / p.K0)
        rw [wPlusReal_eq_one_of_ge_a1 (p := p) (x := p.K0) (a1_le_K0 p), b_mul_log_K_K0])
      ((wPlusReal.continuous p).continuousOn.mono (subset_univ _))
      hlogOn
  have heq :
      (fun x =>
        if x ≤ p.K0 then wPlusReal p x else if x ≤ p.K then p.b * Real.log (p.K / x) else 0) =
        fun x => if x ≤ p.K then g1 x else 0 := by
    funext x
    by_cases hxK : x ≤ p.K
    · by_cases hxK0 : x ≤ p.K0 <;> simp [g1, hxK, hxK0]
    · have hKlt : p.K < x := lt_of_not_ge hxK
      by_cases hxK0 : x ≤ p.K0
      · exact absurd hxK0 (not_le.mpr (lt_trans (TentParams.K0_lt_K p) hKlt))
      · simp [g1, hxK, hxK0, not_le.mp hxK]
  rw [heq]
  refine continuous_if (fun x hx => ?_) (hg1.continuousOn.mono (subset_univ _)) continuousOn_const
  have hx' := eq_of_mem_frontier_Iic (show x ∈ frontier (Iic p.K) from by simpa [Iic] using hx)
  subst hx'
  simp [g1, not_le.mpr (TentParams.K0_lt_K p), div_self p.K_pos.ne']

theorem nonneg (p : TentParams) (x : ℝ) : 0 ≤ wTentReal p x := by
  unfold wTentReal
  split_ifs with h1 h2
  · exact wPlusReal.nonneg p x
  · have hx : p.K0 < x := lt_of_not_ge h1
    have hxpos : 0 < x := lt_trans (TentParams.K0_pos p) hx
    have hdiv : 1 ≤ p.K / x := (one_le_div hxpos).2 h2
    exact mul_nonneg p.hb.le (Real.log_nonneg hdiv)
  · norm_num

theorem le_one (p : TentParams) (x : ℝ) : wTentReal p x ≤ 1 := by
  unfold wTentReal
  split_ifs with h1 h2
  · exact wPlusReal.le_one p x
  · have hx : p.K0 < x := lt_of_not_ge h1
    have hxpos : 0 < x := lt_trans (TentParams.K0_pos p) hx
    have hdiv : p.K / x ≤ p.K / p.K0 := by
      rw [div_le_div_iff₀ hxpos (TentParams.K0_pos p)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hx) (le_of_lt p.K_pos)
    have log_le : Real.log (p.K / x) ≤ Real.log (p.K / p.K0) := by
      rw [Real.log_le_log_iff (div_pos p.K_pos hxpos) (div_pos p.K_pos (TentParams.K0_pos p))]
      exact hdiv
    calc p.b * Real.log (p.K / x) ≤ p.b * Real.log (p.K / p.K0) :=
        mul_le_mul_of_nonneg_left log_le p.hb.le
      _ = 1 := b_mul_log_K_K0 p
  · norm_num

theorem eq_one_of_mem_plateau (p : TentParams) {x : ℝ} (ha1 : p.a1 ≤ x) (hK0 : x ≤ p.K0) :
    wTentReal p x = 1 := by
  unfold wTentReal
  simp only [hK0, ↓reduceIte]
  exact wPlusReal.eq_one_of_ge_a1 p ha1

theorem eq_wPlus_of_le_K0 (p : TentParams) {x : ℝ} (hx : x ≤ p.K0) : wTentReal p x = wPlusReal p x := by
  unfold wTentReal
  simp [hx]

theorem mono_on_Iic_K0 (p : TentParams) {x y : ℝ} (hy : y ≤ p.K0) (hxy : x ≤ y) :
    wTentReal p x ≤ wTentReal p y := by
  rw [eq_wPlus_of_le_K0 p (hxy.trans hy), eq_wPlus_of_le_K0 p hy]
  exact wPlusReal.mono p hxy

theorem eq_log_on_Icc (p : TentParams) {x : ℝ} (h1 : p.K0 ≤ x) (h2 : x ≤ p.K) :
    wTentReal p x = p.b * Real.log (p.K / x) := by
  unfold wTentReal
  rcases eq_or_lt_of_le h1 with rfl | hK0lt
  · simp [le_rfl, wPlusReal.eq_one_of_ge_a1 p (a1_le_K0 p), b_mul_log_K_K0 p]
  · simp [not_le.mpr hK0lt, h2]

/-- **Subgoal** (wTentReal): vanishing at or below `a` (passs1 `wTentReal_eq_zero_of_le_a`). -/
theorem eq_zero_of_le_a (p : TentParams) {x : ℝ} (hx : x ≤ p.a) : wTentReal p x = 0 := by
  unfold wTentReal
  have hK0 : x ≤ p.K0 := hx.trans (le_of_lt (TentParams.a_lt_K0 p))
  simp [hK0, wPlusReal.eq_zero_of_le_a p hx]

/-- **Subgoal** (wTentReal): vanishing above `K` (passs1 `wTentReal_eq_zero_of_K_le`). -/
theorem eq_zero_of_K_le (p : TentParams) {x : ℝ} (hx : p.K ≤ x) : wTentReal p x = 0 := by
  unfold wTentReal
  rcases lt_or_eq_of_le hx with hxK | hxK
  · have hxK0 : ¬ x ≤ p.K0 := fun h => by linarith [hxK, h, TentParams.K0_lt_K p]
    simpa [wTentReal, hxK0, not_le.mpr hxK]
  · subst hxK
    simp [wTentReal, not_le.mpr (TentParams.K0_lt_K p), le_rfl]

theorem le_wPlus (p : TentParams) (x : ℝ) : wTentReal p x ≤ wPlusReal p x := by
  unfold wTentReal
  split_ifs with hK0 hK
  · rfl
  · have hx : p.K0 < x := lt_of_not_ge hK0
    have ha1x : p.a1 ≤ x := (a1_le_K0 p).trans hx.le
    rw [show wPlusReal p x = 1 from wPlusReal.eq_one_of_ge_a1 p ha1x]
    have hxpos : 0 < x := lt_trans p.K0_pos hx
    have hdiv : p.K / x ≤ p.K / p.K0 := by
      rw [div_le_div_iff₀ hxpos p.K0_pos]
      exact mul_le_mul_of_nonneg_left hx.le p.K_pos.le
    have log_le : Real.log (p.K / x) ≤ Real.log (p.K / p.K0) := by
      rw [Real.log_le_log_iff (div_pos p.K_pos hxpos) (div_pos p.K_pos p.K0_pos)]
      exact hdiv
    calc p.b * Real.log (p.K / x) ≤ p.b * Real.log (p.K / p.K0) :=
        mul_le_mul_of_nonneg_left log_le p.hb.le
      _ = 1 := b_mul_log_K_K0 p
  · simpa using wPlusReal.nonneg p x

/-- **Subgoal** (wTentReal): antitone on `{x | K₀ ≤ x}` (passs1 `wTentReal_antitone_on_Ici_K0`). -/
theorem antitone_on_Ici_K0 (p : TentParams) {x y : ℝ} (hxK0 : p.K0 ≤ x) (hxy : x ≤ y) :
    wTentReal p y ≤ wTentReal p x := by
  by_cases hyK : p.K < y
  · simpa [eq_zero_of_K_le p (le_of_lt hyK)] using nonneg p x
  · have hyKle : y ≤ p.K := le_of_not_gt hyK
    have hxKle : x ≤ p.K := hxy.trans hyKle
    rcases eq_or_lt_of_le hxy with rfl | hxylt
    · simp
    rcases lt_or_eq_of_le hxK0 with hxK0lt | hxK0rfl
    · have hxyK0 : p.K0 < y := lt_of_lt_of_le hxK0lt hxy
      have hw_y : wTentReal p y = p.b * Real.log (p.K / y) := by
        unfold wTentReal
        simp [not_le.mpr hxyK0, hyKle]
      have hw_x : wTentReal p x = p.b * Real.log (p.K / x) := by
        unfold wTentReal
        simp [not_le.mpr hxK0lt, hxKle]
      rw [hw_y, hw_x]
      have hxpos : 0 < x := lt_trans p.K0_pos hxK0lt
      have hypos : 0 < y := lt_trans hxpos hxylt
      have hdiv : p.K / y ≤ p.K / x :=
        (div_le_div_iff₀ hypos hxpos).mpr (mul_le_mul_of_nonneg_left hxylt.le p.K_pos.le)
      have hlog := (Real.log_le_log_iff (div_pos p.K_pos hypos) (div_pos p.K_pos hxpos)).mpr hdiv
      exact mul_le_mul_of_nonneg_left hlog p.hb.le
    · subst hxK0rfl
      rcases le_or_gt y p.K0 with hyK0le | hyK0lt
      · have hyK0 : y = p.K0 := le_antisymm hyK0le hxy
        subst hyK0
        simp [wTentReal]
      · have hw0 : wTentReal p p.K0 = 1 :=
          eq_one_of_mem_plateau p (a1_le_K0 p) le_rfl
        have hle1 := le_one p y
        rw [hw0]
        unfold wTentReal at hle1 ⊢
        simp only [not_le.mpr hyK0lt, hyKle, le_rfl] at hle1 ⊢
        exact hle1

end wTentReal

end GoubaultLarrecq21