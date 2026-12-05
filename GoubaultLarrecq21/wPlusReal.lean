/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams

@[expose] public section

open Set
open scoped BigOperators Topology

namespace GoubaultLarrecq21

/-- Rising logarithmic ramp `w_+` on `ℝ` (passs1 Layer 4.2). -/
noncomputable def wPlusReal (p : TentParams) (x : ℝ) : ℝ :=
  if x ≤ p.a then 0
  else if x ≤ p.a1 then p.b * Real.log (x / p.a)
  else 1

namespace wPlusReal

private theorem eq_of_mem_frontier_Iic {a x : ℝ} (hx : x ∈ frontier (Iic a)) : x = a :=
  mem_singleton_iff.1 (frontier_Iic_subset a hx)

/-- Log-height identity `b · log(a₁/a) = 1` (passs1 `wPlusReal_at_a1`). -/
theorem b_mul_log_a1_a (p : TentParams) : p.b * Real.log (p.a1 / p.a) = 1 := by
  dsimp [TentParams.a1]
  have ha1pos : 0 < p.a * Real.exp (1 / p.b) := mul_pos p.ha (Real.exp_pos _)
  rw [Real.log_div ha1pos.ne' p.ha.ne', Real.log_mul p.ha.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring_nf
  field_simp [p.hb.ne']

/-- **Subgoal** (wPlusReal): continuity on `ℝ` (passs1 `continuous_wPlusReal`). -/
theorem continuous (p : TentParams) : Continuous (wPlusReal p) := by
  unfold wPlusReal
  let g0 (x : ℝ) : ℝ :=
    if x ≤ p.a then 0 else p.b * Real.log (x / p.a)
  have hlogOn : ContinuousOn (fun x => p.b * Real.log (x / p.a)) (closure {x | ¬ x ≤ p.a}) := by
    have hdiv : ContinuousOn (fun x => x / p.a) (Ici p.a) :=
      (continuousOn_id.div_const p.a).mono (subset_univ (Ici p.a))
    have hset : {x | ¬ x ≤ p.a} = Ioi p.a := by ext x; simp [not_le]
    have hdom : closure {x | ¬ x ≤ p.a} = Ici p.a := by rw [hset, closure_Ioi]
    rw [hdom]
    refine ContinuousOn.mul continuousOn_const <|
      ContinuousOn.comp Real.continuousOn_log hdiv fun _ hx =>
        (div_pos (lt_of_lt_of_le p.ha hx) p.ha).ne'
  have hg0 : Continuous g0 :=
    continuous_if
      (fun x hx => by
        have hx' := eq_of_mem_frontier_Iic (show x ∈ frontier (Iic p.a) from by simpa [Iic] using hx)
        subst hx'
        simp [g0, div_self p.ha.ne'])
      continuousOn_const hlogOn
  have heq :
      (fun x => if x ≤ p.a then (0 : ℝ) else if x ≤ p.a1 then p.b * Real.log (x / p.a) else 1) =
        fun x => if x ≤ p.a1 then g0 x else 1 := by
    funext x
    by_cases hxa1 : x ≤ p.a1
    · by_cases hxa : x ≤ p.a <;> simp [g0, hxa1, hxa]
    · have ha1lt : p.a1 < x := lt_of_not_ge hxa1
      by_cases hxa : x ≤ p.a
      · exact absurd hxa (not_le.mpr (lt_trans (TentParams.a_lt_a1 p) ha1lt))
      · simp [g0, hxa1, hxa, not_le.mp hxa1]
  rw [heq]
  refine continuous_if (fun x hx => ?_) (hg0.continuousOn.mono (subset_univ _)) continuousOn_const
  have hx' := eq_of_mem_frontier_Iic (show x ∈ frontier (Iic p.a1) from by simpa [Iic] using hx)
  subst hx'
  simp [g0, not_le.mpr (TentParams.a_lt_a1 p), b_mul_log_a1_a]

theorem nonneg (p : TentParams) (x : ℝ) : 0 ≤ wPlusReal p x := by
  unfold wPlusReal
  split_ifs with h1 h2
  · norm_num
  · have ha : p.a < x := lt_of_not_ge h1
    have hdiv : 1 ≤ x / p.a := (one_le_div p.ha).2 (le_of_lt ha)
    exact mul_nonneg p.hb.le (Real.log_nonneg hdiv)
  · norm_num

theorem le_one (p : TentParams) (x : ℝ) : wPlusReal p x ≤ 1 := by
  unfold wPlusReal
  split_ifs with h1 h2
  · norm_num
  · have ha : p.a < x := lt_of_not_ge h1
    have hxpos : 0 < x := lt_trans p.ha ha
    have ha1pos : 0 < p.a1 := TentParams.a1_pos p
    have log_le : Real.log (x / p.a) ≤ Real.log (p.a1 / p.a) := by
      rw [Real.log_le_log_iff (div_pos hxpos p.ha) (div_pos ha1pos p.ha)]
      exact div_le_div_of_nonneg_right h2 p.ha.le
    calc p.b * Real.log (x / p.a) ≤ p.b * Real.log (p.a1 / p.a) := mul_le_mul_of_nonneg_left log_le p.hb.le
      _ = 1 := b_mul_log_a1_a p
  · norm_num

theorem eq_zero_of_le_a (p : TentParams) {x : ℝ} (hx : x ≤ p.a) : wPlusReal p x = 0 := by
  simp [wPlusReal, hx]

theorem eq_log_of_mem_Ioo (p : TentParams) {x : ℝ} (hxa : p.a < x) (hxa1 : x ≤ p.a1) :
    wPlusReal p x = p.b * Real.log (x / p.a) := by
  simp [wPlusReal, not_le.mpr hxa, hxa1]

theorem eq_one_of_gt_a1 (p : TentParams) {x : ℝ} (hx : p.a1 < x) : wPlusReal p x = 1 := by
  simp [wPlusReal, not_le.mpr (lt_trans (TentParams.a_lt_a1 p) hx), not_le.mpr hx]

theorem eq_one_of_ge_a1 (p : TentParams) {x : ℝ} (hx : p.a1 ≤ x) : wPlusReal p x = 1 := by
  unfold wPlusReal
  rcases eq_or_lt_of_le hx with rfl | hxgt
  · simp [not_le.mpr (TentParams.a_lt_a1 p), b_mul_log_a1_a]
  · simp [not_le.mpr (lt_trans (TentParams.a_lt_a1 p) hxgt), not_le.mpr hxgt]

/-- Plateau identity `w_+(min x a₁) = w_+(x)` (passs1 `wPlusReal_min_a1`). -/
theorem min_a1 (p : TentParams) (x : ℝ) : wPlusReal p (min x p.a1) = wPlusReal p x := by
  rcases le_total x p.a1 with hx | hx
  · simp [wPlusReal, hx]
  · rw [min_eq_right hx, eq_one_of_ge_a1 p hx, eq_one_of_ge_a1 p le_rfl]

/-- **Subgoal** (wPlusReal): monotonicity on `ℝ`. -/
theorem mono (p : TentParams) : Monotone (wPlusReal p) := by
  intro x y hxy
  rcases le_or_gt y p.a with hya | hya
  · rcases le_or_gt x p.a with hxa | hxa_gt
    · rw [eq_zero_of_le_a (p := p) (x := x) hxa, eq_zero_of_le_a (p := p) (x := y) hya]
    · linarith [hxy, hya, hxa_gt]
  · rcases le_or_gt x p.a with hxa | hxa
    · rw [eq_zero_of_le_a (p := p) (x := x) hxa]
      exact nonneg p y
    · rcases le_or_gt y p.a1 with hya1 | hya1
      · rcases le_or_gt x p.a1 with hxa1 | hxa1
        · rw [eq_log_of_mem_Ioo (p := p) (x := x) hxa hxa1, eq_log_of_mem_Ioo (p := p) (x := y) hya hya1]
          have hxpos : 0 < x := lt_trans p.ha hxa
          have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
          exact mul_le_mul_of_nonneg_left
            ((Real.log_le_log_iff (div_pos hxpos p.ha) (div_pos hypos p.ha)).2
              (div_le_div_of_nonneg_right hxy p.ha.le)) p.hb.le
        · exact absurd (hxy.trans hya1) (not_le.mpr hxa1)
      · rcases le_or_gt x p.a1 with hxa1 | hxa1
        · have := le_one p x
          simpa [eq_log_of_mem_Ioo (p := p) (x := x) hxa hxa1, eq_one_of_gt_a1 (p := p) (x := y) hya1] using this
        · rw [eq_one_of_gt_a1 (p := p) (x := x) hxa1, eq_one_of_gt_a1 (p := p) (x := y) hya1]

end wPlusReal

end GoubaultLarrecq21