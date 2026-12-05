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

/-- Closed-form antiderivative `W_+(x) = ∫_0^x w_+(s) ds` on `ℝ` (passs1 Layer 4.2). -/
noncomputable def WPlusReal (p : TentParams) (x : ℝ) : ℝ :=
  if x ≤ p.a then 0
  else if x ≤ p.a1 then p.b * (x * Real.log (x / p.a) - x + p.a)
  else x - p.b * (p.a1 - p.a)

namespace WPlusReal

/-- Elementary log inequality used for `W_+` convexity (passs1 Layer 4.3). -/
theorem mul_log_div_le_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (y / x) ≤ y - x := by
  have hxy : 0 < y / x := div_pos hy hx
  calc
    x * Real.log (y / x) ≤ x * (y / x - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hxy) hx.le
    _ = y - x := by field_simp

private theorem eq_of_mem_frontier_Iic {a x : ℝ} (hx : x ∈ frontier (Iic a)) : x = a :=
  mem_singleton_iff.1 (frontier_Iic_subset a hx)

private theorem antideriv_at_a1 (p : TentParams) :
    p.b * (p.a1 * Real.log (p.a1 / p.a) - p.a1 + p.a) = p.a1 - p.b * (p.a1 - p.a) :=
  calc
    p.b * (p.a1 * Real.log (p.a1 / p.a) - p.a1 + p.a)
        = p.a1 * (p.b * Real.log (p.a1 / p.a)) + p.b * (-p.a1 + p.a) := by ring
    _ = p.a1 - p.b * (p.a1 - p.a) := by rw [wPlusReal.b_mul_log_a1_a p]; ring

/-- Boundary identity at `a₁` (passs1 `WPlusReal_at_a1`). -/
theorem WPlusReal_at_a1 (p : TentParams) :
    WPlusReal p p.a1 = p.a1 - p.b * (p.a1 - p.a) := by
  dsimp [WPlusReal]
  have ha : ¬ p.a1 ≤ p.a := not_le.mpr (TentParams.a_lt_a1 p)
  simpa [ha, le_rfl, ite_false, ite_true] using antideriv_at_a1 p

private theorem antiderivOn (p : TentParams) : ContinuousOn
    (fun x : ℝ => p.b * (x * Real.log (x / p.a) - x + p.a)) (Ici p.a) := by
  have hdiv : ContinuousOn (fun x => x / p.a) (Ici p.a) :=
    (continuousOn_id.div_const p.a).mono (subset_univ (Ici p.a))
  have hlog : ContinuousOn (fun x => Real.log (x / p.a)) (Ici p.a) :=
    ContinuousOn.comp Real.continuousOn_log hdiv fun _ hx =>
      (div_pos (lt_of_lt_of_le p.ha hx) p.ha).ne'
  have hxlog : ContinuousOn (fun x => x * Real.log (x / p.a)) (Ici p.a) :=
    ContinuousOn.mul continuousOn_id hlog
  have hinner : ContinuousOn (fun x => x * Real.log (x / p.a) - x + p.a) (Ici p.a) :=
    ContinuousOn.add (ContinuousOn.sub hxlog continuousOn_id) continuousOn_const
  exact ContinuousOn.mul continuousOn_const hinner

/-- **Subgoal** (WPlusReal): continuity on `ℝ` (passs1 `continuous_WPlusReal`). -/
theorem continuous (p : TentParams) : Continuous (WPlusReal p) := by
  unfold WPlusReal
  let g0 (x : ℝ) : ℝ :=
    if x ≤ p.a then 0 else p.b * (x * Real.log (x / p.a) - x + p.a)
  have hAntOn : ContinuousOn (fun x => p.b * (x * Real.log (x / p.a) - x + p.a))
      (closure {x | ¬ x ≤ p.a}) := by
    have hset : {x | ¬ x ≤ p.a} = Ioi p.a := by ext x; simp [not_le]
    rw [show closure {x | ¬ x ≤ p.a} = Ici p.a from by rw [hset, closure_Ioi]]
    exact antiderivOn p
  have hg0 : Continuous g0 :=
    continuous_if
      (fun x hx => by
        have hx' := eq_of_mem_frontier_Iic (show x ∈ frontier (Iic p.a) from by simpa [Iic] using hx)
        subst hx'
        simp [g0, div_self p.ha.ne'])
      continuousOn_const hAntOn
  have heq :
      (fun x =>
        if x ≤ p.a then (0 : ℝ)
        else if x ≤ p.a1 then p.b * (x * Real.log (x / p.a) - x + p.a)
        else x - p.b * (p.a1 - p.a)) =
      fun x => if x ≤ p.a1 then g0 x else x - p.b * (p.a1 - p.a) := by
    funext x
    by_cases hxa1 : x ≤ p.a1
    · by_cases hxa : x ≤ p.a <;> simp [g0, hxa1, hxa]
    · have ha1lt : p.a1 < x := lt_of_not_ge hxa1
      by_cases hxa : x ≤ p.a
      · exact absurd hxa (not_le.mpr (lt_trans (TentParams.a_lt_a1 p) ha1lt))
      · simp [g0, hxa1, hxa, not_le.mp hxa1]
  rw [heq]
  have htail : Continuous fun x => x - p.b * (p.a1 - p.a) :=
    continuous_id.sub continuous_const
  refine continuous_if (fun x hx => ?_)
    (hg0.continuousOn.mono (subset_univ _))
    (htail.continuousOn.mono (subset_univ _))
  have hx' := eq_of_mem_frontier_Iic (show x ∈ frontier (Iic p.a1) from by simpa [Iic] using hx)
  subst hx'
  show g0 p.a1 = p.a1 - p.b * (p.a1 - p.a)
  simp only [g0, not_le.mpr (TentParams.a_lt_a1 p), le_rfl]
  exact antideriv_at_a1 p

theorem eq_zero_of_le_a (p : TentParams) {x : ℝ} (hx : x ≤ p.a) : WPlusReal p x = 0 := by
  dsimp [WPlusReal]
  simp [hx]

private lemma W_minus_w_mul (p : TentParams) {t : ℝ} (hta : p.a < t) (ht1 : t ≤ p.a1) :
    WPlusReal p t - wPlusReal p t * t = p.b * (p.a - t) := by
  dsimp [WPlusReal, wPlusReal]
  simp [not_le.mpr hta, ht1]
  ring

/-- **Subgoal** (WPlusReal): upper convexity bracket on `[0, a₁]` (passs1 Layer 4.3). -/
theorem convex_upper (p : TentParams) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p.a1) :
    WPlusReal p y - WPlusReal p x ≤ wPlusReal p y * (y - x) := by
  rcases le_or_gt x p.a with hxa | hxa
  · rcases le_or_gt y p.a with hya | hya
    · simp [eq_zero_of_le_a (p := p) (x := x) hxa, eq_zero_of_le_a (p := p) (x := y) hya,
        wPlusReal.eq_zero_of_le_a (p := p) (x := y) hya]
    · have hypos : p.a < y := hya
      rw [eq_zero_of_le_a (p := p) (x := x) hxa, sub_zero]
      rw [wPlusReal.eq_log_of_mem_Ioo (p := p) (x := y) hypos hy]
      dsimp [WPlusReal]
      simp [hxa, hya, hy, not_le.mpr hypos]
      have hkey : y * Real.log (y / p.a) - y + p.a ≤ Real.log (y / p.a) * (y - p.a) := by
        have h := mul_log_div_le_sub p.ha (lt_trans p.ha hypos)
        ring_nf at h ⊢
        linarith
      have hlen : y - p.a ≤ y - x := by linarith [hxa, hxy]
      have hlog_nonneg : 0 ≤ Real.log (y / p.a) :=
        Real.log_nonneg ((one_le_div p.ha).2 (le_of_lt hypos))
      have h1 : p.b * (y * Real.log (y / p.a) - y + p.a) ≤
          p.b * (Real.log (y / p.a) * (y - p.a)) :=
        mul_le_mul_of_nonneg_left hkey p.hb.le
      have h2 : p.b * (Real.log (y / p.a) * (y - p.a)) ≤
          p.b * Real.log (y / p.a) * (y - x) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hlen (mul_nonneg p.hb.le hlog_nonneg)
      exact h1.trans h2
  · have hxpos : p.a < x := hxa
    have hypos : p.a < y := by linarith [hxpos, hxy]
    have hx1 : x ≤ p.a1 := hxy.trans hy
    dsimp [WPlusReal, wPlusReal]
    simp [not_le.mpr hxa, hx1, hy, not_le.mpr hypos, le_rfl]
    have hxpos' : 0 < x := lt_trans p.ha hxpos
    have hypos' : 0 < y := by linarith [hxpos', hxy]
    have hmono : x * (Real.log (y / p.a) - Real.log (x / p.a)) ≤ y - x := by
      convert mul_log_div_le_sub hxpos' hypos' using 1
      rw [Real.log_div hypos'.ne' p.ha.ne', Real.log_div hxpos'.ne' p.ha.ne', Real.log_div hypos'.ne' hxpos'.ne']
      ring
    have hkey :
        y * Real.log (y / p.a) - x * Real.log (x / p.a) - (y - x) ≤
          Real.log (y / p.a) * (y - x) := by
      rcases eq_or_lt_of_le hxy with hxyrfl | _
      · subst hxyrfl; simp [sub_self, mul_zero]
      · linarith [hmono]
    have hbound :=
      mul_le_mul_of_nonneg_left hkey p.hb.le
    ring_nf at hbound ⊢
    linarith

end WPlusReal

end GoubaultLarrecq21