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

end WPlusReal

end GoubaultLarrecq21