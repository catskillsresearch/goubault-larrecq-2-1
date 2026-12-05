/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wTentReal
public import GoubaultLarrecq21.WPlusReal

@[expose] public section

open scoped BigOperators Topology

namespace GoubaultLarrecq21

/-- Self-taper buffer `ψ(x) = b · min((x - K₀)₊, K - K₀)` (passs1 Layer 4.2). -/
noncomputable def psiReal (p : TentParams) (x : ℝ) : ℝ :=
  p.b * min (max (x - p.K0) 0) (p.K - p.K0)

namespace psiReal

theorem nonneg (p : TentParams) (x : ℝ) : 0 ≤ psiReal p x := by
  unfold psiReal
  have hinner : 0 ≤ min (max (x - p.K0) 0) (p.K - p.K0) := by
    refine le_min (le_max_right _ _) ?_
    linarith [TentParams.K0_lt_K p]
  exact mul_nonneg p.hb.le hinner

theorem eq_zero_of_le_K0 (p : TentParams) {x : ℝ} (hx : x ≤ p.K0) : psiReal p x = 0 := by
  unfold psiReal
  have hKdiff : 0 ≤ p.K - p.K0 := sub_nonneg.mpr (le_of_lt (TentParams.K0_lt_K p))
  rw [max_eq_right (sub_nonpos.mpr hx), show min 0 (p.K - p.K0) = 0 from min_eq_left hKdiff, mul_zero]

theorem eq_cap_of_K_le (p : TentParams) {x : ℝ} (hx : p.K ≤ x) : psiReal p x = p.b * (p.K - p.K0) := by
  unfold psiReal
  have hx' : p.K - p.K0 ≤ x - p.K0 := by linarith [TentParams.K0_lt_K p, hx]
  have hxnonneg : 0 ≤ x - p.K0 := by linarith [TentParams.K0_lt_K p, hx]
  calc p.b * min (max (x - p.K0) 0) (p.K - p.K0)
      = p.b * min (x - p.K0) (p.K - p.K0) := by simp [max_eq_left hxnonneg]
    _ = p.b * (p.K - p.K0) := by rw [min_eq_right hx']

theorem eq_of_Icc (p : TentParams) {x : ℝ} (h1 : p.K0 ≤ x) (h2 : x ≤ p.K) :
    psiReal p x = p.b * (x - p.K0) := by
  unfold psiReal
  have hnonneg : 0 ≤ x - p.K0 := sub_nonneg.mpr h1
  have hbound : x - p.K0 ≤ p.K - p.K0 := sub_le_sub_right h2 p.K0
  calc p.b * min (max (x - p.K0) 0) (p.K - p.K0)
      = p.b * min (x - p.K0) (p.K - p.K0) := by simp [max_eq_left hnonneg]
    _ = p.b * (x - p.K0) := by rw [min_eq_left hbound]

theorem le_cap (p : TentParams) (x : ℝ) : psiReal p x ≤ p.b * (p.K - p.K0) := by
  unfold psiReal
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) p.hb.le

theorem le_b_mul (p : TentParams) {x : ℝ} (hx : 0 ≤ x) :
    psiReal p x ≤ p.b * x := by
  rcases le_total x p.K0 with hxK0 | hK0le
  · simpa [eq_zero_of_le_K0 p hxK0] using mul_nonneg p.hb.le hx
  · rcases le_total x p.K with hxK | hKle
    · have hcap : x - p.K0 ≤ p.K - p.K0 := by linarith [TentParams.K0_lt_K p, hxK]
      have hle : p.b * (x - p.K0) ≤ p.b * x := by nlinarith [p.hb.le, hx, TentParams.K0_pos p, hcap]
      simpa [eq_of_Icc p hK0le hxK] using hle
    · have hcap : p.K - p.K0 ≤ x := by linarith [hKle, TentParams.K0_pos p]
      have hle : p.b * (p.K - p.K0) ≤ p.b * x :=
        mul_le_mul_of_nonneg_left hcap p.hb.le
      simpa [eq_cap_of_K_le p hKle] using hle

theorem mono (p : TentParams) : Monotone (psiReal p) := by
  intro x y hxy
  unfold psiReal
  have hmax : max (x - p.K0) 0 ≤ max (y - p.K0) 0 :=
    max_le_max (sub_le_sub_right hxy p.K0) le_rfl
  exact mul_le_mul_of_nonneg_left (min_le_min hmax le_rfl) p.hb.le

/-- **Subgoal** (psiReal): continuity on `ℝ` (passs1 `continuous_psiReal`). -/
theorem continuous (p : TentParams) : Continuous (psiReal p) := by
  unfold psiReal
  have hpos : Continuous (fun x => max (x - p.K0) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact continuous_const.mul (hpos.min continuous_const)

/-- **Subgoal** (psiReal): self-taper on `ℝ` (passs1 `psiReal_self_taper`). -/
theorem self_taper (p : TentParams) {r r' : ℝ} (hr : 0 ≤ r) (hle : r ≤ r') :
    psiReal p r' - psiReal p r ≥ r * max (wTentReal p r - wTentReal p r') 0 := by
  by_cases hdrop : wTentReal p r ≤ wTentReal p r'
  · rw [max_eq_right (sub_nonpos.mpr hdrop), mul_zero]
    exact sub_nonneg.mpr (mono p hle)
  · push_neg at hdrop
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hdrop))]
    have hr_lt_K : r < p.K := by
      by_contra h
      push_neg at h
      have h1 : wTentReal p r = 0 := wTentReal.eq_zero_of_K_le p h
      linarith [wTentReal.nonneg p r']
    have hK0_lt_r' : p.K0 < r' := by
      by_contra h
      push_neg at h
      have h1 := wTentReal.mono_on_Iic_K0 p h hle
      linarith
    set s₁ := max r p.K0
    set s₂ := min r' p.K
    have hs₁_K0 : p.K0 ≤ s₁ := le_max_right _ _
    have hs₁_K : s₁ ≤ p.K := max_le (le_of_lt hr_lt_K) (le_of_lt (TentParams.K0_lt_K p))
    have hs₂_K0 : p.K0 ≤ s₂ := le_min (le_of_lt hK0_lt_r') (le_of_lt (TentParams.K0_lt_K p))
    have hs₂_K : s₂ ≤ p.K := min_le_right _ _
    have hs₁_le_s₂ : s₁ ≤ s₂ := max_le (le_min hle (le_of_lt hr_lt_K)) hs₂_K0
    have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (TentParams.K0_pos p) hs₁_K0
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le (TentParams.K0_pos p) hs₂_K0
    have hpsi_diff : psiReal p r' - psiReal p r = p.b * (s₂ - s₁) := by
      have hpsi_r : psiReal p r = p.b * (s₁ - p.K0) := by
        rcases le_total r p.K0 with h1 | h1
        · have hs1 : s₁ = p.K0 := max_eq_right h1
          rw [show s₁ - p.K0 = 0 by rw [hs1, sub_self]]
          simpa [hs1] using eq_zero_of_le_K0 p h1
        · have hs1 : s₁ = r := max_eq_left h1
          rw [hs1, eq_of_Icc p h1 (le_of_lt hr_lt_K)]
      have hpsi_r' : psiReal p r' = p.b * (s₂ - p.K0) := by
        rcases le_total r' p.K with h1 | h1
        · have hs2 : s₂ = r' := min_eq_left h1
          rw [hs2, eq_of_Icc p (le_of_lt hK0_lt_r') h1]
        · have hs2 : s₂ = p.K := min_eq_right h1
          rw [hs2, eq_cap_of_K_le p h1]
      rw [hpsi_r', hpsi_r]; ring
    have hw_diff : wTentReal p r - wTentReal p r' ≤ p.b * Real.log (s₂ / s₁) := by
      have hw_r : wTentReal p r ≤ p.b * Real.log (p.K / s₁) := by
        rcases le_total r p.K0 with h1 | h1
        · have hs1 : s₁ = p.K0 := max_eq_right h1
          rw [hs1]
          calc wTentReal p r ≤ wPlusReal p r := wTentReal.le_wPlus p r
            _ ≤ 1 := wPlusReal.le_one p r
            _ = p.b * Real.log (p.K / p.K0) := (wTentReal.b_mul_log_K_K0 p).symm
        · rw [show s₁ = r from max_eq_left h1, wTentReal.eq_log_on_Icc p h1 (le_of_lt hr_lt_K)]
      have hw_r' : wTentReal p r' = p.b * Real.log (p.K / s₂) := by
        rcases le_total r' p.K with h1 | h1
        · rw [show s₂ = r' from min_eq_left h1, wTentReal.eq_log_on_Icc p (le_of_lt hK0_lt_r') h1]
        · rw [show s₂ = p.K from min_eq_right h1, div_self (ne_of_gt p.K_pos), Real.log_one, mul_zero,
            wTentReal.eq_zero_of_K_le p h1]
      have hlog : Real.log (p.K / s₁) - Real.log (p.K / s₂) = Real.log (s₂ / s₁) := by
        rw [← Real.log_div (ne_of_gt (div_pos p.K_pos hs₁_pos))
            (ne_of_gt (div_pos p.K_pos hs₂_pos))]
        field_simp [ne_of_gt p.K_pos, ne_of_gt hs₁_pos, ne_of_gt hs₂_pos]
      rw [hw_r', ← hlog, mul_sub]; linarith
    have hlog_nonneg : 0 ≤ Real.log (s₂ / s₁) :=
      Real.log_nonneg ((one_le_div hs₁_pos).mpr hs₁_le_s₂)
    have hmaster := WPlusReal.mul_log_div_le_sub hs₁_pos hs₂_pos
    have hstep1 : r * (wTentReal p r - wTentReal p r') ≤ r * (p.b * Real.log (s₂ / s₁)) :=
      mul_le_mul_of_nonneg_left hw_diff hr
    have hstep2 : r * (p.b * Real.log (s₂ / s₁)) ≤ s₁ * (p.b * Real.log (s₂ / s₁)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (le_of_lt p.hb) hlog_nonneg)
    have hstep3 : s₁ * (p.b * Real.log (s₂ / s₁)) ≤ p.b * (s₂ - s₁) := by
      have := mul_le_mul_of_nonneg_left hmaster (le_of_lt p.hb)
      linarith
    rw [hpsi_diff]
    exact hstep1.trans (hstep2.trans hstep3)

end psiReal

end GoubaultLarrecq21