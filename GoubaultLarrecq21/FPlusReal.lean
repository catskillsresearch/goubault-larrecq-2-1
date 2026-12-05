/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wPlusReal
public import GoubaultLarrecq21.WPlusReal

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
  · push_neg at h
    simp [FPlusReal, min_eq_right (le_of_lt h)]

/-- **Subgoal** (FPlusReal): uniform cap bound (passs1 `FPlusReal_le_cap`). -/
theorem le_cap (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ p.b * (p.a1 - p.a) := sorry

/-- **Subgoal** (FPlusReal): linear-in-`R` bound (passs1 `FPlusReal_le_b_mul_R`). -/
theorem le_b_mul_R (p : TentParams) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    FPlusReal p R t ≤ p.b * R := sorry

end FPlusReal

end GoubaultLarrecq21