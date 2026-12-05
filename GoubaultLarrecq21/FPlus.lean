/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.FPlusReal
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.wTentReal

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace GoubaultLarrecq21

/-- Lifted cross-profile buffer `F_+` on `ℝ≥0∞ × ℝ≥0∞` (passs1 Layer 4.5). -/
noncomputable def FPlus (p : TentParams) (R t : ℝ≥0∞) : ℝ :=
  FPlusReal p (clamp p.a1 R) (clamp p.a1 t)

namespace FPlus

/-- **Subgoal** (FPlus): monotonicity on `ℝ≥0∞` (passs1 `component4_FPlus_mono`). -/
theorem mono (p : TentParams) {R₁ R₂ t₁ t₂ : ℝ≥0∞}
    (hR : R₁ ≤ R₂) (ht : t₁ ≤ t₂) :
    FPlus p R₁ t₁ ≤ FPlus p R₂ t₂ := by
  unfold FPlus
  exact (FPlusReal.mono_left p (clamp.nonneg p.a1 R₁) (clamp.nonneg p.a1 t₁)
        (clamp.mono p.a1 hR)).trans
    (FPlusReal.mono_right p (clamp.nonneg p.a1 R₂) (clamp.nonneg p.a1 t₁)
        (clamp.mono p.a1 ht))

/-- **Subgoal** (FPlus): bounds on `ℝ≥0∞` (passs1 `component4_FPlus_bound`). -/
theorem bound (p : TentParams) (R t : ℝ≥0∞) :
    0 ≤ FPlus p R t ∧
    FPlus p R t ≤ p.b * (p.a1 - p.a) ∧
    ENNReal.ofReal (FPlus p R t) ≤ ENNReal.ofReal p.b * R := by
  refine ⟨?_, ?_, ?_⟩
  · unfold FPlus
    exact FPlusReal.nonneg p (clamp.nonneg p.a1 R) (clamp.nonneg p.a1 t)
  · unfold FPlus
    exact FPlusReal.le_cap p (clamp.nonneg p.a1 R) (clamp.nonneg p.a1 t)
  · unfold FPlus
    have hle := FPlusReal.le_b_mul_R p (clamp.nonneg p.a1 R) (clamp.nonneg p.a1 t)
    calc ENNReal.ofReal (FPlusReal p (clamp p.a1 R) (clamp p.a1 t))
        ≤ ENNReal.ofReal (p.b * clamp p.a1 R) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal p.b * ENNReal.ofReal (clamp p.a1 R) :=
          ENNReal.ofReal_mul (le_of_lt p.hb)
      _ ≤ ENNReal.ofReal p.b * R := by
          gcongr
          exact clamp.ofReal_le p.a1 R

/-- **Subgoal** (FPlus): cross-profile transport (passs1 `component4_cross_transport_comp`). -/
theorem cross_transport_comp (p : TentParams) {t q R : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hle : t + q ≤ R) :
    FPlus p (ENNReal.ofReal R) (ENNReal.ofReal (t + q)) -
      FPlus p (ENNReal.ofReal R) (ENNReal.ofReal t) ≥
      q * max (wTent p (ENNReal.ofReal R) - wTent p (ENNReal.ofReal (t + q))) 0 := by
  have htq : 0 ≤ t + q := add_nonneg ht hq
  have hR : 0 ≤ R := htq.trans hle
  have ha1 : 0 ≤ p.a1 := le_of_lt p.a1_pos
  have hK : 0 ≤ p.K := le_of_lt p.K_pos
  simp only [FPlus, wTent, clamp.ofReal ha1 hR, clamp.ofReal ha1 ht, clamp.ofReal ha1 htq,
    clamp.ofReal hK hR, clamp.ofReal hK htq]
  have hF : ∀ s : ℝ, FPlusReal p (min R p.a1) (min s p.a1) = FPlusReal p R s := by
    intro s
    simp only [FPlusReal, wPlusReal.min_a1]
    have hmin : min (min (min s p.a1) (min R p.a1)) p.a1 = min (min s R) p.a1 := by
      ac_rfl
    rw [hmin]
  have hW : ∀ x : ℝ, wTentReal p (min x p.K) = wTentReal p x := by
    intro x
    rcases le_total x p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, wTentReal.eq_zero_of_K_le p le_rfl, wTentReal.eq_zero_of_K_le p h]
  rw [hF (t + q), hF t, hW R, hW (t + q)]
  exact FPlusReal.cross_transport p ht hq hle

/-- **Subgoal** (FPlus): continuity on `ℝ≥0∞ × ℝ≥0∞`. -/
theorem continuous (p : TentParams) :
    Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ => FPlus p x.1 x.2) := by
  unfold FPlus
  have hR : Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ => clamp p.a1 x.1) :=
    (clamp.continuous p.a1).comp continuous_fst
  have ht : Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ => clamp p.a1 x.2) :=
    (clamp.continuous p.a1).comp continuous_snd
  exact (FPlusReal.continuous p).comp (Continuous.prodMk hR ht)

end FPlus

end GoubaultLarrecq21