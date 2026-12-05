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
    ENNReal.ofReal (FPlus p R t) ≤ ENNReal.ofReal p.b * R := sorry

/-- **Subgoal** (FPlus): cross-profile transport (passs1 `component4_cross_transport_comp`). -/
theorem cross_transport_comp (p : TentParams) {t q R : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hle : t + q ≤ R) :
    FPlus p (ENNReal.ofReal R) (ENNReal.ofReal (t + q)) -
      FPlus p (ENNReal.ofReal R) (ENNReal.ofReal t) ≥
      q * max (wTent p (ENNReal.ofReal R) - wTent p (ENNReal.ofReal (t + q))) 0 := sorry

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