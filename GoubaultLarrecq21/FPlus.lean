/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.FPlusReal

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace GoubaultLarrecq21

/-- Lifted cross-profile buffer `F_+` on `ℝ≥0∞ × ℝ≥0∞` (passs1 Layer 4.5). -/
noncomputable def FPlus (p : TentParams) (R t : ℝ≥0∞) : ℝ :=
  FPlusReal p (clamp p.a1 R) (clamp p.a1 t)

namespace FPlus

theorem bound (p : TentParams) (R t : ℝ≥0∞) : True := sorry

theorem cross_transport_comp (p : TentParams) : True := sorry

/-- **Subgoal** (FPlus): continuity on `ℝ≥0∞ × ℝ≥0∞`. -/
theorem continuous (p : TentParams) :
    Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ => FPlus p x.1 x.2) := by
  unfold FPlus
  have hR : Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ => clamp p.a1 x.1) :=
    (clamp.continuous p.a1).comp continuous_fst
  have ht : Continuous (fun x : ℝ≥0∞ × ℝ≥0∞ => clamp p.a1 x.2) :=
    (clamp.continuous p.a1).comp continuous_snd
  exact (FPlusReal.continuous p).comp (Continuous.prodMk hR ht)

theorem mono (p : TentParams) : True := sorry

end FPlus

end GoubaultLarrecq21