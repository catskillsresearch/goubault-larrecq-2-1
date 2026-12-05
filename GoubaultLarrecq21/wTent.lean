/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.wTentReal

@[expose] public section

open scoped ENNReal BigOperators Topology

namespace GoubaultLarrecq21

/-- Lifted tent `w` on `ℝ≥0∞` (passs1 Layer 4.5). -/
noncomputable def wTent (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  wTentReal p (clamp p.K r)

namespace wTent

theorem nonneg (p : TentParams) (r : ℝ≥0∞) : 0 ≤ wTent p r := by
  unfold wTent
  exact wTentReal.nonneg p _

theorem le_one (p : TentParams) (r : ℝ≥0∞) : wTent p r ≤ 1 := by
  unfold wTent
  exact wTentReal.le_one p _

/-- **Subgoal** (wTent): continuity on `ℝ≥0∞`. -/
theorem continuous (p : TentParams) : Continuous (wTent p) :=
  (wTentReal.continuous p).comp (clamp.continuous p.K)

private theorem clamp_eq_toReal_of_le_ofReal_K0 (p : TentParams) {r : ℝ≥0∞}
    (h2 : r ≤ ENNReal.ofReal p.K0) : clamp p.K r = ENNReal.toReal r := by
  dsimp [clamp]
  have hK : ENNReal.ofReal p.K0 ≤ ENNReal.ofReal p.K :=
    ENNReal.ofReal_le_ofReal (le_of_lt (TentParams.K0_lt_K p))
  have hrK : r ≤ ENNReal.ofReal p.K := h2.trans hK
  rcases eq_top_or_lt_top r with htop | _
  · subst htop
    exact absurd (lt_of_le_of_lt h2 ENNReal.ofReal_lt_top) (lt_irrefl _)
  · rw [min_eq_left hrK]

/-- **Subgoal** (wTent): vanishes above the cutoff `K` on lifts. -/
theorem eq_zero_of_ofReal_K_le (p : TentParams) {r : ℝ≥0∞} (hr : ENNReal.ofReal p.K ≤ r) :
    wTent p r = 0 := by
  rcases eq_top_or_lt_top r with htop | hlt
  · rw [htop]
    unfold wTent clamp
    rw [min_top_left, ENNReal.toReal_ofReal (le_of_lt p.K_pos), wTentReal.eq_zero_of_K_le p le_rfl]
  · unfold wTent clamp
    have hmin : min r (ENNReal.ofReal p.K) = ENNReal.ofReal p.K := min_eq_right hr
    rw [hmin, ENNReal.toReal_ofReal (le_of_lt p.K_pos), wTentReal.eq_zero_of_K_le p le_rfl]

theorem eq_one_on_plateau (p : TentParams) {r : ℝ≥0∞}
    (h1 : ENNReal.ofReal p.a1 ≤ r) (h2 : r ≤ ENNReal.ofReal p.K0) : wTent p r = 1 := by
  have hlt : r < ⊤ := lt_of_le_of_lt h2 ENNReal.ofReal_lt_top
  have ha1 : p.a1 ≤ ENNReal.toReal r := by
    have := ENNReal.toReal_mono (ne_top_of_lt hlt) h1
    rwa [ENNReal.toReal_ofReal (le_of_lt p.a1_pos)] at this
  have hK0 : ENNReal.toReal r ≤ p.K0 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_ofReal (le_of_lt p.K0_pos)] at this
  unfold wTent
  rw [clamp_eq_toReal_of_le_ofReal_K0 p h2]
  exact wTentReal.eq_one_of_mem_plateau p ha1 hK0

end wTent

end GoubaultLarrecq21