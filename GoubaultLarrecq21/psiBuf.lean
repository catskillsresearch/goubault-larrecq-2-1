/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.DirectedHelpers
public import GoubaultLarrecq21.ScottContinuous
public import GoubaultLarrecq21.WayBelow
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.IsFinitelySeparated
public import GoubaultLarrecq21.IsFSDomain
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.SubprobSet
public import GoubaultLarrecq21.SubprobValuation
public import GoubaultLarrecq21.ProbValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.diffVal
public import GoubaultLarrecq21.profile
public import GoubaultLarrecq21.profileRange
public import GoubaultLarrecq21.preimageUpperScottOpen
public import GoubaultLarrecq21.openA
public import GoubaultLarrecq21.openB
public import GoubaultLarrecq21.cellC
public import GoubaultLarrecq21.profileRep
public import GoubaultLarrecq21.anchor
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.wPlusReal
public import GoubaultLarrecq21.wTentReal
public import GoubaultLarrecq21.WPlusReal
public import GoubaultLarrecq21.FPlusReal
public import GoubaultLarrecq21.psiReal
public import GoubaultLarrecq21.wPlus
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Lifted self-taper buffer `ψ` on `ℝ≥0∞` (passs1 Layer 4.5). -/
noncomputable def psiBuf (p : TentParams) (r : ℝ≥0∞) : ℝ :=
  psiReal p (clamp p.K r)

namespace psiBuf

/-- **Subgoal** (psiBuf): bounds on `ℝ≥0∞` (passs1 `component4_psi_bound`). -/
theorem bound (p : TentParams) (r : ℝ≥0∞) :
    0 ≤ psiBuf p r ∧
    psiBuf p r ≤ p.b * (p.K - p.K0) ∧
    ENNReal.ofReal (psiBuf p r) ≤ ENNReal.ofReal p.b * r := by
  refine ⟨psiReal.nonneg p _, psiReal.le_cap p _, ?_⟩
  have hle := psiReal.le_b_mul p (clamp.nonneg p.K r)
  calc ENNReal.ofReal (psiBuf p r)
      ≤ ENNReal.ofReal (p.b * clamp p.K r) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal p.b * ENNReal.ofReal (clamp p.K r) :=
        ENNReal.ofReal_mul (le_of_lt p.hb)
    _ ≤ ENNReal.ofReal p.b * r := by
      gcongr
      exact clamp.ofReal_le p.K r

/-- **Subgoal** (psiBuf): self-taper on finite inputs (passs1 `component4_self_taper_comp`). -/
theorem self_taper_comp (p : TentParams) {r r' : ℝ} (hr : 0 ≤ r) (hle : r ≤ r') :
    psiBuf p (ENNReal.ofReal r') - psiBuf p (ENNReal.ofReal r) ≥
      r * max (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) 0 := by
  have hr' : 0 ≤ r' := hr.trans hle
  have hK : 0 ≤ p.K := le_of_lt p.K_pos
  simp only [psiBuf, wTent, clamp.ofReal hK hr, clamp.ofReal hK hr']
  have h1 : psiReal p (min r' p.K) = psiReal p r' := by
    rcases le_total r' p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, psiReal.eq_cap_of_K_le p le_rfl, psiReal.eq_cap_of_K_le p h]
  have h2 : psiReal p (min r p.K) = psiReal p r := by
    rcases le_total r p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, psiReal.eq_cap_of_K_le p le_rfl, psiReal.eq_cap_of_K_le p h]
  have h3 : wTentReal p (min r p.K) = wTentReal p r := by
    rcases le_total r p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, wTentReal.eq_zero_of_K_le p le_rfl, wTentReal.eq_zero_of_K_le p h]
  have h4 : wTentReal p (min r' p.K) = wTentReal p r' := by
    rcases le_total r' p.K with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, wTentReal.eq_zero_of_K_le p le_rfl, wTentReal.eq_zero_of_K_le p h]
  rw [h1, h2, h3, h4]
  exact psiReal.self_taper p hr hle

/-- **Subgoal** (psiBuf): continuity on `ℝ≥0∞` (passs1 `component4_psi_continuous`). -/
theorem continuous (p : TentParams) : Continuous (psiBuf p) :=
  (psiReal.continuous p).comp (clamp.continuous p.K)

/-- **Subgoal** (psiBuf): monotonicity on `ℝ≥0∞` (passs1 `component4_psi_mono`). -/
theorem mono (p : TentParams) : Monotone (psiBuf p) :=
  (psiReal.mono p).comp (clamp.mono p.K)

end psiBuf

namespace TentParams

/-- **Subgoal** (TentParams): vanishing below `a` on lifts (passs1 `component4_zero_le_a`). -/
theorem zero_le_a_vanishes (p : TentParams) {r : ℝ≥0∞} (t : ℝ≥0∞) (hr : r ≤ ENNReal.ofReal p.a) :
    wTent p r = 0 ∧ psiBuf p r = 0 ∧ FPlus p r t = 0 := by
  have ha : 0 ≤ p.a := le_of_lt p.ha
  have hcK := clamp.le_of_le_ofReal (le_of_lt p.K_pos) ha hr
  have hca1 := clamp.le_of_le_ofReal (le_of_lt p.a1_pos) ha hr
  refine ⟨?_, ?_, ?_⟩
  · unfold wTent; exact wTentReal.eq_zero_of_le_a p hcK
  · unfold psiBuf; exact psiReal.eq_zero_of_le_K0 p (hcK.trans (le_of_lt (TentParams.a_lt_K0 p)))
  · unfold FPlus
    exact FPlusReal.eq_zero_of_le_a p (clamp.nonneg _ r) (clamp.nonneg _ t) hca1

end TentParams

end GoubaultLarrecq21