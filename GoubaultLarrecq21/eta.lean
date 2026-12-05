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
public import GoubaultLarrecq21.psiBuf

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Damping parameter `η = |R|² · b` (passs1 Layer 5.2). -/
def eta {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) : ℝ :=
  (P.R.card : ℝ) ^ 2 * p.b

namespace eta

/-- **Subgoal** (eta): nonnegativity (passs1 `eta_nonneg`). -/
theorem nonneg {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams) :
    0 ≤ eta P p :=
  mul_nonneg (sq_nonneg _) (le_of_lt p.hb)

/-- **Subgoal** (eta): positivity when `R` is nonempty (passs1 `eta_pos_of_nonempty`). -/
theorem pos_of_nonempty {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hne : P.R.Nonempty) : 0 < eta P p := by
  unfold eta
  have hcard : (0 : ℝ) < (P.R.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact mul_pos (sq_pos_of_pos hcard) p.hb

/-- **Subgoal** (eta): `1 - η > 0` when `η < 1/2` (passs1 `one_sub_eta_pos`). -/
theorem one_sub_pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) : 0 < 1 - eta P p := by linarith

/-- **Subgoal** (eta): `1 - η² > 0` when `η < 1/2` (passs1 `one_sub_eta_sq_pos`). -/
theorem one_sub_sq_pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) : 0 < 1 - (eta P p) ^ 2 := by
  have h0 : 0 ≤ eta P p := nonneg P p
  nlinarith

end eta

end GoubaultLarrecq21