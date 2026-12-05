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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

structure TentParams where
  b : ℝ
  a : ℝ
  K0 : ℝ
  hb : 0 < b
  ha : 0 < a
  hK0 : a * Real.exp (1 / b) ≤ K0

namespace TentParams

noncomputable def a1 (p : TentParams) : ℝ := p.a * Real.exp (1 / p.b)
noncomputable def K (p : TentParams) : ℝ := p.K0 * Real.exp (1 / p.b)

/-- **Subgoal** (TentParams): `a < a₁` since `a₁ = a · e^(1/b)`. -/
theorem a_lt_a1 (p : TentParams) : p.a < p.a1 := by
  dsimp [a1]
  refine (lt_mul_iff_one_lt_right p.ha).mpr ?_
  simpa using Real.one_lt_exp_iff.mpr (div_pos one_pos p.hb)
theorem a1_pos (p : TentParams) : 0 < p.a1 := lt_trans p.ha p.a_lt_a1
theorem K0_pos (p : TentParams) : 0 < p.K0 := lt_of_lt_of_le p.a1_pos p.hK0
theorem a_lt_K0 (p : TentParams) : p.a < p.K0 := lt_of_lt_of_le p.a_lt_a1 p.hK0
/-- **Subgoal** (TentParams): `K₀ < K` since `K = K₀ · e^(1/b)`. -/
theorem K0_lt_K (p : TentParams) : p.K0 < p.K := by
  dsimp [K]
  refine (lt_mul_iff_one_lt_right (K0_pos p)).mpr ?_
  simpa using Real.one_lt_exp_iff.mpr (div_pos one_pos p.hb)
theorem K_pos (p : TentParams) : 0 < p.K := lt_trans p.K0_pos p.K0_lt_K

end TentParams

end GoubaultLarrecq21
