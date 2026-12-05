/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams

@[expose] public section

open scoped BigOperators Topology

namespace GoubaultLarrecq21

/-- Self-taper buffer `ψ(x) = b · min((x - K₀)₊, K - K₀)` (passs1 Layer 4.2). -/
noncomputable def psiReal (p : TentParams) (x : ℝ) : ℝ :=
  p.b * min (max (x - p.K0) 0) (p.K - p.K0)

namespace psiReal

/-- **Subgoal** (psiReal): continuity on `ℝ` (passs1 `continuous_psiReal`). -/
theorem continuous (p : TentParams) : Continuous (psiReal p) := by
  unfold psiReal
  have hpos : Continuous (fun x => max (x - p.K0) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact continuous_const.mul (hpos.min continuous_const)

end psiReal

end GoubaultLarrecq21