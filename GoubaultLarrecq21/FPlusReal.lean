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

end FPlusReal

end GoubaultLarrecq21