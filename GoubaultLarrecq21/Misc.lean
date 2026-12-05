/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.WPlusReal

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21
/-- Re-export of the elementary log inequality (proved in `WPlusReal`). -/
theorem mul_log_div_le_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log (y / x) ≤ y - x :=
  WPlusReal.mul_log_div_le_sub hx hy

end GoubaultLarrecq21
