/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.psiBuf

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 6): single-cell self-taper compensation (passs1 `cell_self_taper_le`). -/
theorem cell_self_taper_le (p : TentParams) {r r' m d : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ r') (hm0 : 0 ≤ m) (hd0 : 0 ≤ d) (hm : m ≤ r * d) :
    wTent p (ENNReal.ofReal r) * m + psiBuf p (ENNReal.ofReal r) * d ≤
      wTent p (ENNReal.ofReal r') * m + psiBuf p (ENNReal.ofReal r') * d := by
  have hcomp := psiBuf.self_taper_comp p hr hle
  by_cases hw : wTent p (ENNReal.ofReal r) ≤ wTent p (ENNReal.ofReal r')
  · have h1 : wTent p (ENNReal.ofReal r) * m ≤ wTent p (ENNReal.ofReal r') * m :=
      mul_le_mul_of_nonneg_right hw hm0
    have h2 : psiBuf p (ENNReal.ofReal r) * d ≤ psiBuf p (ENNReal.ofReal r') * d :=
      mul_le_mul_of_nonneg_right (psiBuf.mono p (ENNReal.ofReal_le_ofReal hle)) hd0
    linarith
  · push Not at hw
    have hmax : max (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) 0 =
        wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r') :=
      max_eq_left (sub_nonneg.mpr (le_of_lt hw))
    rw [hmax] at hcomp
    have h1 : (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) * m ≤
        (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r')) * (r * d) :=
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (le_of_lt hw))
    have h2 : (r * (wTent p (ENNReal.ofReal r) - wTent p (ENNReal.ofReal r'))) * d ≤
        (psiBuf p (ENNReal.ofReal r') - psiBuf p (ENNReal.ofReal r)) * d :=
      mul_le_mul_of_nonneg_right hcomp hd0
    linarith

end GoubaultLarrecq21