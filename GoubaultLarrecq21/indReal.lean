/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen

@[expose] public section

namespace GoubaultLarrecq21

/-- Real-valued indicator `1_{x ∈ U}` (passs1 Layer 6.2). -/
noncomputable def indReal {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) : ℝ := by
  classical
  exact if x ∈ (U : Set D) then 1 else 0

namespace indReal

end indReal

end GoubaultLarrecq21