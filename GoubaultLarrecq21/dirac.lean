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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Dirac valuation `δ_x`. -/
noncomputable def dirac {D : Type*} [Dcpo D] (x : D) : ContValuation D := sorry

namespace dirac

theorem is_valuation {D : Type*} [Dcpo D] (x : D) :
    ∃ δ : ContValuation D,
      ∀ U : ScottOpen D,
        (x ∈ U.carrier → δ U = 1) ∧ (x ∉ U.carrier → δ U = 0) :=
  sorry

theorem apply {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    (x ∈ U.carrier → dirac x U = 1) ∧ (x ∉ U.carrier → dirac x U = 0) :=
  sorry

end dirac

end GoubaultLarrecq21
