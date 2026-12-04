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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Difference valuation `μ(A ∩ ·) - μ(B ∩ ·)` for `B ⊆ A` with finite mass. -/
noncomputable def diffVal {D : Type*} [Dcpo D] (μ : ContValuation D)
    (A B : ScottOpen D) : ContValuation D :=
  sorry

namespace diffVal

theorem strict {D : Type*} [Dcpo D] (μ : ContValuation D) (A B : ScottOpen D) :
    True := sorry
theorem mono {D : Type*} [Dcpo D] (μ : ContValuation D) (A B : ScottOpen D) :
    True := sorry
theorem modular {D : Type*} [Dcpo D] (μ : ContValuation D) (A B : ScottOpen D) :
    True := sorry
theorem scott {D : Type*} [Dcpo D] (μ : ContValuation D) (A B : ScottOpen D) :
    True := sorry
theorem telescoping_inter {D : Type*} [Dcpo D] (μ : ContValuation D) (A B : ScottOpen D) :
    True := sorry

end diffVal

end GoubaultLarrecq21
