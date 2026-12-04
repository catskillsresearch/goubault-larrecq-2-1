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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def ProbValuation (D : Type*) [Dcpo D] : Type _ :=
  { μ : ContValuation D // ∀ U : ScottOpen D, U.carrier = Set.univ → μ U = 1 }

instance instDcpoProb (D : Type*) [Dcpo D] : Dcpo (ProbValuation D) := sorry

end GoubaultLarrecq21
