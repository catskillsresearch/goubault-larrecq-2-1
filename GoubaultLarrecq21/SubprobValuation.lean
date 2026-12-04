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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Subprobability continuous valuations: `μ(U) ≤ 1` for every Scott-open `U`. -/
def SubprobValuation (D : Type*) [Dcpo D] :=
  { μ : ContValuation D // ∀ U : ScottOpen D, μ U ≤ 1 }

instance instDcpoSubprob (D : Type*) [Dcpo D] : Dcpo (SubprobValuation D) := sorry

instance instContinuousDcpoSubprob (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (SubprobValuation D) := sorry

end GoubaultLarrecq21
