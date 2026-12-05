/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.ContValuation

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def SubprobSet (D : Type*) [Dcpo D] : Set (ContValuation D) :=
  { μ | ∀ U : ScottOpen D, μ U ≤ 1 }

namespace SubprobSet

theorem isLowerSet (D : Type*) [Dcpo D] :
    IsLowerSet (SubprobSet D) := by
  intro μ ν hle hν U
  exact (hle U).trans (hν U)


end SubprobSet

end GoubaultLarrecq21
