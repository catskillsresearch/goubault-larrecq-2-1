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
public import GoubaultLarrecq21.diffVal
public import GoubaultLarrecq21.profile

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

noncomputable def profileRange {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) :
    Finset (Finset D) :=
  sorry

namespace profileRange

theorem mem_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (S : Finset D) :
    S ∈ profileRange M f ↔ ∃ x : D, profile M f x = S := sorry

end profileRange

end GoubaultLarrecq21
