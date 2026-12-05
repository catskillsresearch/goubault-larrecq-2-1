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
public import GoubaultLarrecq21.profileRange
public import GoubaultLarrecq21.preimageUpperScottOpen
public import GoubaultLarrecq21.openA
public import GoubaultLarrecq21.openB
public import GoubaultLarrecq21.cellC

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Chosen representative `x_S ∈ C_S` for each realized profile `S ∈ R`. -/
noncomputable def profileRep {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (S : Finset D) (hS : S ∈ profileRange M f) : D :=
  Classical.choose ((profileRange.mem_iff M f S).mp hS)

namespace profileRep

/-- **Subgoal** (profileRep): the representative realizes the profile `S`. -/
theorem spec {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (S : Finset D) (hS : S ∈ profileRange M f) :
    profile M f (profileRep M f S hS) = S :=
  Classical.choose_spec ((profileRange.mem_iff M f S).mp hS)

end profileRep

end GoubaultLarrecq21
