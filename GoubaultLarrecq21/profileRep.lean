/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.profileRange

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
