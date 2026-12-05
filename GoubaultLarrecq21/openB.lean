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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- `B_S = {x | S ⊂ k x}` as a Scott-open subset of `D`. -/
noncomputable def openB {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) : ScottOpen D :=
  preimageUpperScottOpen M f hf {T : Finset D | S ⊂ T}
    (fun _ _ hab hSa => lt_of_lt_of_le hSa hab)

namespace openB

/-- **Subgoal** (openB): strict cells sit inside the corresponding `A` set. -/
theorem subset_A {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) :
    (openB M f hf S : Set D) ⊆ (openA M f hf S : Set D) := by
  intro x hx
  change x ∈ (openB M f hf S).carrier at hx
  change x ∈ (openA M f hf S).carrier
  dsimp [openB, openA, preimageUpperScottOpen, ScottOpen.carrier] at hx ⊢
  simpa [Set.mem_preimage] using le_of_lt (by simpa [Set.mem_preimage] using hx)

end openB

end GoubaultLarrecq21