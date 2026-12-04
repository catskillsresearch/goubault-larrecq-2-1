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
public import GoubaultLarrecq21.profileRep

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

noncomputable def anchor {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (S : Finset D) (hS : S ∈ profileRange M f) : D :=
  sorry

namespace anchor

theorem cell_dom {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) {x : D}
    (hx : profile M f x = S) : f (f x) ≤ anchor M f S hS := sorry

theorem upper_dom {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) {y : D}
    (hy : S ⊆ profile M f y) : anchor M f S hS ≤ y := sorry

theorem mem_scottOpen_imp_A_sub {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) : True := sorry
theorem not_mem_scottOpen_imp_C_disjoint {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) : True := sorry

end anchor

end GoubaultLarrecq21
