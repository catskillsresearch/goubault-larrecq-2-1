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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

noncomputable def profile {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x : D) : Finset D :=
  sorry

namespace profile

theorem mem_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x m : D) :
    m ∈ profile M f x ↔ m ∈ M ∧ ¬ f x ≤ m := sorry

theorem not_mem_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    {m : D} (hm : m ∈ M) (x : D) :
    m ∉ profile M f x ↔ f x ≤ m := sorry

theorem subset_sep {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x : D) :
    profile M f x ⊆ M := sorry

theorem mono {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (hmono : Monotone f) :
    Monotone (profile M f) := sorry

theorem exists_mem_of_dSup {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {s : Set D} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    {m : D} (hm : m ∈ profile M f (Dcpo.dSup s hne hdir)) :
    ∃ d ∈ s, m ∈ profile M f d := sorry

theorem attains_dSup {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {s : Set D} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ∃ d ∈ s, profile M f d = profile M f (Dcpo.dSup s hne hdir) := sorry

end profile

end GoubaultLarrecq21
