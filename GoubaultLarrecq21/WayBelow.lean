/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.DirectedHelpers
public import GoubaultLarrecq21.ScottContinuous

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- The way-below relation `u ≪ x`. -/
def WayBelow {α : Type*} [Dcpo α] (u x : α) : Prop :=
  ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    x ≤ Dcpo.dSup s hne hdir → ∃ a ∈ s, u ≤ a

infix:50 " ≪ " => WayBelow

namespace WayBelow

theorem le {X : Type*} [Dcpo X] {u x : X} (h : u ≪ x) :
    u ≤ x := sorry

end WayBelow

end GoubaultLarrecq21
