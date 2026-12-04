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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- A continuous dcpo (domain). -/
class ContinuousDcpo (α : Type*) extends Dcpo α where
  wayBelow_nonempty : ∀ x : α, {u : α | u ≪ x}.Nonempty
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) {u : α | u ≪ x}
  wayBelow_dSup : ∀ x : α,
    Dcpo.dSup {u : α | u ≪ x} (wayBelow_nonempty x) (wayBelow_directed x) = x

namespace WayBelow

/-- Interpolation: `u ≪ x` implies there is `z` with `u ≪ z ≪ x`. -/
theorem interpolation {X : Type*} [ContinuousDcpo X] {u x : X} (h : u ≪ x) :
    ∃ z : X, u ≪ z ∧ z ≪ x := sorry

end WayBelow

end GoubaultLarrecq21
