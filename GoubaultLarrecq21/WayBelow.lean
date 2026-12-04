/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo

@[expose] public section

namespace GoubaultLarrecq21

/-- The way-below relation `u ≪ x`. -/
def WayBelow {α : Type*} [Dcpo α] (u x : α) : Prop :=
  ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    x ≤ Dcpo.dSup s hne hdir → ∃ a ∈ s, u ≤ a

infix:50 " ≪ " => WayBelow

namespace WayBelow

/-- **Subgoal** (way-below ≪): `u ≪ x` implies `u ≤ x` (apply the definition to `{x}`). -/
theorem le {X : Type*} [Dcpo X] {u x : X} (h : u ≪ x) : u ≤ x := by
  have hne : ({x} : Set X).Nonempty := Set.singleton_nonempty x
  have hdir : DirectedOn (· ≤ ·) ({x} : Set X) := directedOn_singleton _
  have hx : x ≤ Dcpo.dSup ({x} : Set X) hne hdir :=
    Dcpo.le_dSup ({x} : Set X) hne hdir (Set.mem_singleton x)
  obtain ⟨a, ha, hua⟩ := h ({x} : Set X) hne hdir hx
  rwa [Set.mem_singleton_iff.mp ha] at hua

/-- **Subgoal** (way-below ≪): `x ≤ y` and `y ≪ z` imply `x ≪ z`. -/
theorem le_trans {X : Type*} [Dcpo X] {x y z : X} (hxy : x ≤ y) (hyz : y ≪ z) : x ≪ z := by
  intro s hne hdir hz
  obtain ⟨a, ha, hya⟩ := hyz s hne hdir hz
  exact ⟨a, ha, hxy.trans hya⟩

/-- **Subgoal** (way-below ≪): `x ≪ y` and `y ≤ z` imply `x ≪ z`. -/
theorem trans_le {X : Type*} [Dcpo X] {x y z : X} (hxy : x ≪ y) (hyz : y ≤ z) : x ≪ z := by
  intro s hne hdir hz
  exact hxy s hne hdir (hyz.trans hz)

end WayBelow

end GoubaultLarrecq21
