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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def IsFSDomain (α : Type*) [Dcpo α] : Prop :=
  ∃ (F : Set (α → α)),
    F.Nonempty ∧
    DirectedOn (· ≤ ·) F ∧
    (∀ f ∈ F, IsFinitelySeparated f) ∧
    ∀ x : α, IsLUB ((fun f : α → α => f x) '' F) x

namespace IsFSDomain

/-- Every FS-domain is a continuous dcpo. -/
noncomputable def implies_continuous {D : Type*} [Dcpo D] (_hFS : IsFSDomain D) :
    ContinuousDcpo D :=
  sorry

lemma closed_under_retract {X Y : Type*} [Dcpo X] [Dcpo Y]
    (hFS : IsFSDomain X) (i : Y → X) (r : X → Y)
    (hi : ScottContinuous i) (hr : ScottContinuous r) (hri : ∀ y, r (i y) = y) :
    IsFSDomain Y := sorry

theorem subdcpo_of_isLowerSet {X : Type*} [Dcpo X] (hFS : IsFSDomain X)
    (Y : Set X) [Dcpo {x // x ∈ Y}]
    (hLower : IsLowerSet Y)
    (hClosed : ∀ (s : Set X) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      s ⊆ Y → Dcpo.dSup s hne hdir ∈ Y) :
    IsFSDomain {x // x ∈ Y} := sorry

end IsFSDomain

end GoubaultLarrecq21
