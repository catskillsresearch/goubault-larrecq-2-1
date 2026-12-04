/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

namespace GoubaultLarrecq21

/-! ## Core Domain-Theoretic Definitions -/

/-- **Definition** (dcpo, unpointed): a directed-complete partial order, without assuming a
least element. Every nonempty directed set has a least upper bound `dSup`. -/
class Dcpo (α : Type*) extends PartialOrder α where
  /-- Directed supremum of a nonempty directed set. -/
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  /-- `dSup s` is a least upper bound of `s`. -/
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

namespace Dcpo

/-- **Subgoal** (dcpo): each directed element is ≤ `dSup`. -/
theorem le_dSup {α : Type*} [Dcpo α] (s : Set α) (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {a : α} (ha : a ∈ s) : a ≤ dSup s hne hdir :=
  (isLUB_dSup s hne hdir).1 ha

/-- **Subgoal** (dcpo): `dSup` is ≤ every upper bound. -/
theorem dSup_le {α : Type*} [Dcpo α] (s : Set α) (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {u : α} (hu : ∀ a ∈ s, a ≤ u) :
    dSup s hne hdir ≤ u :=
  (isLUB_dSup s hne hdir).2 hu

end Dcpo

end GoubaultLarrecq21
