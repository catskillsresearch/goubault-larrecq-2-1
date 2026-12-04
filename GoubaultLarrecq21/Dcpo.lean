/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-! ## Core Domain-Theoretic Definitions -/

/-- A directed-complete partial order (dcpo), without assuming a least element. -/
class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

end GoubaultLarrecq21
