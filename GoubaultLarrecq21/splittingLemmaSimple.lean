/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 6.1b): finite simple transport / splitting (Hall–max-flow). -/
theorem splitting_lemma_simple {D : Type*} [Dcpo D] {r s : ℕ}
    (α : Fin r → NNReal) (x : Fin r → D) (β : Fin s → NNReal) (y : Fin s → D)
    (hle : ∀ U : ScottOpen D,
      ∑ i : Fin r, (α i : ℝ≥0∞) * dirac (x i) U ≤ ∑ j : Fin s, (β j : ℝ≥0∞) * dirac (y j) U) :
    ∃ t : Fin r → Fin s → NNReal,
      (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
      (∀ i j, 0 < t i j → x i ≤ y j) := sorry

end GoubaultLarrecq21