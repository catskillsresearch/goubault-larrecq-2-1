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
public import GoubaultLarrecq21.splittingLemmaSimple

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 6.1c): finite chain of atom additions and upward moves between
finite simple valuations. -/
theorem component6_elementary_transport {D : Type*} [Dcpo D]
    {μ ν : ContValuation D} (hμ : IsSimpleValuation μ) (hν : IsSimpleValuation ν)
    (hle : μ ≤ ν) :
    ∃ (N : ℕ) (seq : Fin (N + 1) → ContValuation D),
      seq 0 = μ ∧ seq (Fin.last N) = ν ∧
      (∀ i, IsSimpleValuation (seq i)) ∧
      (∀ i : Fin N,
        (∃ (q : NNReal) (y : D),
          ∀ U, seq i.succ U = seq i.castSucc U + (q : ℝ≥0∞) * dirac y U) ∨
        (∃ (q : NNReal) (x y : D), x ≤ y ∧
          ∀ U, seq i.succ U + (q : ℝ≥0∞) * dirac x U =
               seq i.castSucc U + (q : ℝ≥0∞) * dirac y U)) := sorry

end GoubaultLarrecq21