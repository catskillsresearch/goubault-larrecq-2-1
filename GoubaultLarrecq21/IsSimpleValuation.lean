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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def IsSimpleValuation {D : Type*} [Dcpo D] (μ : ContValuation D) : Prop :=
  ∃ (n : ℕ) (α : Fin n → NNReal) (x : Fin n → D),
    ∀ U : ScottOpen D, μ U = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) U

namespace IsSimpleValuation

theorem basis_interpolation {D : Type*} [ContinuousDcpo D]
    {σ μ : ContValuation D} (h : σ ≪ μ) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ σ ≪ ν ∧ ν ≤ μ := sorry

theorem total_lt_top {D : Type*} [Dcpo D]
    {μ : ContValuation D} (hμ : IsSimpleValuation μ) :
    μ (ScottOpen.univ D) < ⊤ := sorry

theorem wayBelow_basis {D : Type*} [ContinuousDcpo D] (μ : ContValuation D) :
    ∃ s : Set (ContValuation D),
      (∀ ν ∈ s, IsSimpleValuation ν ∧ ν ≪ μ) ∧
      DirectedOn (· ≤ ·) s ∧
      IsLUB s μ :=
  sorry

end IsSimpleValuation

end GoubaultLarrecq21
