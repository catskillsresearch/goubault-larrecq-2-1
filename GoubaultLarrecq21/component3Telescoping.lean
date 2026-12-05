/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.ProfileData

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): telescoping sum (passs1 `component3_telescoping`). -/
theorem component3_telescoping {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (W : Finset (Finset D))
    (hW_sub : W ⊆ P.R) (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W)
    (UW : ScottOpen D) (hUW : (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)))
    (hfin : μ UW < ⊤) :
    ∑ S ∈ W, (μ (P.A S) - μ (P.B S)) = μ UW := sorry

end GoubaultLarrecq21