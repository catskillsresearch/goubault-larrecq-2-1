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
public import GoubaultLarrecq21.telescopingInter

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): telescoping sum (passs1 `component3_telescoping`). -/
theorem component3_telescoping {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (W : Finset (Finset D))
    (hW_sub : W ⊆ P.R) (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W)
    (UW : ScottOpen D) (hUW : (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)))
    (hfin : μ UW < ⊤) :
    ∑ S ∈ W, (μ (P.A S) - μ (P.B S)) = μ UW := by
  have huniv (O : ScottOpen D) : (O.inter (ScottOpen.univ D)).carrier = O.carrier := by
    ext x; simp [ScottOpen.inter, ScottOpen.univ]
  have h1 := telescoping_inter P μ (ScottOpen.univ D) W.card W rfl hW_sub hW_up UW hUW
    (by simpa [μ.congr_carrier (huniv UW)] using hfin)
  rw [μ.congr_carrier (huniv UW)] at h1
  convert h1 using 2 with S
  congr 1 <;> exact μ.congr_carrier (huniv _).symm

end GoubaultLarrecq21