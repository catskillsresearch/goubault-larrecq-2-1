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
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.gridMesh

@[expose] public section

open scoped ENNReal BigOperators
open Finset Classical

namespace GoubaultLarrecq21

/-- Valuation from a grid assignment on profile separators (Component 5.4). -/
noncomputable def gridVal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (δ : ℝ) (N : ℕ) (g : {S // S ∈ P.R} → Fin (N + 1)) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    ContValuation.smul (ENNReal.ofReal ((g S : ℝ) * δ)) (dirac (P.h S.1 S.2))

namespace gridVal

/-- **Subgoal** (Component 5.4b): evaluate `gridVal` by restricting to positive active terms. -/
theorem apply_eq_sum_Jplus {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (a : ℝ) (δ : ℝ) (N : ℕ) (g : {S // S ∈ P.R} → Fin (N + 1)) (μ : ContValuation D)
    (hzero : ∀ S : {S // S ∈ P.R}, μ (P.A S.1) ≤ ENNReal.ofReal a → (g S : ℝ) * δ = 0)
    (U : ScottOpen D) :
    gridVal P δ N g U =
      ∑ S ∈ P.R.attach.filter
          (fun S => P.h S.1 S.2 ∈ U.carrier ∧ ENNReal.ofReal a < μ (P.A S.1)),
        ENNReal.ofReal ((g S : ℝ) * δ) := by
  simp only [gridVal, ContValuation.finsetSum_apply, ContValuation.smul]
  have hterm (S : {S // S ∈ P.R}) :
      ENNReal.ofReal ((g S : ℝ) * δ) * dirac (P.h S.1 S.2) U =
        if P.h S.1 S.2 ∈ U.carrier ∧ ENNReal.ofReal a < μ (P.A S.1) then
          ENNReal.ofReal ((g S : ℝ) * δ)
        else 0 := by
    by_cases hU : P.h S.1 S.2 ∈ U.carrier
    · by_cases hpos : ENNReal.ofReal a < μ (P.A S.1)
      · simp [dirac, hU, hpos]
      · have hz : (g S : ℝ) * δ = 0 := hzero S (not_lt.mp hpos)
        simp [dirac, hU, hpos, hz]
    · simp [dirac, hU]
  simp_rw [hterm, sum_filter]

end gridVal

end GoubaultLarrecq21
