/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.WayBelow
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation
public import GoubaultLarrecq21.openDiff

@[expose] public section

open scoped ENNReal BigOperators
open Classical

namespace GoubaultLarrecq21

/-- Jones dissection: finite pairwise-disjoint crescents `V_{x_i} \ U_i`. -/
structure Dissection (D : Type*) [ContinuousDcpo D] where
  n : ℕ
  x : Fin n → D
  U : Fin n → ScottOpen D
  disjoint :
      ∀ i j : Fin n, i ≠ j →
        ((ScottOpen.wayBelow (x i)).carrier \ (U i).carrier) ∩
            ((ScottOpen.wayBelow (x j)).carrier \ (U j).carrier) = ∅

namespace Dissection

variable {D : Type*} [ContinuousDcpo D]

/-- Crescent carrier `V_{x_i} \ U_i`. -/
def crescent (Δ : Dissection D) (i : Fin Δ.n) : Set D :=
  (ScottOpen.wayBelow (Δ.x i)).carrier \ (Δ.U i).carrier

/-- Crescent mass `μ(V_{x_i}) - μ(V_{x_i} ∩ U_i)`. -/
noncomputable def mass (Δ : Dissection D) (μ : ContValuation D) (i : Fin Δ.n) : ℝ≥0∞ :=
  openDiff μ (ScottOpen.wayBelow (Δ.x i)) (Δ.U i)

/-- Jones `μ(D, r) = ∑_i r · μ(C_i) · η_{x_i}` as a continuous valuation. -/
noncomputable def toValuation (Δ : Dissection D) (μ : ContValuation D) (r : ℝ≥0∞) :
    ContValuation D :=
  ContValuation.finsetSum Finset.univ fun i : Fin Δ.n =>
    ContValuation.smul (r * Δ.mass μ i) (dirac (Δ.x i))

/-- **Subgoal** (Jones §5.1): evaluation of `μ(D, r)` on a Scott-open. -/
theorem toValuation_apply (Δ : Dissection D) (μ : ContValuation D) (r : ℝ≥0∞)
    (O : ScottOpen D) :
    Δ.toValuation μ r O =
      ∑ i : Fin Δ.n, (if Δ.x i ∈ O.carrier then r * Δ.mass μ i else 0) := by
  rw [toValuation, ContValuation.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContValuation.smul]
  by_cases hx : Δ.x i ∈ O.carrier
  · simp [dirac, hx]
  · simp [dirac, hx]

/-- **Subgoal** (Jones §5.1): `μ(D, r)` is simple when `r` and all crescent masses are finite. -/
theorem toValuation_isSimple (Δ : Dissection D) (μ : ContValuation D)
    (r : NNReal) (hmass : ∀ i, Δ.mass μ i ≠ ∞) :
    IsSimpleValuation (Δ.toValuation μ (r : ℝ≥0∞)) := by
  refine ⟨Δ.n, fun i => r * (Δ.mass μ i).toNNReal, Δ.x, ?_⟩
  intro O
  have happly := toValuation_apply Δ μ (r : ℝ≥0∞) O
  rw [happly]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : ((Δ.mass μ i).toNNReal : ℝ≥0∞) = Δ.mass μ i :=
    ENNReal.coe_toNNReal (hmass i)
  by_cases hx : Δ.x i ∈ O.carrier
  · have hdir : dirac (Δ.x i) O = 1 := (dirac.apply (Δ.x i) O).1 hx
    simp [hx, hdir, ENNReal.coe_mul, hm]
  · have hdir : dirac (Δ.x i) O = 0 := (dirac.apply (Δ.x i) O).2 hx
    simp [hx, hdir]
/-- **Subgoal** (Jones §5.1): if `x_i ∈ O` then crescent `C_i ⊆ O`
(since `O` is an upper set and `V_{x_i} ⊆ ↑O`). -/
theorem crescent_subset_of_mem (Δ : Dissection D) (i : Fin Δ.n) (O : ScottOpen D)
    (hx : Δ.x i ∈ O.carrier) :
    Δ.crescent i ⊆ O.carrier := by
  intro y hy
  have hyV : Δ.x i ≪ y := (ScottOpen.wayBelow_mem (Δ.x i) y).mp hy.1
  exact O.isUpper (WayBelow.le hyV) hx

/-- **Subgoal** (Jones §5.1): `V_{x_i} ⊆ O` whenever `x_i ∈ O`. -/
theorem wayBelow_subset_of_mem (Δ : Dissection D) (i : Fin Δ.n) (O : ScottOpen D)
    (hx : Δ.x i ∈ O.carrier) :
    (ScottOpen.wayBelow (Δ.x i)).carrier ⊆ O.carrier := by
  intro y hy
  exact O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem _ _).mp hy)) hx

end Dissection

end GoubaultLarrecq21
