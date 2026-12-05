/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.dirac

@[expose] public section

open scoped ENNReal BigOperators
open Finset Classical

namespace GoubaultLarrecq21

namespace splittingLemmaSimple

variable {D : Type*} [ContinuousDcpo D]
variable {r s : ℕ}
variable (x : Fin r → D) (y : Fin s → D)

noncomputable def neighbor (I : Finset (Fin r)) : Finset (Fin s) :=
  I.biUnion fun i => univ.filter fun j => x i ≤ y j

def supply (α : Fin r → NNReal) (I : Finset (Fin r)) : NNReal :=
  I.sum (fun i => α i)

def demand (β : Fin s → NNReal) (J : Finset (Fin s)) : NNReal :=
  J.sum (fun j => β j)

/-- **Subgoal** (Component 6.1b): Hall inequality from simple valuation majorization. -/
theorem hall_of_majorization {α : Fin r → NNReal} {β : Fin s → NNReal}
    (hle : ∀ U : ScottOpen D,
      ∑ i : Fin r, (α i : ℝ≥0∞) * dirac (x i) U ≤ ∑ j : Fin s, (β j : ℝ≥0∞) * dirac (y j) U)
    (I : Finset (Fin r)) :
    supply α I ≤ demand β (neighbor x y I) := by
  let N := neighbor x y I
  let J := Nᶜ
  obtain ⟨U, hU⟩ := ScottOpen.compl_finset_Iic y J
  have hU' : U.carrier = {d : D | ∀ j ∈ J, ¬ d ≤ y j} := by simpa using hU
  have hxI : ∀ i ∈ I, ∀ j ∈ J, ¬ x i ≤ y j := by
    intro i hi j hj
    have hjN : j ∉ N := by simpa [J] using hj
    intro hxi
    exact hjN (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, hxi⟩⟩)
  have hμI : (supply α I : ℝ≥0∞) ≤ ∑ i : Fin r, (α i : ℝ≥0∞) * dirac (x i) U := by
    rw [show (supply α I : ℝ≥0∞) = ∑ i ∈ I, (α i : ℝ≥0∞) from by simp [supply]]
    calc
      (∑ i ∈ I, (α i : ℝ≥0∞)) = ∑ i ∈ I, (α i : ℝ≥0∞) * dirac (x i) U :=
        Finset.sum_congr rfl fun i hi => by
          have hxU : x i ∈ U.carrier := by simpa [hU', Set.mem_ofPred_eq] using hxI i hi
          simp [dirac, hxU]
      _ ≤ ∑ i : Fin r, (α i : ℝ≥0∞) * dirac (x i) U :=
        Finset.sum_le_sum_of_subset (subset_univ I)
  have hJterm : ∀ j ∈ J, (β j : ℝ≥0∞) * dirac (y j) U = 0 := by
    intro j hj
    have hy : y j ∉ U.carrier := by
      simp only [hU', Set.mem_ofPred_eq, not_forall, exists_prop, not_not]
      exact ⟨j, hj, le_rfl⟩
    simp [dirac, hy]
  have hsplit :
      ∑ j : Fin s, (β j : ℝ≥0∞) * dirac (y j) U =
        ∑ j ∈ N, (β j : ℝ≥0∞) * dirac (y j) U := by
    let g := fun j => (β j : ℝ≥0∞) * dirac (y j) U
    rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun j => j ∈ N) (f := g)]
    have hcompl : ∑ j with j ∉ N, g j = ∑ j ∈ J, g j :=
      Finset.sum_congr (by ext j; simp [mem_filter, mem_compl, J]) fun _ _ => rfl
    rw [hcompl, Finset.sum_eq_zero fun j hj => hJterm j hj, add_zero]
    simp [g, Finset.sum_filter, mem_filter]
  have hν :
      (∑ j : Fin s, (β j : ℝ≥0∞) * dirac (y j) U) ≤
        ∑ j ∈ N, (β j : ℝ≥0∞) := by
    rw [hsplit]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hy : y j ∈ U.carrier <;> rw [dirac.apply_eq] <;> simp [hy]
  have hmain : (supply α I : ℝ≥0∞) ≤ (demand β N : ℝ≥0∞) :=
    le_trans hμI (le_trans (hle U) (by
      dsimp [demand]
      simpa using hν))
  exact_mod_cast hmain

/-- **Subgoal** (Component 6.1b): Hall supply–demand ⇒ nonnegative transport matrix. -/
private theorem transport_of_hall_from_hall {α : Fin r → NNReal} {β : Fin s → NNReal}
    (hHall : ∀ I : Finset (Fin r), supply α I ≤ demand β (neighbor x y I)) :
    ∃ t : Fin r → Fin s → NNReal,
      (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
      (∀ i j, 0 < t i j → x i ≤ y j) := by
  have := hHall
  sorry

/-- **Subgoal** (Component 6.1b): transport matrix from Scott-open majorization via Hall. -/
private theorem transport_of_hall {α : Fin r → NNReal} {β : Fin s → NNReal}
    (hle : ∀ U : ScottOpen D,
      ∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U ≤
        ∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U) :
    ∃ t : Fin r → Fin s → NNReal,
      (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
      (∀ i j, 0 < t i j → x i ≤ y j) :=
  transport_of_hall_from_hall (x := x) (y := y) (α := α) (β := β)
    (fun I => hall_of_majorization (x := x) (y := y) (α := α) (β := β) hle I)

/-- **Subgoal** (Component 6.1b): finite simple transport / splitting (Hall–max-flow). -/
theorem splitting_lemma_simple {D : Type*} [ContinuousDcpo D] {r s : ℕ}
    (α : Fin r → NNReal) (x : Fin r → D) (β : Fin s → NNReal) (y : Fin s → D)
    (hle : ∀ U : ScottOpen D,
      ∑ i : Fin r, (α i : ℝ≥0∞) * dirac (x i) U ≤ ∑ j : Fin s, (β j : ℝ≥0∞) * dirac (y j) U) :
    ∃ t : Fin r → Fin s → NNReal,
      (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
      (∀ i j, 0 < t i j → x i ≤ y j) := by
  classical
  exact @transport_of_hall D _ r s x y α β hle

end splittingLemmaSimple

end GoubaultLarrecq21
