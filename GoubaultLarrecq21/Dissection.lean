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

/-- Jones telescoping opens `W_k = V ∪ ⋃_{j < k} V_{x_j}` (with `W_0 = V`). -/
noncomputable def telescopingW {n : ℕ} (V : ScottOpen D) (x : Fin n → D)
    (k : Fin (n + 1)) : ScottOpen D :=
  ScottOpen.union V
    (ScottOpen.finsetUnion (Finset.univ.filter (fun j : Fin n => (j : ℕ) < k))
      (fun j => ScottOpen.wayBelow (x j)))

/-- **Subgoal** (Jones Lemma 5.3): nestedness of telescoping opens. -/
theorem telescopingW_mono {n : ℕ} (V : ScottOpen D) (x : Fin n → D)
    {k₁ k₂ : Fin (n + 1)} (h : (k₁ : ℕ) ≤ k₂) :
    (telescopingW V x k₁).carrier ⊆ (telescopingW V x k₂).carrier := by
  intro y hy
  simp only [telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier, Set.mem_union,
    Set.mem_iUnion] at hy ⊢
  refine hy.elim Or.inl fun ⟨j, hj, hyj⟩ => Or.inr ?_
  refine ⟨j, ?_, hyj⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans_le h

/-- **Subgoal** (Jones Lemma 5.3): `W_{i+1} = W_i ∪ V_{x_i}`. -/
theorem telescopingW_succ {n : ℕ} (V : ScottOpen D) (x : Fin n → D) (i : Fin n) :
    (telescopingW V x i.succ).carrier =
      (ScottOpen.union (telescopingW V x i.castSucc)
        (ScottOpen.wayBelow (x i))).carrier := by
  ext y
  simp only [telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier, Set.mem_union,
    Set.mem_iUnion, Fin.val_castSucc, Fin.val_succ]
  constructor
  · intro hy
    rcases hy with hV | ⟨j, hj, hyj⟩
    · exact Or.inl (Or.inl hV)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hji : (j : ℕ) < (i : ℕ)
      · exact Or.inl (Or.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩, hyj⟩)
      · have hjval : (j : ℕ) = (i : ℕ) := by omega
        have hj_eq : j = i := Fin.ext hjval
        exact Or.inr (hj_eq ▸ hyj)
  · intro hy
    rcases hy with hW | hyx
    · rcases hW with hV | ⟨j, hj, hyj⟩
      · exact Or.inl hV
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Or.inr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_succ_of_lt hj⟩, hyj⟩
    · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.lt_succ_self _⟩, hyx⟩

/-- **Subgoal** (Jones Lemma 5.3): `W_0 = V`. -/
theorem telescopingW_zero {n : ℕ} (V : ScottOpen D) (x : Fin n → D) :
    (telescopingW V x 0).carrier = V.carrier := by
  ext y
  constructor
  · intro hy
    simp only [telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier, Set.mem_union,
      Set.mem_iUnion] at hy
    rcases hy with hV | ⟨j, hj, _⟩
    · exact hV
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact (Nat.not_lt_zero _ hj).elim
  · intro hy
    exact Or.inl hy

/-- **Subgoal** (Jones Lemma 5.3 / §5.1 note): one telescoping step —
`δ_μ(V_{x_i}, W_i) = δ_μ(W_{i+1}, W_i)` when `μ(W_i)` is finite. -/
theorem telescoping_step_mass {n : ℕ} (μ : ContValuation D) (V : ScottOpen D)
    (x : Fin n → D) (i : Fin n)
    (hW : μ (telescopingW V x i.castSucc) ≠ ∞) :
    openDiff μ (ScottOpen.wayBelow (x i)) (telescopingW V x i.castSucc) =
      openDiff μ (telescopingW V x i.succ) (telescopingW V x i.castSucc) := by
  have hcar := telescopingW_succ V x i
  have hnest :
      (telescopingW V x i.castSucc).carrier ⊆ (telescopingW V x i.succ).carrier :=
    telescopingW_mono V x (Nat.le_succ _)
  have hR :
      openDiff μ (telescopingW V x i.succ) (telescopingW V x i.castSucc) =
        μ (telescopingW V x i.succ) - μ (telescopingW V x i.castSucc) := by
    have hinter :
        (ScottOpen.inter (telescopingW V x i.succ)
          (telescopingW V x i.castSucc)).carrier =
          (telescopingW V x i.castSucc).carrier := by
      ext y; exact ⟨And.right, fun hy => ⟨hnest hy, hy⟩⟩
    simp [openDiff, ContValuation.congr_carrier μ hinter]
  have hL := openDiff.eq_union_sub μ (ScottOpen.wayBelow (x i))
      (telescopingW V x i.castSucc) hW
  have hcup :
      (ScottOpen.union (ScottOpen.wayBelow (x i))
        (telescopingW V x i.castSucc)).carrier =
        (telescopingW V x i.succ).carrier := by
    simpa [ScottOpen.union, Set.union_comm] using hcar.symm
  rw [hL, hR, ContValuation.congr_carrier μ hcup]

/-- **Subgoal** (Jones Lemma 5.3 / §5.1 note): telescoping crescent masses sum to
`δ_μ(W_n, V)` when each intermediate `μ(W_i)` (`i < n`) is finite. -/
theorem telescoping_sum_mass {n : ℕ} (μ : ContValuation D) (V : ScottOpen D)
    (x : Fin n → D)
    (hW : ∀ i : Fin n, μ (telescopingW V x i.castSucc) ≠ ∞) :
    ∑ i : Fin n,
        openDiff μ (ScottOpen.wayBelow (x i)) (telescopingW V x i.castSucc) =
      openDiff μ (telescopingW V x (Fin.last n)) V := by
  have hstep :
      ∑ i : Fin n,
          openDiff μ (telescopingW V x i.succ) (telescopingW V x i.castSucc) =
        ∑ i : Fin n,
          openDiff μ (ScottOpen.wayBelow (x i)) (telescopingW V x i.castSucc) :=
    Finset.sum_congr rfl fun i _ => (telescoping_step_mass μ V x i (hW i)).symm
  rw [← hstep]
  have hnest : ∀ i : Fin n,
      (telescopingW V x i.castSucc).carrier ⊆ (telescopingW V x i.succ).carrier :=
    fun i => telescopingW_mono V x (Nat.le_succ _)
  have hchain := openDiff.telescope_chain μ (telescopingW V x) hnest
  refine hchain.trans ?_
  -- `openDiff W_last W_0 = openDiff W_last V` via `W_0 = V`
  have hc := telescopingW_zero (n := n) V x
  have hinter :
      (ScottOpen.inter (telescopingW V x (Fin.last n)) (telescopingW V x 0)).carrier =
        (ScottOpen.inter (telescopingW V x (Fin.last n)) V).carrier := by
    ext y; simp [ScottOpen.inter, hc]
  change
      μ (telescopingW V x (Fin.last n)) -
          μ (ScottOpen.inter (telescopingW V x (Fin.last n)) (telescopingW V x 0)) =
        μ (telescopingW V x (Fin.last n)) -
          μ (ScottOpen.inter (telescopingW V x (Fin.last n)) V)
  rw [ContValuation.congr_carrier μ hinter]

/-- **Subgoal** (Jones §5.1): packing for a telescoping dissection —
`∑ δ_μ(V_{x_i}, W_i) ≤ μ(W_n)`. -/
theorem telescoping_sum_le {n : ℕ} (μ : ContValuation D) (V : ScottOpen D)
    (x : Fin n → D)
    (hW : ∀ i : Fin n, μ (telescopingW V x i.castSucc) ≠ ∞) :
    ∑ i : Fin n,
        openDiff μ (ScottOpen.wayBelow (x i)) (telescopingW V x i.castSucc) ≤
      μ (telescopingW V x (Fin.last n)) := by
  rw [telescoping_sum_mass μ V x hW]
  exact openDiff.le_left μ _ _

end Dissection

end GoubaultLarrecq21
