/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation
public import GoubaultLarrecq21.splittingLemmaSimple

@[expose] public section

open scoped ENNReal BigOperators
open Finset Classical

namespace GoubaultLarrecq21

namespace component6ElementaryTransport

variable {D : Type*} [ContinuousDcpo D]

/-- Finite Dirac combination with NNReal weights. -/
noncomputable def simpleSum {n : ℕ} (α : Fin n → NNReal) (x : Fin n → D) :
    ContValuation D :=
  ContValuation.finsetSum univ fun i => ContValuation.smul (α i : ℝ≥0∞) (dirac (x i))

/-- **Subgoal** (Component 6.1c): evaluate a finite Dirac combination. -/
theorem simpleSum_apply {n : ℕ} (α : Fin n → NNReal) (x : Fin n → D)
    (U : ScottOpen D) :
    simpleSum α x U = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) U := by
  simp only [simpleSum]
  rw [IsSimpleValuation.finsetDirac_apply (fun i => (α i : ℝ≥0∞)) x U]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x i ∈ U.carrier <;> simp [dirac, hx]

/-- **Subgoal** (Component 6.1c): finite Dirac combinations are simple. -/
theorem simpleSum_isSimple {n : ℕ} (α : Fin n → NNReal) (x : Fin n → D) :
    IsSimpleValuation (simpleSum α x) :=
  IsSimpleValuation.isSimple_finsetDirac α x

/-- **Subgoal** (Component 6.1c): unpack a simple valuation as a Dirac sum. -/
theorem eq_simpleSum {μ : ContValuation D} (hμ : IsSimpleValuation μ) :
    ∃ (n : ℕ) (α : Fin n → NNReal) (x : Fin n → D), μ = simpleSum α x := by
  obtain ⟨n, α, x, h⟩ := hμ
  refine ⟨n, α, x, le_antisymm ?_ ?_⟩ <;> intro U <;> simp [h U, simpleSum_apply]

/-- Support points `x` then `y`. -/
noncomputable def pts {r s : ℕ} (x : Fin r → D) (y : Fin s → D) :
    Fin (r + s) → D :=
  Fin.addCases x y

/-- Closed-form weight after `k` matrix/atom steps (`s > 0`). -/
noncomputable def weightAfter {r s : ℕ} (_hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal) (k : ℕ) : Fin (r + s) → NNReal :=
  Fin.addCases
    (fun i => α i - ∑ j : Fin s, if i.val * s + j.val < k then t i j else 0)
    (fun j =>
      (∑ i : Fin r, if i.val * s + j.val < k then t i j else 0) +
        (if r * s + j.val < k then β j - ∑ i : Fin r, t i j else 0))

/-- **Subgoal** (Component 6.1c): every matrix edge index is below the final step. -/
theorem edge_lt_final {r s : ℕ} (hs : 0 < s) (i : Fin r) (j : Fin s) :
    i.val * s + j.val < r * s + s := by
  have : i.val * s + j.val < r * s := by
    calc
      i.val * s + j.val < i.val * s + s := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * s := by ring
      _ ≤ r * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt i.isLt)
  exact Nat.lt_trans this (Nat.lt_add_of_pos_right hs)

/-- **Subgoal** (Component 6.1c): initial weights recover `∑ α δ_x`. -/
theorem simpleSum_weightAfter_zero {r s : ℕ} (hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal)
    (x : Fin r → D) (y : Fin s → D) :
    simpleSum (weightAfter hs α β t 0) (pts x y) = simpleSum α x := by
  refine le_antisymm ?_ ?_ <;> intro U
  · simp [simpleSum_apply, weightAfter, pts, Fin.sum_univ_add]
  · simp [simpleSum_apply, weightAfter, pts, Fin.sum_univ_add]

/-- **Subgoal** (Component 6.1c): left weight vanishes after all edges. -/
theorem weightAfter_final_left {r s : ℕ} (hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal) (hrow : ∀ i, ∑ j, t i j = α i)
    (i : Fin r) :
    weightAfter hs α β t (r * s + s) (Fin.castAdd s i) = 0 := by
  have hsum :
      (∑ j : Fin s, if i.val * s + j.val < r * s + s then t i j else 0) = ∑ j, t i j :=
    sum_congr rfl fun j _ => by simp [edge_lt_final hs i j]
  simp [weightAfter, hsum, hrow i]

/-- **Subgoal** (Component 6.1c): right weight equals `β` after all steps. -/
theorem weightAfter_final_right {r s : ℕ} (hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal) (hcol : ∀ j, ∑ i, t i j ≤ β j)
    (j : Fin s) :
    weightAfter hs α β t (r * s + s) (Fin.natAdd r j) = β j := by
  have hsum :
      (∑ i : Fin r, if i.val * s + j.val < r * s + s then t i j else 0) = ∑ i, t i j :=
    sum_congr rfl fun i _ => by simp [edge_lt_final hs i j]
  have hatom : r * s + j.val < r * s + s := Nat.add_lt_add_left j.isLt _
  simp [weightAfter, hsum, hatom, add_tsub_cancel_of_le (hcol j)]

/-- **Subgoal** (Component 6.1c): after all steps, only `β` mass on `y` remains. -/
theorem simpleSum_weightAfter_final {r s : ℕ} (hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal)
    (hrow : ∀ i, ∑ j, t i j = α i)
    (hcol : ∀ j, ∑ i, t i j ≤ β j)
    (x : Fin r → D) (y : Fin s → D) :
    simpleSum (weightAfter hs α β t (r * s + s)) (pts x y) = simpleSum β y := by
  refine le_antisymm ?_ ?_ <;> intro U
  · simp only [simpleSum_apply, pts, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    have hL :
        ∑ i : Fin r,
            (weightAfter hs α β t (r * s + s) (Fin.castAdd s i) : ℝ≥0∞) *
              dirac (x i) U = 0 := by
      refine sum_eq_zero fun i _ => ?_
      simp [weightAfter_final_left hs α β t hrow i]
    have hR :
        ∑ j : Fin s,
            (weightAfter hs α β t (r * s + s) (Fin.natAdd r j) : ℝ≥0∞) *
              dirac (y j) U =
          ∑ j, (β j : ℝ≥0∞) * dirac (y j) U :=
      sum_congr rfl fun j _ => by simp [weightAfter_final_right hs α β t hcol j]
    simp [hL, hR]
  · simp only [simpleSum_apply, pts, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    have hL :
        ∑ i : Fin r,
            (weightAfter hs α β t (r * s + s) (Fin.castAdd s i) : ℝ≥0∞) *
              dirac (x i) U = 0 := by
      refine sum_eq_zero fun i _ => ?_
      simp [weightAfter_final_left hs α β t hrow i]
    have hR :
        ∑ j : Fin s,
            (weightAfter hs α β t (r * s + s) (Fin.natAdd r j) : ℝ≥0∞) *
              dirac (y j) U =
          ∑ j, (β j : ℝ≥0∞) * dirac (y j) U :=
      sum_congr rfl fun j _ => by simp [weightAfter_final_right hs α β t hcol j]
    simp [hL, hR]

/-- **Subgoal** (Component 6.1c): bumping one coordinate is atom addition. -/
theorem simpleSum_add_coord {n : ℕ} (w : Fin n → NNReal) (z : Fin n → D)
    (q : Fin n) (δ : NNReal) (U : ScottOpen D) :
    simpleSum (fun i => if i = q then w q + δ else w i) z U =
      simpleSum w z U + (δ : ℝ≥0∞) * dirac (z q) U := by
  simp only [simpleSum_apply]
  have hq : q ∈ (univ : Finset (Fin n)) := mem_univ q
  rw [← sum_erase_add univ
      (fun i => ((if i = q then w q + δ else w i : NNReal) : ℝ≥0∞) * dirac (z i) U) hq,
    ← sum_erase_add univ (fun i => (w i : ℝ≥0∞) * dirac (z i) U) hq]
  have herase :
      ∑ i ∈ univ.erase q,
          ((if i = q then w q + δ else w i : NNReal) : ℝ≥0∞) * dirac (z i) U =
        ∑ i ∈ univ.erase q, (w i : ℝ≥0∞) * dirac (z i) U :=
    sum_congr rfl fun i hi => by
      have : i ≠ q := (mem_erase.mp hi).1
      simp [this]
  rw [herase]
  simp [ENNReal.coe_add, add_mul]
  ac_rfl

/-- **Subgoal** (Component 6.1c): moving mass between two coordinates is an upward move. -/
theorem simpleSum_move_coord {n : ℕ} (w : Fin n → NNReal) (z : Fin n → D)
    {p q : Fin n} {δ : NNReal} (hpq : p ≠ q) (hle : δ ≤ w p) (U : ScottOpen D) :
    simpleSum (fun i => if i = p then w p - δ else if i = q then w q + δ else w i) z U +
        (δ : ℝ≥0∞) * dirac (z p) U =
      simpleSum w z U + (δ : ℝ≥0∞) * dirac (z q) U := by
  simp only [simpleSum_apply]
  have hp : p ∈ (univ : Finset (Fin n)) := mem_univ p
  have hq : q ∈ univ.erase p := mem_erase.mpr ⟨hpq.symm, mem_univ q⟩
  let rest := (univ.erase p).erase q
  have hform (f : Fin n → ℝ≥0∞) :
      ∑ i, f i = f p + f q + ∑ i ∈ rest, f i := by
    calc
      ∑ i, f i = ∑ i ∈ univ.erase p, f i + f p := (sum_erase_add _ f hp).symm
      _ = ∑ i ∈ rest, f i + f q + f p := by rw [← sum_erase_add _ f hq]
      _ = f p + f q + ∑ i ∈ rest, f i := by abel
  set f' := fun i : Fin n =>
    ((if i = p then w p - δ else if i = q then w q + δ else w i : NNReal) : ℝ≥0∞) *
      dirac (z i) U
  set f := fun i : Fin n => (w i : ℝ≥0∞) * dirac (z i) U
  rw [hform f', hform f]
  have hrest : ∑ i ∈ rest, f' i = ∑ i ∈ rest, f i :=
    sum_congr rfl fun i hi => by
      have hip : i ≠ p := (mem_erase.mp (mem_of_mem_erase hi)).1
      have hiq : i ≠ q := (mem_erase.mp hi).1
      simp [f', f, hip, hiq]
  have hpne : ¬ p = q := hpq
  have hfp : f' p = ((w p - δ : NNReal) : ℝ≥0∞) * dirac (z p) U := by simp [f']
  have hfq : f' q = ((w q + δ : NNReal) : ℝ≥0∞) * dirac (z q) U := by
    have : ¬ q = p := Ne.symm hpq
    simp [f', this, ENNReal.coe_add]
  have hfp0 : f p = (w p : ℝ≥0∞) * dirac (z p) U := rfl
  have hfq0 : f q = (w q : ℝ≥0∞) * dirac (z q) U := rfl
  have hcancel : ((w p - δ : NNReal) : ℝ≥0∞) + δ = (w p : ℝ≥0∞) := by
    exact_mod_cast tsub_add_cancel_of_le hle
  rw [hrest, hfp, hfq, hfp0, hfq0]
  simp only [ENNReal.coe_add]
  -- Goal: (wp-δ)*dp + (wq+δ)*dq + rest + δ*dp = wp*dp + wq*dq + rest + δ*dq
  calc
    ((w p - δ : NNReal) : ℝ≥0∞) * dirac (z p) U +
          ((w q : ℝ≥0∞) + δ) * dirac (z q) U + ∑ i ∈ rest, f i +
          δ * dirac (z p) U =
        (((w p - δ : NNReal) : ℝ≥0∞) + δ) * dirac (z p) U +
          ((w q : ℝ≥0∞) + δ) * dirac (z q) U + ∑ i ∈ rest, f i := by
      ring
    _ = (w p : ℝ≥0∞) * dirac (z p) U +
          ((w q : ℝ≥0∞) + δ) * dirac (z q) U + ∑ i ∈ rest, f i := by
      rw [hcancel]
    _ = (w p : ℝ≥0∞) * dirac (z p) U + (w q : ℝ≥0∞) * dirac (z q) U +
          δ * dirac (z q) U + ∑ i ∈ rest, f i := by
      ring
    _ = (w p : ℝ≥0∞) * dirac (z p) U + (w q : ℝ≥0∞) * dirac (z q) U +
          ∑ i ∈ rest, f i + δ * dirac (z q) U := by
      abel

/-- Decode the matrix edge at step `k < r*s`. -/
noncomputable def edgeRow {r s : ℕ} (hs : 0 < s) {k : ℕ} (hk : k < r * s) : Fin r :=
  ⟨k / s, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hk)⟩

noncomputable def edgeCol {r s : ℕ} (hs : 0 < s) {k : ℕ} (_hk : k < r * s) : Fin s :=
  ⟨k % s, Nat.mod_lt k hs⟩

/-- **Subgoal** (Component 6.1c): edge indices recover `k`. -/
theorem edge_val {r s : ℕ} (hs : 0 < s) {k : ℕ} (hk : k < r * s) :
    (edgeRow hs hk).val * s + (edgeCol hs hk).val = k := by
  simpa [edgeRow, edgeCol, mul_comm] using Nat.div_add_mod k s

/-- **Subgoal** (Component 6.1c): remaining source mass dominates the next edge. -/
theorem left_remaining_ge {r s : ℕ} (hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal) (hrow : ∀ i, ∑ j, t i j = α i)
    (i : Fin r) (j : Fin s) :
    t i j ≤ weightAfter hs α β t (i.val * s + j.val) (Fin.castAdd s i) := by
  simp only [weightAfter, Fin.addCases_left]
  have hα : α i = ∑ j' : Fin s, t i j' := (hrow i).symm
  rw [hα]
  have hle_term (j' : Fin s) :
      (if i.val * s + j'.val < i.val * s + j.val then t i j' else 0) +
          (if j' = j then t i j else 0) ≤
        t i j' := by
    by_cases hlt : i.val * s + j'.val < i.val * s + j.val
    · have hne : j' ≠ j := by
        intro h; subst h; exact lt_irrefl _ hlt
      simp [hlt, hne]
    · by_cases hj : j' = j
      · subst hj; simp [hlt]
      · simp [hlt, hj]
  have hsplit :
      (∑ j' : Fin s, if i.val * s + j'.val < i.val * s + j.val then t i j' else 0) +
          t i j ≤
        ∑ j' : Fin s, t i j' := by
    calc
      (∑ j' : Fin s, if i.val * s + j'.val < i.val * s + j.val then t i j' else 0) +
            t i j =
          ∑ j' : Fin s,
            ((if i.val * s + j'.val < i.val * s + j.val then t i j' else 0) +
              if j' = j then t i j else 0) := by
        simp [sum_add_distrib, sum_ite_eq']
      _ ≤ ∑ j' : Fin s, t i j' := sum_le_sum fun j' _ => hle_term j'
  exact le_tsub_of_add_le_left hsplit

/-- **Subgoal** (Component 6.1c): `< k+1` splits into `< k` plus equality at `k`. -/
theorem ite_lt_succ_eq (n k : ℕ) (a : NNReal) :
    (if n < k + 1 then a else 0) = (if n < k then a else 0) + (if n = k then a else 0) := by
  rcases Nat.lt_trichotomy n k with hlt | heq | hgt
  · simp [hlt, Nat.lt_succ_of_lt hlt, ne_of_lt hlt]
  · subst heq; simp
  · have h1 : ¬ n < k := Nat.not_lt_of_gt hgt
    have h2 : ¬ n < k + 1 := by omega
    have h3 : n ≠ k := ne_of_gt hgt
    simp [h1, h2, h3]

/-- **Subgoal** (Component 6.1c): unique `(i,j)` with edge index `k`. -/
theorem edge_index_eq {r s : ℕ} (hs : 0 < s) {k : ℕ} (hk : k < r * s)
    {i' : Fin r} {j' : Fin s}
    (heq : i'.val * s + j'.val = k) :
    i' = edgeRow (r := r) hs hk ∧ j' = edgeCol (r := r) hs hk := by
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · have : (i'.val * s + j'.val) / s = i'.val := by
      rw [show i'.val * s + j'.val = j'.val + s * i'.val from by ring,
        Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt j'.isLt, zero_add]
    simpa [edgeRow, heq] using this.symm
  · have : (i'.val * s + j'.val) % s = j'.val := by
      rw [show i'.val * s + j'.val = j'.val + i'.val * s from add_comm _ _,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
    simpa [edgeCol, heq] using this.symm

/-- **Subgoal** (Component 6.1c): one edge flips in the left-weight sum. -/
theorem sum_ite_edge_succ {r s : ℕ} (hs : 0 < s)
    (t : Fin r → Fin s → NNReal) {k : ℕ} (hk : k < r * s) (i' : Fin r) :
    (∑ j' : Fin s, if i'.val * s + j'.val < k + 1 then t i' j' else 0) =
      (∑ j' : Fin s, if i'.val * s + j'.val < k then t i' j' else 0) +
        (if i' = edgeRow (r := r) hs hk then t i' (edgeCol (r := r) hs hk) else 0) := by
  have hterm (j' : Fin s) :
      (if i'.val * s + j'.val < k + 1 then t i' j' else 0) =
        (if i'.val * s + j'.val < k then t i' j' else 0) +
          (if i'.val * s + j'.val = k then t i' j' else 0) :=
    ite_lt_succ_eq _ _ _
  simp_rw [hterm, sum_add_distrib]
  congr 1
  by_cases hi : i' = edgeRow (r := r) hs hk
  · have hsum :
        (∑ j' : Fin s, if i'.val * s + j'.val = k then t i' j' else 0) =
          t i' (edgeCol (r := r) hs hk) := by
      have hk_eq : i'.val * s + (edgeCol (r := r) hs hk).val = k := by
        rw [hi]; exact edge_val hs hk
      have hpoint :
          ∀ j', (i'.val * s + j'.val = k) ↔ j' = edgeCol (r := r) hs hk := by
        intro j'
        constructor
        · intro heq; exact (edge_index_eq hs hk heq).2
        · intro hj; simp [hj, hk_eq]
      simp [hpoint, sum_ite_eq]
    simpa [hi] using hsum
  · have hsum :
        (∑ j' : Fin s, if i'.val * s + j'.val = k then t i' j' else 0) = 0 :=
      sum_eq_zero fun j' _ => by
        have : i'.val * s + j'.val ≠ k := fun heq => hi (edge_index_eq hs hk heq).1
        simp [this]
    simpa [hi] using hsum

/-- **Subgoal** (Component 6.1c): one edge flips in the right-weight sum. -/
theorem sum_ite_edge_succ_right {r s : ℕ} (hs : 0 < s)
    (t : Fin r → Fin s → NNReal) {k : ℕ} (hk : k < r * s) (j' : Fin s) :
    (∑ i' : Fin r, if i'.val * s + j'.val < k + 1 then t i' j' else 0) =
      (∑ i' : Fin r, if i'.val * s + j'.val < k then t i' j' else 0) +
        (if j' = edgeCol (r := r) hs hk then
          t (edgeRow (r := r) hs hk) j' else 0) := by
  have hterm (i' : Fin r) :
      (if i'.val * s + j'.val < k + 1 then t i' j' else 0) =
        (if i'.val * s + j'.val < k then t i' j' else 0) +
          (if i'.val * s + j'.val = k then t i' j' else 0) :=
    ite_lt_succ_eq _ _ _
  simp_rw [hterm, sum_add_distrib]
  congr 1
  by_cases hj : j' = edgeCol (r := r) hs hk
  · have hsum :
        (∑ i' : Fin r, if i'.val * s + j'.val = k then t i' j' else 0) =
          t (edgeRow (r := r) hs hk) j' := by
      have hk_eq : (edgeRow (r := r) hs hk).val * s + j'.val = k := by
        rw [hj]; exact edge_val hs hk
      have hpoint :
          ∀ i', (i'.val * s + j'.val = k) ↔ i' = edgeRow (r := r) hs hk := by
        intro i'
        constructor
        · intro heq; exact (edge_index_eq hs hk heq).1
        · intro hi; simp [hi, hk_eq]
      simp [hpoint, sum_ite_eq]
    simpa [hj] using hsum
  · have hsum :
        (∑ i' : Fin r, if i'.val * s + j'.val = k then t i' j' else 0) = 0 :=
      sum_eq_zero fun i' _ => by
        have : i'.val * s + j'.val ≠ k := fun heq => hj (edge_index_eq hs hk heq).2
        simp [this]
    simpa [hj] using hsum

/-- **Subgoal** (Component 6.1c): `castAdd` never equals `natAdd`. -/
theorem castAdd_ne_natAdd {r s : ℕ} (i : Fin r) (j : Fin s) :
    Fin.castAdd s i ≠ Fin.natAdd r j := by
  intro h
  have : (Fin.castAdd s i).val = (Fin.natAdd r j).val := congrArg Fin.val h
  simp at this
  omega

/-- **Subgoal** (Component 6.1c): weight after an upward edge step. -/
theorem weightAfter_succ_edge {r s : ℕ} (hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal) {k : ℕ} (hk : k < r * s) :
    weightAfter hs α β t (k + 1) =
      (fun p =>
        if p = Fin.castAdd s (edgeRow (r := r) hs hk) then
          weightAfter hs α β t k p - t (edgeRow (r := r) hs hk) (edgeCol (r := r) hs hk)
        else if p = Fin.natAdd r (edgeCol (r := r) hs hk) then
          weightAfter hs α β t k p + t (edgeRow (r := r) hs hk) (edgeCol (r := r) hs hk)
        else weightAfter hs α β t k p) := by
  set i := edgeRow (r := r) hs hk
  set j := edgeCol (r := r) hs hk
  set δ := t i j
  set w := weightAfter hs α β t k
  funext p
  have hatom_off (j' : Fin s) :
      ¬ r * s + j'.val < k ∧ ¬ r * s + j'.val < k + 1 := by
    constructor <;> omega
  refine Fin.addCases ?_ ?_ p
  · intro i'
    have hne : Fin.castAdd s i' ≠ Fin.natAdd r j := castAdd_ne_natAdd i' j
    simp only [weightAfter, Fin.addCases_left, w]
    rw [sum_ite_edge_succ hs t hk i']
    by_cases hi : Fin.castAdd s i' = Fin.castAdd s i
    · have hi' : i' = i := Fin.ext (by
        have := congrArg Fin.val hi; simpa [i] using this)
      simp only [hi, ↓reduceIte, hi']
      have hδ :
          (if i = edgeRow (r := r) hs hk then t i (edgeCol (r := r) hs hk) else 0) = δ := by
        simp [i, j, δ]
      rw [hδ]
      exact tsub_add_eq_tsub_tsub (α i)
        (∑ j' : Fin s, if i.val * s + j'.val < k then t i j' else 0) δ
    · simp [hi, hne, show i' ≠ i from fun h => hi (by rw [h]),
        show i' ≠ edgeRow (r := r) hs hk from fun h => hi (by simp [h, i])]
  · intro j'
    have hneL : Fin.natAdd r j' ≠ Fin.castAdd s i := Ne.symm (castAdd_ne_natAdd i j')
    have hA0 : ¬ r * s + j'.val < k := (hatom_off j').1
    have hA1 : ¬ r * s + j'.val < k + 1 := (hatom_off j').2
    simp only [weightAfter, Fin.addCases_right, w, hA0, hA1, ↓reduceIte]
    rw [sum_ite_edge_succ_right hs t hk j']
    by_cases hj : Fin.natAdd r j' = Fin.natAdd r j
    · have hj' : j' = j := Fin.ext (by
        have := congrArg Fin.val hj; simpa [j] using this)
      have hδ :
          (if j' = edgeCol (r := r) hs hk then t (edgeRow (r := r) hs hk) j' else 0) = δ := by
        simp [hj', i, j, δ]
      have hδ' :
          (if j = edgeCol (r := r) hs hk then t (edgeRow (r := r) hs hk) j else 0) = δ := by
        simp [i, j, δ]
      have hne' : ¬ Fin.natAdd r j = Fin.castAdd s i := by simpa [hj'] using hneL
      simp [hj, hj', hδ, hδ', hne', δ]
    · simp [hneL, hj, show j' ≠ j from fun h => hj (by rw [h]),
        show ¬ j' = edgeCol (r := r) hs hk from fun h => hj (by simp [h, j])]

/-- **Subgoal** (Component 6.1c): weight after an atom residual step. -/
theorem weightAfter_succ_atom {r s : ℕ} (hs : 0 < s)
    (α : Fin r → NNReal) (β : Fin s → NNReal)
    (t : Fin r → Fin s → NNReal) {k : ℕ}
    (hk : r * s ≤ k) (hk2 : k < r * s + s) :
    weightAfter hs α β t (k + 1) =
      (fun p =>
        let j : Fin s := ⟨k - r * s, Nat.sub_lt_left_of_lt_add hk hk2⟩
        let δ := β j - ∑ i : Fin r, t i j
        let w := weightAfter hs α β t k
        if p = Fin.natAdd r j then w p + δ else w p) := by
  set j : Fin s := ⟨k - r * s, Nat.sub_lt_left_of_lt_add hk hk2⟩
  set δ := β j - ∑ i : Fin r, t i j
  set w := weightAfter hs α β t k
  funext p
  -- All edges already included since k ≥ r*s > every edge index.
  have hedge (i' : Fin r) (j' : Fin s) :
      i'.val * s + j'.val < k ∧ i'.val * s + j'.val < k + 1 := by
    have : i'.val * s + j'.val < r * s := by
      calc
        i'.val * s + j'.val < i'.val * s + s := Nat.add_lt_add_left j'.isLt _
        _ = (i'.val + 1) * s := by ring
        _ ≤ r * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt i'.isLt)
    exact ⟨Nat.lt_of_lt_of_le this hk, Nat.lt_of_lt_of_le this (Nat.le_succ_of_le hk)⟩
  have hsumL (i' : Fin r) :
      (∑ j' : Fin s, if i'.val * s + j'.val < k + 1 then t i' j' else 0) =
        (∑ j' : Fin s, if i'.val * s + j'.val < k then t i' j' else 0) :=
    sum_congr rfl fun j' _ => by simp [(hedge i' j').1, (hedge i' j').2]
  have hsumR (j' : Fin s) :
      (∑ i' : Fin r, if i'.val * s + j'.val < k + 1 then t i' j' else 0) =
        (∑ i' : Fin r, if i'.val * s + j'.val < k then t i' j' else 0) :=
    sum_congr rfl fun i' _ => by simp [(hedge i' j').1, (hedge i' j').2]
  refine Fin.addCases ?_ ?_ p
  · intro i'
    have hne : Fin.castAdd s i' ≠ Fin.natAdd r j := castAdd_ne_natAdd i' j
    simp only [weightAfter, Fin.addCases_left, w]
    rw [hsumL]
    simp [hne]
  · intro j'
    simp only [weightAfter, Fin.addCases_right, w]
    rw [hsumR j']
    by_cases hj : Fin.natAdd r j' = Fin.natAdd r j
    · have hj' : j' = j := Fin.ext (by
        have := congrArg Fin.val hj; simpa using this)
      have hEq : r * s + j.val = k := by simp [j]; omega
      have hnew : r * s + j'.val < k + 1 := by simp [hj', hEq]
      have hold : ¬ r * s + j'.val < k := by simp [hj', hEq]
      simp [hj, hj', hnew, hold, δ, hEq]
    · have hj' : j' ≠ j := fun h => hj (by rw [h])
      by_cases hnew : r * s + j'.val < k + 1
      · have hold : r * s + j'.val < k := by
          have hneVal : j'.val ≠ k - r * s := by
            intro h; exact hj' (Fin.ext (by simpa [j] using h))
          omega
        simp [hj, hnew, hold]
      · have hold : ¬ r * s + j'.val < k := by omega
        simp [hj, hnew, hold]

end component6ElementaryTransport

/-- **Subgoal** (Component 6.1c): finite chain of atom additions and upward moves between
finite simple valuations. -/
theorem component6_elementary_transport {D : Type*} [ContinuousDcpo D]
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
               seq i.castSucc U + (q : ℝ≥0∞) * dirac y U)) := by
  classical
  obtain ⟨r, α, x, rfl⟩ := component6ElementaryTransport.eq_simpleSum hμ
  obtain ⟨s, β, y, rfl⟩ := component6ElementaryTransport.eq_simpleSum hν
  have hleU : ∀ U : ScottOpen D,
      ∑ i : Fin r, (α i : ℝ≥0∞) * dirac (x i) U ≤
        ∑ j : Fin s, (β j : ℝ≥0∞) * dirac (y j) U := by
    intro U
    simpa [component6ElementaryTransport.simpleSum_apply] using hle U
  obtain ⟨t, hrow, hcol, hsupp⟩ :=
    splittingLemmaSimple.splitting_lemma_simple α x β y hleU
  by_cases hs0 : s = 0
  · subst hs0
    have hν0 : component6ElementaryTransport.simpleSum β y = ContValuation.zero := by
      refine le_antisymm ?_ ?_ <;> intro U
      · simp [component6ElementaryTransport.simpleSum_apply, ContValuation.zero]
      · simp [ContValuation.zero]
    have hμ0 : component6ElementaryTransport.simpleSum α x = ContValuation.zero := by
      refine le_antisymm ?_ ?_ <;> intro U
      · simpa [hν0, ContValuation.zero] using hle U
      · simp [ContValuation.zero]
    refine ⟨0, fun _ => ContValuation.zero, ?_, ?_, ?_, ?_⟩
    · simpa [hμ0]
    · simpa [hν0]
    · intro _; exact ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩
    · intro i; exact (Nat.not_lt_zero _ i.isLt).elim
  · have hs : 0 < s := Nat.pos_of_ne_zero hs0
    let N := r * s + s
    let W := component6ElementaryTransport.weightAfter hs α β t
    let Z := component6ElementaryTransport.pts x y
    let seq : Fin (N + 1) → ContValuation D := fun k =>
      component6ElementaryTransport.simpleSum (W k.val) Z
    refine ⟨N, seq, ?_, ?_, ?_, ?_⟩
    · exact component6ElementaryTransport.simpleSum_weightAfter_zero hs α β t x y
    · change seq (Fin.last N) = component6ElementaryTransport.simpleSum β y
      simpa [seq, N, W, Z, Fin.last] using
        component6ElementaryTransport.simpleSum_weightAfter_final hs α β t hrow hcol x y
    · intro i; exact component6ElementaryTransport.simpleSum_isSimple _ _
    · intro step
      have hsucc : step.succ.val = step.val + 1 := Fin.val_succ step
      have hcast : step.castSucc.val = step.val := Fin.val_castSucc step
      by_cases hk : step.val < r * s
      · set i := component6ElementaryTransport.edgeRow (r := r) hs hk
        set j := component6ElementaryTransport.edgeCol (r := r) hs hk
        set δ := t i j
        set w := W step.val
        have hw' := component6ElementaryTransport.weightAfter_succ_edge (hs := hs) α β t hk
        have hleδ : δ ≤ w (Fin.castAdd s i) := by
          have : i.val * s + j.val = step.val :=
            component6ElementaryTransport.edge_val hs hk
          simpa [δ, w, W, i, j, this] using
            component6ElementaryTransport.left_remaining_ge hs α β t hrow i j
        have hpq : Fin.castAdd s i ≠ Fin.natAdd r j :=
          component6ElementaryTransport.castAdd_ne_natAdd i j
        by_cases hδ0 : δ = 0
        · refine Or.inl ⟨0, y j, fun U => ?_⟩
          have hw0 : W (step.val + 1) = w := by
            funext p
            have := congrFun hw' p
            simp [W, i, j, δ, w, hδ0] at this ⊢
            exact this
          simp [seq, hsucc, hcast, hw0, w]
        · have hδpos : 0 < δ := lt_of_le_of_ne bot_le (Ne.symm hδ0)
          have hxy : x i ≤ y j := hsupp i j hδpos
          refine Or.inr ⟨δ, x i, y j, hxy, fun U => ?_⟩
          have hxZ : Z (Fin.castAdd s i) = x i := by
            simp [Z, component6ElementaryTransport.pts]
          have hyZ : Z (Fin.natAdd r j) = y j := by
            simp [Z, component6ElementaryTransport.pts]
          have hmove :=
            component6ElementaryTransport.simpleSum_move_coord w Z hpq hleδ U
          rw [hxZ, hyZ] at hmove
          have hfun :
              (fun p : Fin (r + s) =>
                  if p = Fin.castAdd s i then w p - δ
                  else if p = Fin.natAdd r j then w p + δ
                  else w p) =
                fun p =>
                  if p = Fin.castAdd s i then w (Fin.castAdd s i) - δ
                  else if p = Fin.natAdd r j then w (Fin.natAdd r j) + δ
                  else w p := by
            funext p
            by_cases hp : p = Fin.castAdd s i
            · simp [hp]
            · by_cases hq : p = Fin.natAdd r j
              · simp [hp, hq, Ne.symm hpq]
              · simp [hp, hq]
          dsimp only [seq]
          rw [hsucc, hcast]
          simp only [W]
          rw [hw', hfun]
          exact hmove
      · have hk2 : step.val < r * s + s := by simpa [N] using step.isLt
        have hkge : r * s ≤ step.val := Nat.le_of_not_lt hk
        set j : Fin s := ⟨step.val - r * s, Nat.sub_lt_left_of_lt_add hkge hk2⟩
        set δ := β j - ∑ i : Fin r, t i j
        set w := W step.val
        have hw' := component6ElementaryTransport.weightAfter_succ_atom (hs := hs) α β t hkge hk2
        refine Or.inl ⟨δ, y j, fun U => ?_⟩
        have hyZ : Z (Fin.natAdd r j) = y j := by
          simp [Z, component6ElementaryTransport.pts]
        have hadd :=
          component6ElementaryTransport.simpleSum_add_coord w Z (Fin.natAdd r j) δ U
        rw [hyZ] at hadd
        have hfun :
            (fun p : Fin (r + s) => if p = Fin.natAdd r j then w p + δ else w p) =
              fun p => if p = Fin.natAdd r j then w (Fin.natAdd r j) + δ else w p := by
          funext p; by_cases hp : p = Fin.natAdd r j <;> simp [hp]
        dsimp only [seq]
        rw [hsucc, hcast]
        simp only [W]
        -- hw' uses `have`/`let` binders; unfold to the explicit bump function
        have hw'' :
            component6ElementaryTransport.weightAfter hs α β t (step.val + 1) =
              fun p => if p = Fin.natAdd r j then w p + δ else w p := by
          convert hw'
        rw [hw'', hfun]
        exact hadd

end GoubaultLarrecq21
