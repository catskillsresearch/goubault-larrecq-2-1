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

private noncomputable def residualα (α : Fin r → NNReal) (i : Fin r) (δ : NNReal) : Fin r → NNReal :=
  fun k => if k = i then α k - δ else α k

private noncomputable def residualβ (β : Fin s → NNReal) (j : Fin s) (δ : NNReal) : Fin s → NNReal :=
  fun k => if k = j then β k - δ else β k

private noncomputable def posRows (α : Fin r → NNReal) : Finset (Fin r) :=
  univ.filter fun i => 0 < α i

private noncomputable def posCols (β : Fin s → NNReal) : Finset (Fin s) :=
  univ.filter fun j => 0 < β j

/-- Support size used as the well-founded measure for Hall→transport. -/
private noncomputable def transportSupport (α : Fin r → NNReal) (β : Fin s → NNReal) : ℕ :=
  (posRows α).card + (posCols β).card

/-- **Subgoal** (Component 6.1b): neighbors are monotone in the row set. -/
theorem neighbor_mono {I₁ I₂ : Finset (Fin r)} (h : I₁ ⊆ I₂) :
    neighbor x y I₁ ⊆ neighbor x y I₂ :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- **Subgoal** (Component 6.1b): a comparable column sits in the neighbor set. -/
theorem mem_neighbor_of_le (i : Fin r) {j : Fin s} (hle : x i ≤ y j)
    {I : Finset (Fin r)} (hi : i ∈ I) : j ∈ neighbor x y I :=
  mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ j, hle⟩⟩

/-- **Subgoal** (Component 6.1b): demand is monotone in the column set. -/
theorem demand_mono {β : Fin s → NNReal} {J₁ J₂ : Finset (Fin s)} (h : J₁ ⊆ J₂) :
    demand β J₁ ≤ demand β J₂ :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => bot_le

/-- **Subgoal** (Component 6.1b): slack-bounded edge push preserves Hall. -/
theorem hall_after_slack_push {α : Fin r → NNReal} {β : Fin s → NNReal}
    {i : Fin r} {j : Fin s} {δ : NNReal}
    (hxij : x i ≤ y j) (hδα : δ ≤ α i) (hδβ : δ ≤ β j)
    (hHall : ∀ I : Finset (Fin r), supply α I ≤ demand β (neighbor x y I))
    (hSlack : ∀ I : Finset (Fin r), i ∉ I → j ∈ neighbor x y I →
      δ ≤ demand β (neighbor x y I) - supply α I) :
    ∀ I : Finset (Fin r),
      supply (residualα α i δ) I ≤ demand (residualβ β j δ) (neighbor x y I) := by
  intro I
  have hsup :
      supply (residualα α i δ) I =
        supply α I - (if i ∈ I then δ else 0) := by
    classical
    simp only [supply, residualα]
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi, ← sum_erase_add I (fun k => if k = i then α k - δ else α k) hi]
      have hErase :
          (I.erase i).sum (fun k => if k = i then α k - δ else α k) = (I.erase i).sum α :=
        Finset.sum_congr rfl fun k hk => by
          have : k ≠ i := ne_of_mem_erase hk
          simp [this]
      have hI : I.sum α = (I.erase i).sum α + α i := (sum_erase_add I α hi).symm
      have hsum :
          (I.erase i).sum (fun k => if k = i then α k - δ else α k) + (α i - δ) =
            I.sum α - δ := by
        calc
          _ = (I.erase i).sum α + (α i - δ) := by rw [hErase]
          _ = (I.erase i).sum α + α i - δ := (add_tsub_assoc_of_le hδα _).symm
          _ = I.sum α - δ := by rw [← hI]
      simpa [hi] using hsum
    · rw [ite_eq_right hi]
      refine (Finset.sum_congr rfl fun k hk => ?_).trans (tsub_zero _).symm
      have : k ≠ i := fun h => hi (h ▸ hk)
      simp [this]
  have hdem :
      demand (residualβ β j δ) (neighbor x y I) =
        demand β (neighbor x y I) - (if j ∈ neighbor x y I then δ else 0) := by
    classical
    simp only [demand, residualβ]
    by_cases hj : j ∈ neighbor x y I
    · rw [ite_eq_left hj, ← sum_erase_add _ (fun k => if k = j then β k - δ else β k) hj]
      have hErase :
          ((neighbor x y I).erase j).sum (fun k => if k = j then β k - δ else β k) =
            ((neighbor x y I).erase j).sum β :=
        Finset.sum_congr rfl fun k hk => by
          have : k ≠ j := ne_of_mem_erase hk
          simp [this]
      have hJ : (neighbor x y I).sum β = ((neighbor x y I).erase j).sum β + β j :=
        (sum_erase_add _ β hj).symm
      have hsum :
          ((neighbor x y I).erase j).sum (fun k => if k = j then β k - δ else β k) +
              (β j - δ) =
            (neighbor x y I).sum β - δ := by
        calc
          _ = ((neighbor x y I).erase j).sum β + (β j - δ) := by rw [hErase]
          _ = ((neighbor x y I).erase j).sum β + β j - δ := (add_tsub_assoc_of_le hδβ _).symm
          _ = (neighbor x y I).sum β - δ := by rw [← hJ]
      simpa [hj] using hsum
    · rw [ite_eq_right hj]
      refine (Finset.sum_congr rfl fun k hk => ?_).trans (tsub_zero _).symm
      have : k ≠ j := fun h => hj (h ▸ hk)
      simp [this]
  by_cases hi : i ∈ I
  · have hj : j ∈ neighbor x y I := mem_neighbor_of_le (x := x) (y := y) i hxij hi
    rw [hsup, hdem, ite_eq_left hi, ite_eq_left hj]
    exact tsub_le_tsub (hHall I) le_rfl
  · by_cases hj : j ∈ neighbor x y I
    · rw [hsup, hdem, ite_eq_right hi, ite_eq_left hj, tsub_zero]
      have hδ_le_dem : δ ≤ demand β (neighbor x y I) :=
        (hSlack I hi hj).trans tsub_le_self
      exact (le_tsub_iff_right hδ_le_dem).mpr
        ((le_tsub_iff_left (hHall I)).mp (hSlack I hi hj))
    · rw [hsup, hdem, ite_eq_right hi, ite_eq_right hj]
      simpa using hHall I

/-- **Subgoal** (Component 6.1b): assemble one edge push into a residual transport. -/
theorem splitting_transport_step {α : Fin r → NNReal} {β : Fin s → NNReal}
    {i₀ : Fin r} {j₀ : Fin s} {δ : NNReal} (hxij : x i₀ ≤ y j₀) (hδα : δ ≤ α i₀) (hδβ : δ ≤ β j₀)
    {t' : Fin r → Fin s → NNReal}
    (hrow' : ∀ i', ∑ k, t' i' k = residualα α i₀ δ i')
    (hcol' : ∀ j', ∑ k, t' k j' ≤ residualβ β j₀ δ j')
    (hsupport' : ∀ i' j', 0 < t' i' j' → x i' ≤ y j') :
    let t i' j' := (if i' = i₀ ∧ j' = j₀ then δ else 0) + t' i' j'
    (∀ i', ∑ j : Fin s, t i' j = α i') ∧
    (∀ j', ∑ i : Fin r, t i j' ≤ β j') ∧
    (∀ i' j', 0 < t i' j' → x i' ≤ y j') := by
  dsimp only
  refine And.intro ?rows (And.intro ?cols ?support)
  · intro i'
    by_cases hi' : i' = i₀
    · rw [hi']
      have hEdge : ∑ j : Fin s, (if i₀ = i₀ ∧ j = j₀ then δ else 0) = δ := by simp
      rw [Finset.sum_add_distrib, hEdge, hrow' i₀]
      simp [residualα, hδα]
    · have hEdge : ∑ j : Fin s, (if i' = i₀ ∧ j = j₀ then δ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi']
      simp [hi', hEdge, hrow', residualα]
  · intro j'
    by_cases hj' : j' = j₀
    · rw [hj']
      have hEdge : ∑ i : Fin r, (if i = i₀ ∧ j₀ = j₀ then δ else 0) = δ := by simp
      rw [Finset.sum_add_distrib, hEdge]
      exact le_trans (add_le_add_right (hcol' j₀) δ) (by simp [residualβ, hδβ])
    · have hEdge : ∑ i : Fin r, (if i = i₀ ∧ j' = j₀ then δ else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hj']
      rw [Finset.sum_add_distrib, hEdge, zero_add]
      exact le_trans (hcol' j') (by simp [residualβ, hj'])
  · intro i' j' ht
    by_cases ht' : 0 < t' i' j'
    · exact hsupport' i' j' ht'
    · have hδpos : 0 < (if i' = i₀ ∧ j' = j₀ then δ else 0) := by simpa [ht', add_zero] using ht
      have hi' : i' = i₀ := by
        by_contra h
        have : (if i' = i₀ ∧ j' = j₀ then δ else 0) = 0 := by simp [h]
        exact not_lt.mpr (by simpa [this]) hδpos
      have hj' : j' = j₀ := by
        by_contra h
        have : (if i' = i₀ ∧ j' = j₀ then δ else 0) = 0 := by simp [h, hi']
        exact not_lt.mpr (by simpa [this]) hδpos
      simpa [hi', hj'] using hxij

/-- Zero-out rows outside `I₀` / columns outside `N₀`. -/
private noncomputable def blockα (α : Fin r → NNReal) (I₀ : Finset (Fin r)) : Fin r → NNReal :=
  fun i => if i ∈ I₀ then α i else 0

private noncomputable def blockβ (β : Fin s → NNReal) (N₀ : Finset (Fin s)) : Fin s → NNReal :=
  fun j => if j ∈ N₀ then β j else 0

private noncomputable def complα (α : Fin r → NNReal) (I₀ : Finset (Fin r)) : Fin r → NNReal :=
  fun i => if i ∈ I₀ then 0 else α i

private noncomputable def complβ (β : Fin s → NNReal) (N₀ : Finset (Fin s)) : Fin s → NNReal :=
  fun j => if j ∈ N₀ then 0 else β j

/-- **Subgoal** (Component 6.1b): Hall on the left block of a tight cut. -/
theorem hall_of_tight_left {α : Fin r → NNReal} {β : Fin s → NNReal}
    (I₀ : Finset (Fin r))
    (hHall : ∀ I : Finset (Fin r), supply α I ≤ demand β (neighbor x y I)) :
    let N₀ := neighbor x y I₀
    ∀ J, supply (blockα α I₀) J ≤ demand (blockβ β N₀) (neighbor x y J) := by
  intro N₀ J
  have hsup : supply (blockα α I₀) J = supply α (J ∩ I₀) := by
    simp only [supply, blockα]
    symm
    rw [← filter_mem_eq_inter, sum_filter]
  have hdem : demand (blockβ β N₀) (neighbor x y J) = demand β (neighbor x y J ∩ N₀) := by
    simp only [demand, blockβ]
    symm
    rw [← filter_mem_eq_inter, sum_filter]
  have hN : neighbor x y (J ∩ I₀) ⊆ neighbor x y J ∩ N₀ := by
    intro j hj
    rcases mem_biUnion.mp hj with ⟨i, hi, hj'⟩
    exact mem_inter.mpr
      ⟨mem_neighbor_of_le (x := x) (y := y) i (mem_filter.mp hj').2 (mem_inter.mp hi).1,
        mem_neighbor_of_le (x := x) (y := y) i (mem_filter.mp hj').2 (mem_inter.mp hi).2⟩
  rw [hsup, hdem]
  exact (hHall (J ∩ I₀)).trans (demand_mono hN)

/-- **Subgoal** (Component 6.1b): Hall on the right block of a tight cut. -/
theorem hall_of_tight_right {α : Fin r → NNReal} {β : Fin s → NNReal}
    (I₀ : Finset (Fin r))
    (hHall : ∀ I : Finset (Fin r), supply α I ≤ demand β (neighbor x y I))
    (htight : supply α I₀ = demand β (neighbor x y I₀)) :
    let N₀ := neighbor x y I₀
    ∀ J, supply (complα α I₀) J ≤ demand (complβ β N₀) (neighbor x y J) := by
  intro N₀ J
  let K := J \ I₀
  have hsup : supply (complα α I₀) J = supply α K := by
    simp only [supply, complα, K]
    calc
      J.sum (fun i => if i ∈ I₀ then (0 : NNReal) else α i) =
          J.sum (fun i => if i ∉ I₀ then α i else 0) :=
        sum_congr rfl fun i _ => by by_cases h : i ∈ I₀ <;> simp [h]
      _ = (J.filter (· ∉ I₀)).sum α := by rw [← sum_filter]
      _ = (J \ I₀).sum α := by rw [← sdiff_eq_filter]
  have hdem : demand (complβ β N₀) (neighbor x y J) = demand β (neighbor x y J \ N₀) := by
    simp only [demand, complβ]
    calc
      (neighbor x y J).sum (fun j => if j ∈ N₀ then (0 : NNReal) else β j) =
          (neighbor x y J).sum (fun j => if j ∉ N₀ then β j else 0) :=
        sum_congr rfl fun j _ => by by_cases h : j ∈ N₀ <;> simp [h]
      _ = ((neighbor x y J).filter (· ∉ N₀)).sum β := by rw [← sum_filter]
      _ = (neighbor x y J \ N₀).sum β := by rw [← sdiff_eq_filter]
  have hNK : neighbor x y (I₀ ∪ K) = N₀ ∪ neighbor x y K := by
    ext j
    constructor
    · intro hj
      rcases mem_biUnion.mp hj with ⟨i, hi, hj'⟩
      rcases mem_union.mp hi with hI | hK
      · exact mem_union_left _ (mem_neighbor_of_le (x := x) (y := y) i (mem_filter.mp hj').2 hI)
      · exact mem_union_right _ (mem_neighbor_of_le (x := x) (y := y) i (mem_filter.mp hj').2 hK)
    · intro hj
      rcases mem_union.mp hj with hN | hK
      · rcases mem_biUnion.mp hN with ⟨i, hI, hj'⟩
        exact mem_biUnion.mpr ⟨i, mem_union_left _ hI, hj'⟩
      · rcases mem_biUnion.mp hK with ⟨i, hK', hj'⟩
        exact mem_biUnion.mpr ⟨i, mem_union_right _ hK', hj'⟩
  have hdisj : Disjoint I₀ K := disjoint_sdiff
  have hHallIK := hHall (I₀ ∪ K)
  have hsupIK : supply α (I₀ ∪ K) = supply α I₀ + supply α K := sum_union hdisj
  have hdemIK :
      demand β (neighbor x y (I₀ ∪ K)) =
        demand β N₀ + demand β (neighbor x y K \ N₀) := by
    rw [hNK]
    simp only [demand]
    have hEq : N₀ ∪ neighbor x y K = N₀ ∪ (neighbor x y K \ N₀) :=
      union_sdiff_self_eq_union.symm
    rw [hEq, sum_union (disjoint_sdiff (s := N₀) (t := neighbor x y K))]
  have hNsub : neighbor x y K \ N₀ ⊆ neighbor x y J \ N₀ :=
    sdiff_subset_sdiff (neighbor_mono (x := x) (y := y) (show K ⊆ J from sdiff_subset)) Subset.rfl
  rw [hsup, hdem]
  have hle :
      supply α I₀ + supply α K ≤ demand β N₀ + demand β (neighbor x y K \ N₀) := by
    simpa [hsupIK, hdemIK] using hHallIK
  have : supply α K ≤ demand β (neighbor x y K \ N₀) := by
    rw [htight] at hle
    exact le_of_add_le_add_left hle
  exact this.trans (demand_mono hNsub)

/-- **Subgoal** (Component 6.1b): exhausting a row or column drops support. -/
theorem transportSupport_exhaust_lt {α : Fin r → NNReal} {β : Fin s → NNReal}
    {i : Fin r} {j : Fin s} {δ : NNReal}
    (hδpos : 0 < δ) (hδα : δ ≤ α i) (hδβ : δ ≤ β j)
    (hexhaust : δ = α i ∨ δ = β j) :
    transportSupport (residualα α i δ) (residualβ β j δ) < transportSupport α β := by
  classical
  rcases hexhaust with hA | hB
  · have hi0 : residualα α i δ i = 0 := by simp [residualα, hA]
    have hpos : i ∈ posRows α :=
      mem_filter.mpr ⟨mem_univ i, lt_of_lt_of_le hδpos hδα⟩
    have hsub : posRows (residualα α i δ) ⊆ (posRows α).erase i := by
      intro k hk
      have hkpos : 0 < residualα α i δ k := (mem_filter.mp hk).2
      by_cases hk_i : k = i
      · subst hk_i; simp [residualα, hA] at hkpos
      · have : 0 < α k := by simpa [residualα, hk_i] using hkpos
        exact mem_erase.mpr ⟨hk_i, mem_filter.mpr ⟨mem_univ k, this⟩⟩
    have hrows :
        (posRows (residualα α i δ)).card < (posRows α).card :=
      (card_le_card hsub).trans_lt <| by
        rw [card_erase_of_mem hpos]
        exact Nat.pred_lt (ne_of_gt (card_pos.mpr ⟨i, hpos⟩))
    have hcols :
        (posCols (residualβ β j δ)).card ≤ (posCols β).card := by
      refine card_le_card ?_
      intro k hk
      have hkpos : 0 < residualβ β j δ k := (mem_filter.mp hk).2
      have : 0 < β k := by
        by_cases hk_j : k = j
        · subst hk_j; exact lt_of_lt_of_le hδpos hδβ
        · simpa [residualβ, hk_j] using hkpos
      exact mem_filter.mpr ⟨mem_univ k, this⟩
    simpa [transportSupport] using Nat.add_lt_add_of_lt_of_le hrows hcols
  · have hj0 : residualβ β j δ j = 0 := by simp [residualβ, hB]
    have hpos : j ∈ posCols β :=
      mem_filter.mpr ⟨mem_univ j, lt_of_lt_of_le hδpos hδβ⟩
    have hsub : posCols (residualβ β j δ) ⊆ (posCols β).erase j := by
      intro k hk
      have hkpos : 0 < residualβ β j δ k := (mem_filter.mp hk).2
      by_cases hk_j : k = j
      · subst hk_j; simp [residualβ, hB] at hkpos
      · have : 0 < β k := by simpa [residualβ, hk_j] using hkpos
        exact mem_erase.mpr ⟨hk_j, mem_filter.mpr ⟨mem_univ k, this⟩⟩
    have hcols :
        (posCols (residualβ β j δ)).card < (posCols β).card :=
      (card_le_card hsub).trans_lt <| by
        rw [card_erase_of_mem hpos]
        exact Nat.pred_lt (ne_of_gt (card_pos.mpr ⟨j, hpos⟩))
    have hrows :
        (posRows (residualα α i δ)).card ≤ (posRows α).card := by
      refine card_le_card ?_
      intro k hk
      have hkpos : 0 < residualα α i δ k := (mem_filter.mp hk).2
      have : 0 < α k := by
        by_cases hk_i : k = i
        · subst hk_i; exact lt_of_lt_of_le hδpos hδα
        · simpa [residualα, hk_i] using hkpos
      exact mem_filter.mpr ⟨mem_univ k, this⟩
    simpa [transportSupport] using Nat.add_lt_add_of_le_of_lt hrows hcols

/-- **Subgoal** (Component 6.1b): each side of a nontrivial tight cut has smaller support. -/
theorem transportSupport_tight_lt {α : Fin r → NNReal} {β : Fin s → NNReal}
    (I₀ : Finset (Fin r))
    (hI₀ne : I₀.Nonempty) (hI₀ne_univ : I₀ ≠ univ)
    (hposI : ∃ i ∈ I₀, 0 < α i) (hposC : ∃ i, i ∉ I₀ ∧ 0 < α i)
    (hposN : ∃ j ∈ neighbor x y I₀, 0 < β j) :
    transportSupport (blockα α I₀) (blockβ β (neighbor x y I₀)) < transportSupport α β ∧
      transportSupport (complα α I₀) (complβ β (neighbor x y I₀)) < transportSupport α β := by
  classical
  let N₀ := neighbor x y I₀
  constructor
  · -- left block misses a positive complement row
    obtain ⟨iC, hiC, hαC⟩ := hposC
    have hrows :
        (posRows (blockα α I₀)).card < (posRows α).card := by
      have hsub : posRows (blockα α I₀) ⊆ (posRows α).erase iC := by
        intro k hk
        have hkpos : 0 < blockα α I₀ k := (mem_filter.mp hk).2
        have hkI : k ∈ I₀ := by
          by_contra h; simp [blockα, h] at hkpos
        have : 0 < α k := by simpa [blockα, hkI] using hkpos
        have hkne : k ≠ iC := fun h => hiC (h ▸ hkI)
        exact mem_erase.mpr ⟨hkne, mem_filter.mpr ⟨mem_univ k, this⟩⟩
      have hmem : iC ∈ posRows α := mem_filter.mpr ⟨mem_univ iC, hαC⟩
      exact (card_le_card hsub).trans_lt <| by
        rw [card_erase_of_mem hmem]
        exact Nat.pred_lt (ne_of_gt (card_pos.mpr ⟨iC, hmem⟩))
    have hcols :
        (posCols (blockβ β N₀)).card ≤ (posCols β).card := by
      refine card_le_card ?_
      intro j hj
      have : 0 < blockβ β N₀ j := (mem_filter.mp hj).2
      have hjN : j ∈ N₀ := by by_contra h; simp [blockβ, h] at this
      have : 0 < β j := by simpa [blockβ, hjN] using this
      exact mem_filter.mpr ⟨mem_univ j, this⟩
    simpa [transportSupport, N₀] using Nat.add_lt_add_of_lt_of_le hrows hcols
  · -- right block misses a positive I₀ row
    obtain ⟨iI, hiI, hαI⟩ := hposI
    have hrows :
        (posRows (complα α I₀)).card < (posRows α).card := by
      have hsub : posRows (complα α I₀) ⊆ (posRows α).erase iI := by
        intro k hk
        have hkpos : 0 < complα α I₀ k := (mem_filter.mp hk).2
        have hkI : k ∉ I₀ := by
          by_contra h; simp [complα, h] at hkpos
        have : 0 < α k := by simpa [complα, hkI] using hkpos
        have hkne : k ≠ iI := fun h => hkI (h ▸ hiI)
        exact mem_erase.mpr ⟨hkne, mem_filter.mpr ⟨mem_univ k, this⟩⟩
      have hmem : iI ∈ posRows α := mem_filter.mpr ⟨mem_univ iI, hαI⟩
      exact (card_le_card hsub).trans_lt <| by
        rw [card_erase_of_mem hmem]
        exact Nat.pred_lt (ne_of_gt (card_pos.mpr ⟨iI, hmem⟩))
    have hcols :
        (posCols (complβ β N₀)).card ≤ (posCols β).card := by
      refine card_le_card ?_
      intro j hj
      have : 0 < complβ β N₀ j := (mem_filter.mp hj).2
      have hjN : j ∉ N₀ := by by_contra h; simp [complβ, h] at this
      have : 0 < β j := by simpa [complβ, hjN] using this
      exact mem_filter.mpr ⟨mem_univ j, this⟩
    simpa [transportSupport, N₀] using Nat.add_lt_add_of_lt_of_le hrows hcols

/-- **Subgoal** (Component 6.1b): combine complementary block transports. -/
theorem transport_of_blocks {α : Fin r → NNReal} {β : Fin s → NNReal}
    (I₀ : Finset (Fin r))
    {t₁ t₂ : Fin r → Fin s → NNReal}
    (hr₁ : ∀ i, ∑ j, t₁ i j = blockα α I₀ i)
    (hc₁ : ∀ j, ∑ i, t₁ i j ≤ blockβ β (neighbor x y I₀) j)
    (hs₁ : ∀ i j, 0 < t₁ i j → x i ≤ y j)
    (hr₂ : ∀ i, ∑ j, t₂ i j = complα α I₀ i)
    (hc₂ : ∀ j, ∑ i, t₂ i j ≤ complβ β (neighbor x y I₀) j)
    (hs₂ : ∀ i j, 0 < t₂ i j → x i ≤ y j) :
    let t i j := t₁ i j + t₂ i j
    (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
        (∀ i j, 0 < t i j → x i ≤ y j) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [sum_add_distrib, hr₁ i, hr₂ i]
    by_cases hi : i ∈ I₀ <;> simp [blockα, complα, hi]
  · intro j
    rw [sum_add_distrib]
    by_cases hj : j ∈ neighbor x y I₀
    · have h2 : ∑ i, t₂ i j ≤ 0 := by
        simpa [complβ, hj] using hc₂ j
      have h2' : ∑ i, t₂ i j = 0 := le_antisymm h2 bot_le
      have h1 : ∑ i, t₁ i j ≤ β j := by
        have := hc₁ j
        simpa [blockβ, hj] using this
      simpa [h2'] using h1
    · have h1 : ∑ i, t₁ i j ≤ 0 := by
        simpa [blockβ, hj] using hc₁ j
      have h1' : ∑ i, t₁ i j = 0 := le_antisymm h1 bot_le
      have h2 : ∑ i, t₂ i j ≤ β j := by
        simpa [complβ, hj] using hc₂ j
      simpa [h1'] using h2
  · intro i j ht
    have hcases : 0 < t₁ i j ∨ 0 < t₂ i j := by
      by_contra h
      push Not at h
      have : t₁ i j + t₂ i j = 0 :=
        add_eq_zero.mpr ⟨le_antisymm h.1 bot_le, le_antisymm h.2 bot_le⟩
      exact absurd ht (by simpa [this] using lt_irrefl (0 : NNReal))
    rcases hcases with h | h
    · exact hs₁ i j h
    · exact hs₂ i j h

/-- **Subgoal** (Component 6.1b): Hall supply–demand ⇒ nonnegative transport matrix. -/
theorem transport_of_hall_from_hall {α : Fin r → NNReal} {β : Fin s → NNReal}
    (hHall : ∀ I : Finset (Fin r), supply α I ≤ demand β (neighbor x y I)) :
    ∃ t : Fin r → Fin s → NNReal,
      (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
      (∀ i j, 0 < t i j → x i ≤ y j) := by
  classical
  refine Nat.strongRecOn (transportSupport α β)
    (motive := fun m =>
      ∀ (α' : Fin r → NNReal) (β' : Fin s → NNReal),
        transportSupport α' β' = m →
          (∀ I, supply α' I ≤ demand β' (neighbor x y I)) →
            ∃ t : Fin r → Fin s → NNReal,
              (∀ i, ∑ j, t i j = α' i) ∧
                (∀ j, ∑ i, t i j ≤ β' j) ∧
                  (∀ i j, 0 < t i j → x i ≤ y j))
    (fun m ih α' β' hm hHall' => by
      by_cases hα : ∀ i₀, α' i₀ = 0
      · refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
        · intro iRow; simpa [hα iRow] using Finset.sum_const_zero
        · intro; simpa using Finset.sum_const_zero
        · intro _ _ h; exact (not_lt.mpr bot_le h).elim
      · obtain ⟨iRec, hi⟩ := not_forall.mp hα
        have hiPos : 0 < α' iRec := pos_iff_ne_zero.mpr hi
        have hHall_i := hHall' ({iRec} : Finset (Fin r))
        have hsup_i : supply α' ({iRec} : Finset (Fin r)) = α' iRec := by simp [supply]
        have hex : ∃ j : Fin s, x iRec ≤ y j ∧ 0 < β' j := by
          by_contra hall
          have hβzero : ∀ j ∈ neighbor x y {iRec}, β' j = 0 := fun j hj => by
            have hxij : x iRec ≤ y j := by
              rcases mem_biUnion.mp hj with ⟨i', hi', hj'⟩
              have : i' = iRec := mem_singleton.mp hi'
              subst this
              exact (mem_filter.mp hj').2
            exact le_antisymm (le_of_not_gt fun hβ => hall ⟨j, hxij, hβ⟩) bot_le
          have hzero : demand β' (neighbor x y {iRec}) = 0 :=
            Finset.sum_eq_zero fun j hj => hβzero j hj
          have : α' iRec ≤ 0 := by simpa [hsup_i, hzero] using hHall_i
          exact not_le_of_gt hiPos this
        obtain ⟨jRec, hxij, hβj⟩ := hex
        let bad : Finset (Finset (Fin r)) :=
          univ.filter fun I => iRec ∉ I ∧ jRec ∈ neighbor x y I
        let slack : Finset (Fin r) → NNReal := fun I =>
          demand β' (neighbor x y I) - supply α' I
        let δ₀ : NNReal := min (α' iRec) (β' jRec)
        have hδ₀pos : 0 < δ₀ := lt_min hiPos hβj
        -- Push as much as slack allows, up to δ₀.
        let δ : NNReal :=
          if hbad : bad.Nonempty then min δ₀ (bad.inf' hbad slack) else δ₀
        have hδ_le_δ₀ : δ ≤ δ₀ := by
          by_cases hbad : bad.Nonempty <;> simp [δ, hbad, min_le_left]
        have hδα : δ ≤ α' iRec := hδ_le_δ₀.trans (min_le_left _ _)
        have hδβ : δ ≤ β' jRec := hδ_le_δ₀.trans (min_le_right _ _)
        have hSlack : ∀ I, iRec ∉ I → jRec ∈ neighbor x y I → δ ≤ slack I := by
          intro I hI hj
          have hmem : I ∈ bad := mem_filter.mpr ⟨mem_univ I, hI, hj⟩
          by_cases hbad : bad.Nonempty
          · have : δ = min δ₀ (bad.inf' hbad slack) := by simp [δ, hbad]
            exact (this ▸ min_le_right _ _).trans (Finset.inf'_le slack hmem)
          · exact (hbad ⟨I, hmem⟩).elim
        by_cases hδpos : 0 < δ
        · -- Positive push.
          have hHall'' :=
            hall_after_slack_push (x := x) (y := y) (α := α') (β := β')
              (i := iRec) (j := jRec) (δ := δ) hxij hδα hδβ hHall' hSlack
          let αR := residualα α' iRec δ
          let βR := residualβ β' jRec δ
          by_cases hexhaust : δ = α' iRec ∨ δ = β' jRec
          · -- Exhausting push: support drops, recurse once.
            have hm' : transportSupport αR βR < m := by
              have := transportSupport_exhaust_lt (α := α') (β := β')
                (i := iRec) (j := jRec) (δ := δ) hδpos hδα hδβ hexhaust
              simpa [αR, βR, hm] using this
            obtain ⟨t', hr', hc', hs'⟩ := ih _ hm' αR βR rfl hHall''
            refine ⟨fun i' j' => (if i' = iRec ∧ j' = jRec then δ else 0) + t' i' j', ?_⟩
            exact splitting_transport_step (x := x) (y := y) hxij hδα hδβ hr' hc' hs'
          · -- Partial push: residual has a tight cut; split it.
            have hbad : bad.Nonempty := by
              by_contra h
              have hδeq : δ = δ₀ := by simp [δ, h]
              have : δ = α' iRec ∨ δ = β' jRec := by
                rw [hδeq]
                exact Or.elim (le_total (α' iRec) (β' jRec))
                  (fun h => Or.inl (min_eq_left h))
                  (fun h => Or.inr (min_eq_right h))
              exact hexhaust this
            have hδeq : δ = min δ₀ (bad.inf' hbad slack) := by simp [δ, hbad]
            have hinf_lt : bad.inf' hbad slack < δ₀ := by
              have : ¬ δ₀ ≤ bad.inf' hbad slack := by
                intro hle
                have hδ0 : δ = δ₀ := by rw [hδeq, min_eq_left hle]
                have : δ = α' iRec ∨ δ = β' jRec := by
                  rw [hδ0]
                  exact Or.elim (le_total (α' iRec) (β' jRec))
                    (fun h => Or.inl (min_eq_left h))
                    (fun h => Or.inr (min_eq_right h))
                exact hexhaust this
              exact lt_of_not_ge this
            have hδ_inf : δ = bad.inf' hbad slack := by
              rw [hδeq, min_eq_right (le_of_lt hinf_lt)]
            obtain ⟨I₀, hI₀mem, hI₀eq⟩ := bad.exists_mem_eq_inf' hbad slack
            have hI₀ : iRec ∉ I₀ ∧ jRec ∈ neighbor x y I₀ := (mem_filter.mp hI₀mem).2
            have hslack : slack I₀ = δ := by simpa [hδ_inf] using hI₀eq.symm
            have hj : jRec ∈ neighbor x y I₀ := hI₀.2
            have hi : iRec ∉ I₀ := hI₀.1
            have hsupR : supply αR I₀ = supply α' I₀ := by
              simp only [supply, αR, residualα]
              refine sum_congr rfl fun k hk => ?_
              have : k ≠ iRec := fun h => hi (h ▸ hk)
              simp [this]
            have hdemR :
                demand βR (neighbor x y I₀) = demand β' (neighbor x y I₀) - δ := by
              simp only [demand, βR, residualβ]
              rw [← sum_erase_add _ (fun k => if k = jRec then β' k - δ else β' k) hj]
              simp only [↓reduceIte, ite_eq_left hj]
              have hErase :
                  ((neighbor x y I₀).erase jRec).sum
                      (fun k => if k = jRec then β' k - δ else β' k) =
                    ((neighbor x y I₀).erase jRec).sum β' :=
                sum_congr rfl fun k hk => by
                  have : k ≠ jRec := ne_of_mem_erase hk
                  simp [this]
              have hJ :
                  (neighbor x y I₀).sum β' =
                    ((neighbor x y I₀).erase jRec).sum β' + β' jRec :=
                (sum_erase_add _ β' hj).symm
              rw [hErase, (add_tsub_assoc_of_le hδβ _).symm, ← hJ]
            have heq : supply α' I₀ + δ = demand β' (neighbor x y I₀) := by
              convert add_tsub_cancel_of_le (hHall' I₀) using 2
              exact hslack.symm
            have htightR : supply αR I₀ = demand βR (neighbor x y I₀) := by
              rw [hsupR, hdemR]
              exact eq_tsub_of_add_eq heq
            -- Residual still has positive mass on both sides of the cut.
            have hδ_lt_α : δ < α' iRec := lt_of_le_of_ne hδα fun h => hexhaust (Or.inl h)
            have hδ_lt_β : δ < β' jRec := lt_of_le_of_ne hδβ fun h => hexhaust (Or.inr h)
            have hI₀ne : I₀.Nonempty := by
              refine nonempty_of_ne_empty ?_
              intro hEmpty
              have : jRec ∈ neighbor x y (∅ : Finset (Fin r)) := by simpa [hEmpty] using hj
              simpa [neighbor] using this
            have hI₀ne_univ : I₀ ≠ univ := fun hU => hi (by simp [hU])
            have hposI : ∃ i ∈ I₀, 0 < αR i := by
              by_contra hall
              have hα0 : ∀ i ∈ I₀, αR i = 0 := fun i hIi =>
                le_antisymm (le_of_not_gt fun h => hall ⟨i, hIi, h⟩) bot_le
              have hsup0 : supply αR I₀ = 0 := sum_eq_zero fun i hIi => hα0 i hIi
              have hdemδ : demand β' (neighbor x y I₀) = δ := by
                have heq' := heq
                rw [← hsupR, hsup0, zero_add] at heq'
                exact heq'.symm
              have hβle : β' jRec ≤ δ :=
                (single_le_sum (fun _ _ => bot_le) hj).trans (le_of_eq hdemδ)
              exact not_lt.mpr hβle hδ_lt_β
            have hposC : ∃ i, i ∉ I₀ ∧ 0 < αR i :=
              ⟨iRec, hi, by simp [αR, residualα, hδ_lt_α]⟩
            have hposN : ∃ j ∈ neighbor x y I₀, 0 < βR j :=
              ⟨jRec, hj, by simp [βR, residualβ, hδ_lt_β]⟩
            obtain ⟨hm₁, hm₂⟩ :=
              transportSupport_tight_lt (x := x) (y := y) (α := αR) (β := βR) I₀
                hI₀ne hI₀ne_univ hposI hposC hposN
            -- Support of residual equals original (partial push), so pieces are < m.
            have hsupEq : transportSupport αR βR = transportSupport α' β' := by
              have hrows : posRows αR = posRows α' := by
                ext k
                simp only [posRows, mem_filter, mem_univ, true_and, αR, residualα]
                by_cases hk : k = iRec
                · rw [hk, ite_eq_left rfl]
                  exact ⟨fun h => lt_of_lt_of_le h tsub_le_self,
                    fun _ => tsub_pos_of_lt hδ_lt_α⟩
                · simp [hk]
              have hcols : posCols βR = posCols β' := by
                ext k
                simp only [posCols, mem_filter, mem_univ, true_and, βR, residualβ]
                by_cases hk : k = jRec
                · rw [hk, ite_eq_left rfl]
                  exact ⟨fun h => lt_of_lt_of_le h tsub_le_self,
                    fun _ => tsub_pos_of_lt hδ_lt_β⟩
                · simp [hk]
              simp [transportSupport, hrows, hcols]
            have hm₁' : transportSupport (blockα αR I₀) (blockβ βR (neighbor x y I₀)) < m := by
              simpa [hm, hsupEq] using hm₁
            have hm₂' : transportSupport (complα αR I₀) (complβ βR (neighbor x y I₀)) < m := by
              simpa [hm, hsupEq] using hm₂
            obtain ⟨t₁, hr₁, hc₁, hs₁⟩ :=
              ih _ hm₁' (blockα αR I₀) (blockβ βR (neighbor x y I₀)) rfl
                (hall_of_tight_left (x := x) (y := y) I₀ hHall'')
            obtain ⟨t₂, hr₂, hc₂, hs₂⟩ :=
              ih _ hm₂' (complα αR I₀) (complβ βR (neighbor x y I₀)) rfl
                (hall_of_tight_right (x := x) (y := y) I₀ hHall'' htightR)
            let tR i j := t₁ i j + t₂ i j
            have hR :=
              transport_of_blocks (x := x) (y := y) (α := αR) (β := βR) I₀
                hr₁ hc₁ hs₁ hr₂ hc₂ hs₂
            refine ⟨fun i' j' => (if i' = iRec ∧ j' = jRec then δ else 0) + tR i' j', ?_⟩
            exact splitting_transport_step (x := x) (y := y) hxij hδα hδβ
              hR.1 hR.2.1 hR.2.2
        · -- δ = 0 ⇒ tight cut on the original instance.
          have hδ0 : δ = 0 := le_antisymm (le_of_not_gt hδpos) bot_le
          have hbad : bad.Nonempty := by
            by_contra h
            have hδeq : δ = δ₀ := by simp [δ, h]
            have hδ₀0 : δ₀ = 0 := hδeq.symm.trans hδ0
            exact absurd hδ₀pos (hδ₀0 ▸ lt_irrefl (0 : NNReal))
          have hinf0 : bad.inf' hbad slack = 0 := by
            have hδeq : δ = min δ₀ (bad.inf' hbad slack) := by simp [δ, hbad]
            have : min δ₀ (bad.inf' hbad slack) = 0 := by simpa [hδ0] using hδeq.symm
            exact (min_eq_bot.mp this).resolve_left (ne_of_gt hδ₀pos)
          obtain ⟨I₀, hI₀mem, hI₀eq⟩ := bad.exists_mem_eq_inf' hbad slack
          have hI₀ : iRec ∉ I₀ ∧ jRec ∈ neighbor x y I₀ := (mem_filter.mp hI₀mem).2
          have htight : supply α' I₀ = demand β' (neighbor x y I₀) := by
            have hslack0 : slack I₀ = 0 := by simpa [hinf0] using hI₀eq.symm
            exact le_antisymm (hHall' I₀)
              (tsub_eq_zero_iff_le.mp (by simpa [slack] using hslack0))
          have hI₀ne : I₀.Nonempty := by
            refine nonempty_of_ne_empty ?_
            intro hEmpty
            have : jRec ∈ neighbor x y (∅ : Finset (Fin r)) := by simpa [hEmpty] using hI₀.2
            simpa [neighbor] using this
          have hI₀ne_univ : I₀ ≠ univ := by
            intro hU
            exact hI₀.1 (by simp [hU])
          have hposI : ∃ i ∈ I₀, 0 < α' i := by
            by_contra hall
            have hα0 : ∀ i ∈ I₀, α' i = 0 := fun i hi =>
              le_antisymm (le_of_not_gt fun h => hall ⟨i, hi, h⟩) bot_le
            have hsup0 : supply α' I₀ = 0 :=
              sum_eq_zero fun i hi => hα0 i hi
            have hdem0 : demand β' (neighbor x y I₀) = 0 := by simpa [hsup0] using htight.symm
            have hβ0 : β' jRec = 0 :=
              (sum_eq_zero_iff_of_nonneg fun _ _ => bot_le).mp hdem0 jRec hI₀.2
            exact absurd hβj (by simpa [hβ0] using lt_irrefl (0 : NNReal))
          have hposC : ∃ i, i ∉ I₀ ∧ 0 < α' i := ⟨iRec, hI₀.1, hiPos⟩
          have hposN : ∃ j ∈ neighbor x y I₀, 0 < β' j := ⟨jRec, hI₀.2, hβj⟩
          obtain ⟨hm₁, hm₂⟩ :=
            transportSupport_tight_lt (x := x) (y := y) (α := α') (β := β') I₀
              hI₀ne hI₀ne_univ hposI hposC hposN
          have hm₁' : transportSupport (blockα α' I₀) (blockβ β' (neighbor x y I₀)) < m := by
            simpa [hm] using hm₁
          have hm₂' : transportSupport (complα α' I₀) (complβ β' (neighbor x y I₀)) < m := by
            simpa [hm] using hm₂
          obtain ⟨t₁, hr₁, hc₁, hs₁⟩ :=
            ih _ hm₁' (blockα α' I₀) (blockβ β' (neighbor x y I₀)) rfl
              (hall_of_tight_left (x := x) (y := y) I₀ hHall')
          obtain ⟨t₂, hr₂, hc₂, hs₂⟩ :=
            ih _ hm₂' (complα α' I₀) (complβ β' (neighbor x y I₀)) rfl
              (hall_of_tight_right (x := x) (y := y) I₀ hHall' htight)
          refine ⟨fun i j => t₁ i j + t₂ i j, ?_⟩
          exact transport_of_blocks (x := x) (y := y) (α := α') (β := β') I₀
            hr₁ hc₁ hs₁ hr₂ hc₂ hs₂)
    α β rfl hHall

/-- **Subgoal** (Component 6.1b): transport matrix from Scott-open majorization via Hall. -/
theorem transport_of_hall {α : Fin r → NNReal} {β : Fin s → NNReal}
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
