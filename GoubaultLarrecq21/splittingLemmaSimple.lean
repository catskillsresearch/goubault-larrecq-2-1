/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation
public import GoubaultLarrecq21.ennrealEqAddTsubOfAddEq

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
  have hJzero : ∑ j ∈ J, (β j : ℝ≥0∞) * dirac (y j) U = 0 :=
    Finset.sum_eq_zero fun j hj => hJterm j hj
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

private noncomputable def posRows (α : Fin r → NNReal) : Finset (Fin r) :=
  univ.filter fun i => 0 < α i

private noncomputable def posCols (β : Fin s → NNReal) : Finset (Fin s) :=
  univ.filter fun j => 0 < β j

private noncomputable def transportMeasure (α : Fin r → NNReal) (β : Fin s → NNReal) : ℕ :=
  (posRows α).card + (posCols β).card

private noncomputable def residualα (α : Fin r → NNReal) (i : Fin r) (δ : NNReal) : Fin r → NNReal :=
  fun k => if k = i then α k - δ else α k

private noncomputable def residualβ (β : Fin s → NNReal) (j : Fin s) (δ : NNReal) : Fin s → NNReal :=
  fun k => if k = j then β k - δ else β k

private theorem dirac_le_of_elem_le {xi yj : D} (h : xi ≤ yj) (U : ScottOpen D) :
    dirac xi U ≤ dirac yj U := by
  rw [dirac.apply_eq, dirac.apply_eq]
  split_ifs with hxi hyj
  · exact le_rfl
  · exact absurd (U.isUpper h hxi) hyj
  · exact bot_le
  · exact le_rfl

private theorem diracSum_mono_of_subset {ι : Type*} [Fintype ι]
    (f : ι → ℝ≥0∞) (g : ι → D) {U V : ScottOpen D} (hUV : U.carrier ⊆ V.carrier) :
    ∑ k : ι, f k * dirac (g k) U ≤ ∑ k : ι, f k * dirac (g k) V := by
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hkU : g k ∈ U.carrier <;> by_cases hkV : g k ∈ V.carrier <;>
    rw [dirac.apply_eq, dirac.apply_eq] <;> simp [hkU, hkV]
  exact absurd hkU (fun hk => hkV (hUV hk))

private theorem diracSum_residualα_eq {α : Fin r → NNReal} {i : Fin r} {δ : NNReal}
    (U : ScottOpen D) (hxi : x i ∉ U) :
    ∑ i' : Fin r, ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') U =
      ∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U := by
  have hxc : x i ∉ U.carrier := hxi
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases hi : i' = i
  · subst hi
    simp [residualα, dirac.apply_eq, hxc]
  · simp [residualα, hi, dirac.apply_eq]

private theorem diracSum_residualα_sub {α : Fin r → NNReal} {i : Fin r} {δ : NNReal} (hδα : δ ≤ α i)
    (U : ScottOpen D) (hxi : x i ∈ U) :
    ∑ i' : Fin r, ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') U =
      (∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U) - (δ : ℝ≥0∞) := by
  classical
  have hxc : x i ∈ U.carrier := hxi
  let fα i' := (α i' : ℝ≥0∞) * dirac (x i') U
  let fres i' := ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') U
  have hsumFresh :
      ∑ i' ∈ univ, fres i' = ∑ i' ∈ univ.erase i, fres i' + fres i :=
    (Finset.sum_erase_add univ fres (mem_univ i)).symm
  have h_erase :
      ∑ i' ∈ univ.erase i, fres i' = ∑ i' ∈ univ.erase i, fα i' :=
    Finset.sum_congr rfl fun i' hi' => by
      simp [fres, fα, residualα, (Finset.ne_of_mem_erase hi'), dirac.apply_eq]
  have hi_term : fres i = fα i - δ := by
    simp [fres, fα, residualα, dirac.apply_eq, hxc, NNReal.coe_sub, hδα]
  have hδ_le_i : (δ : ℝ≥0∞) ≤ fα i := by
    simpa [fα, dirac.apply_eq, hxc] using ENNReal.coe_le_coe.mpr hδα
  have hδ_ne : (δ : ℝ≥0∞) ≠ ⊤ := by simp
  have hErase_nonneg : 0 ≤ ∑ i' ∈ univ.erase i, fα i' :=
    Finset.sum_nonneg fun _ _ => bot_le
  have hδ_le_sum : (δ : ℝ≥0∞) ≤ ∑ i' ∈ univ, fα i' := by
    rw [← Finset.sum_erase_add univ fα (mem_univ i)]
    refine le_trans hδ_le_i ?_
    simpa using le_add_of_nonneg_right hErase_nonneg
  have hsum :
      (∑ i' ∈ univ.erase i, fα i') + (fα i - ↑δ) =
        (∑ i' ∈ univ, fα i') - ↑δ :=
    (ennreal_eq_add_tsub_of_add_eq
      (by rw [Finset.sum_erase_add univ fα (mem_univ i), tsub_add_cancel_of_le hδ_le_sum])
      hδ_le_i hδ_ne).symm
  have hs₁ : (∑ i' : Fin r, fres i') = ∑ i' ∈ univ, fres i' := by simp
  have hs₂ : (∑ i' : Fin r, fα i') = ∑ i' ∈ univ, fα i' := by simp
  rw [hs₁, hsumFresh, h_erase, hi_term, hs₂, hsum]

private theorem diracSum_residualβ_eq {β : Fin s → NNReal} {j : Fin s} {δ : NNReal}
    (U : ScottOpen D) (hyj : y j ∉ U) :
    ∑ j' : Fin s, ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') U =
      ∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U := by
  have hyc : y j ∉ U.carrier := hyj
  refine Finset.sum_congr rfl fun j' _ => ?_
  by_cases hj : j' = j
  · subst hj
    simp [residualβ, dirac.apply_eq, hyc]
  · simp [residualβ, hj, dirac.apply_eq]

private theorem diracSum_residualβ_sub {β : Fin s → NNReal} {j : Fin s} {δ : NNReal} (hδβ : δ ≤ β j)
    (U : ScottOpen D) (hyj : y j ∈ U) :
    ∑ j' : Fin s, ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') U =
      (∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U) - (δ : ℝ≥0∞) := by
  classical
  have hyc : y j ∈ U.carrier := hyj
  let fβ j' := (β j' : ℝ≥0∞) * dirac (y j') U
  let fres j' := ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') U
  have hsumFresh :
      ∑ j' ∈ univ, fres j' = ∑ j' ∈ univ.erase j, fres j' + fres j :=
    (Finset.sum_erase_add univ fres (mem_univ j)).symm
  have h_erase :
      ∑ j' ∈ univ.erase j, fres j' = ∑ j' ∈ univ.erase j, fβ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      simp [fres, fβ, residualβ, (Finset.ne_of_mem_erase hj'), dirac.apply_eq]
  have hj_term : fres j = fβ j - δ := by
    simp [fres, fβ, residualβ, dirac.apply_eq, hyc, NNReal.coe_sub, hδβ]
  have hδ_le_j : (δ : ℝ≥0∞) ≤ fβ j := by
    simpa [fβ, dirac.apply_eq, hyc] using ENNReal.coe_le_coe.mpr hδβ
  have hδ_ne : (δ : ℝ≥0∞) ≠ ⊤ := by simp
  have hErase_nonneg : 0 ≤ ∑ j' ∈ univ.erase j, fβ j' :=
    Finset.sum_nonneg fun _ _ => bot_le
  have hδ_le_sum : (δ : ℝ≥0∞) ≤ ∑ j' ∈ univ, fβ j' := by
    rw [← Finset.sum_erase_add univ fβ (mem_univ j)]
    refine le_trans hδ_le_j ?_
    simpa using le_add_of_nonneg_right hErase_nonneg
  have hsum :
      (∑ j' ∈ univ.erase j, fβ j') + (fβ j - ↑δ) =
        (∑ j' ∈ univ, fβ j') - ↑δ :=
    (ennreal_eq_add_tsub_of_add_eq
      (by rw [Finset.sum_erase_add univ fβ (mem_univ j), tsub_add_cancel_of_le hδ_le_sum])
      hδ_le_j hδ_ne).symm
  have hs₁ : (∑ j' : Fin s, fres j') = ∑ j' ∈ univ, fres j' := by simp
  have hs₂ : (∑ j' : Fin s, fβ j') = ∑ j' ∈ univ, fβ j' := by simp
  rw [hs₁, hsumFresh, h_erase, hj_term, hs₂, hsum]

/-- **Subgoal** (Component 6.1b): residual α-mass jumps by at least the depleted atom on `U ∪ ↑xᵢ`.

Equality can fail when some `x i'` (`i' ≠ i`) also lands in `↑xᵢ \ U`; the lower bound is what the
residual-majorization hard case needs. -/
private theorem diracSum_residualα_union_Ici {α : Fin r → NNReal} {i : Fin r} {δ : NNReal}
    (hδα : δ ≤ α i) {U : ScottOpen D} (hxi : x i ∉ U) :
    let V := ScottOpen.union U (ScottOpen.Ici (x i))
    (∑ i' : Fin r, ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') U) +
        ((α i : ℝ≥0∞) - (δ : ℝ≥0∞)) ≤
      ∑ i' : Fin r, ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') V := by
  dsimp only
  let V := ScottOpen.union U (ScottOpen.Ici (x i))
  have hxiV : x i ∈ V.carrier := Or.inr (le_rfl : x i ≤ x i)
  have hxiU : x i ∉ U.carrier := hxi
  -- Split the V-sum at `i`; the `i`-term is exactly `α i - δ`, and the rest dominates the U-sum.
  classical
  let fres (i' : Fin r) (W : ScottOpen D) : ℝ≥0∞ :=
    ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') W
  have hsplit :
      ∑ i' : Fin r, fres i' V =
        (∑ i' ∈ univ.erase i, fres i' V) + fres i V := by
    simpa [fres] using (Finset.sum_erase_add univ (fun i' => fres i' V) (mem_univ i)).symm
  have hiV : fres i V = (α i : ℝ≥0∞) - (δ : ℝ≥0∞) := by
    simp [fres, residualα, dirac.apply_eq, hxiV, NNReal.coe_sub, hδα]
  have hiU : fres i U = 0 := by
    simp [fres, residualα, dirac.apply_eq, hxiU]
  have herase :
      ∑ i' ∈ univ.erase i, fres i' U ≤ ∑ i' ∈ univ.erase i, fres i' V := by
    refine Finset.sum_le_sum fun i' _ => ?_
    have hUV : U.carrier ⊆ V.carrier := fun _ hx => Or.inl hx
    by_cases hU' : x i' ∈ U.carrier <;> by_cases hV' : x i' ∈ V.carrier <;>
      simp [fres, residualα, dirac.apply_eq, hU', hV']
    exact absurd hU' (fun h => hV' (hUV h))
  have hU :
      ∑ i' : Fin r, fres i' U =
        (∑ i' ∈ univ.erase i, fres i' U) + fres i U := by
    simpa [fres] using (Finset.sum_erase_add univ (fun i' => fres i' U) (mem_univ i)).symm
  calc
    (∑ i' : Fin r, fres i' U) + ((α i : ℝ≥0∞) - (δ : ℝ≥0∞))
        = (∑ i' ∈ univ.erase i, fres i' U) + fres i U + ((α i : ℝ≥0∞) - (δ : ℝ≥0∞)) := by
          rw [hU]
    _ = (∑ i' ∈ univ.erase i, fres i' U) + ((α i : ℝ≥0∞) - (δ : ℝ≥0∞)) := by
          simp [hiU]
    _ ≤ (∑ i' ∈ univ.erase i, fres i' V) + ((α i : ℝ≥0∞) - (δ : ℝ≥0∞)) :=
          add_le_add herase le_rfl
    _ = (∑ i' ∈ univ.erase i, fres i' V) + fres i V := by
          simp [hiV]
    _ = ∑ i' : Fin r, fres i' V := by
          rw [hsplit]

/-- **Subgoal** (Component 6.1b): residual β-mass is monotone under `U ⊆ U ∪ ↑xᵢ`. -/
private theorem diracSum_residualβ_union_Ici {β : Fin s → NNReal} {i : Fin r} {j : Fin s} {δ : NNReal}
    (hδβ : δ ≤ β j) (hxij : x i ≤ y j) {U : ScottOpen D} (hyj : y j ∈ U) :
    let V := ScottOpen.union U (ScottOpen.Ici (x i))
    ∑ j' : Fin s, ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') U ≤
      ∑ j' : Fin s, ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') V := by
  dsimp only
  have hUV : U.carrier ⊆ U.carrier ∪ (ScottOpen.Ici (x i)).carrier :=
    fun _ hx => Or.inl hx
  exact diracSum_mono_of_subset (f := fun j' => ((residualβ β j δ) j' : ℝ≥0∞)) (g := y) (hUV := hUV)

/-- **Subgoal** (Component 6.1b): residual majorization when `xᵢ ∉ U` and `yⱼ ∈ U`. -/
private theorem residual_majorization_xi_notin_yi_in {α : Fin r → NNReal} {β : Fin s → NNReal}
    {i : Fin r} {j : Fin s} {δ : NNReal} (hδα : δ ≤ α i) (hδβ : δ ≤ β j) (hxij : x i ≤ y j)
    (hle : ∀ U : ScottOpen D,
      ∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U ≤
        ∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U)
    {U : ScottOpen D} (hxi : x i ∉ U) (hyj : y j ∈ U) :
    ∑ i' : Fin r, ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') U ≤
      ∑ j' : Fin s, ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') U := by
  let V := ScottOpen.union U (ScottOpen.Ici (x i))
  have hαU :
      ∑ i' : Fin r, ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') U =
        ∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U :=
    diracSum_residualα_eq (α := α) (i := i) (δ := δ) (U := U) (hxi := hxi)
  have hβU :
      ∑ j' : Fin s, ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') U =
        (∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U) - (δ : ℝ≥0∞) :=
    diracSum_residualβ_sub (β := β) (j := j) (δ := δ) (hδβ := hδβ) (U := U) (hyj := hyj)
  -- Cite helpers so the holes board records hard edges into this open tip.
  have := @diracSum_residualα_union_Ici D _ r x α i δ hδα U hxi
  have := @diracSum_residualβ_union_Ici D _ r s x y β i j δ hδβ hxij U hyj
  rw [hαU, hβU]
  sorry

/-- **Subgoal** (Component 6.1b): subtracting a matched edge preserves majorization. -/
private theorem residual_majorization {α : Fin r → NNReal} {β : Fin s → NNReal}
    {i : Fin r} {j : Fin s} {δ : NNReal} (hδα : δ ≤ α i) (hδβ : δ ≤ β j)
    (hxij : x i ≤ y j)
    (hle : ∀ U : ScottOpen D,
      ∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U ≤
        ∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U) :
    ∀ U : ScottOpen D,
      ∑ i' : Fin r, ((residualα α i δ) i' : ℝ≥0∞) * dirac (x i') U ≤
        ∑ j' : Fin s, ((residualβ β j δ) j' : ℝ≥0∞) * dirac (y j') U := by
  intro U
  by_cases hxi : x i ∈ U
  · by_cases hyj : y j ∈ U
    · have hα := diracSum_residualα_sub (hδα := hδα) (U := U) (hxi := hxi)
      have hβ := diracSum_residualβ_sub (hδβ := hδβ) (U := U) (hyj := hyj)
      rw [hα, hβ]
      exact tsub_le_tsub (hle U) le_rfl
    · exact absurd (U.isUpper hxij hxi) hyj
  · by_cases hyj : y j ∈ U
    · exact residual_majorization_xi_notin_yi_in (hδα := hδα) (hδβ := hδβ) (hxij := hxij) (hle := hle)
        (hxi := hxi) (hyj := hyj)
    · rw [diracSum_residualα_eq (U := U) (hxi := hxi), diracSum_residualβ_eq (U := U) (hyj := hyj)]
      exact hle U

private theorem posRows_residual_subset {α : Fin r → NNReal} {i : Fin r} {δ : NNReal} :
    posRows (residualα α i δ) ⊆ posRows α := by
  intro k hk
  rcases mem_filter.mp hk with ⟨hk_univ, hk0⟩
  refine mem_filter.mpr ⟨hk_univ, ?_⟩
  by_cases hik : k = i
  · have hlt : δ < α k := by simpa [residualα, hik, tsub_pos_iff_lt] using hk0
    exact lt_of_le_of_lt zero_le hlt
  · simpa [residualα, hik] using hk0

private theorem posCols_residual_subset {β : Fin s → NNReal} {j : Fin s} {δ : NNReal} :
    posCols (residualβ β j δ) ⊆ posCols β := by
  intro k hk
  rcases mem_filter.mp hk with ⟨hk_univ, hk0⟩
  refine mem_filter.mpr ⟨hk_univ, ?_⟩
  by_cases hjk : k = j
  · have hlt : δ < β k := by simpa [residualβ, hjk, tsub_pos_iff_lt] using hk0
    exact lt_of_le_of_lt zero_le hlt
  · simpa [residualβ, hjk] using hk0

private theorem transportMeasure_residual_lt {α : Fin r → NNReal} {β : Fin s → NNReal}
    {i : Fin r} {j : Fin s} {δ : NNReal} (hi : 0 < α i) (hj : 0 < β j)
    (hδ : δ = min (α i) (β j)) :
    transportMeasure (residualα α i δ) (residualβ β j δ) < transportMeasure α β := by
  subst hδ
  rcases le_total (α i) (β j) with hαβ | hβα
  · have hzeroα : residualα α i (min (α i) (β j)) i = 0 := by
      simp [residualα, min_eq_left hαβ]
    have hiNot : i ∉ posRows (residualα α i (min (α i) (β j))) := by
      intro hiIn
      exact (pos_iff_ne_zero.mp (mem_filter.mp hiIn).2) hzeroα
    have hne : posRows (residualα α i (min (α i) (β j))) ≠ posRows α := by
      intro heq
      exact hiNot (heq ▸ mem_filter.mpr ⟨mem_univ i, hi⟩)
    have hsub := posRows_residual_subset (α := α) (i := i) (δ := min (α i) (β j))
    have hlt : (posRows (residualα α i (min (α i) (β j)))).card < (posRows α).card :=
      (Finset.card_lt_card (hsub.ssubset_of_ne hne))
    have hcols :=
      Finset.card_le_card
        (posCols_residual_subset (β := β) (j := j) (δ := min (α i) (β j)))
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_left hcols (posRows (residualα α i (min (α i) (β j)))).card)
      (Nat.add_lt_add_right hlt (posCols β).card)
  · have hδeq : min (α i) (β j) = β j := min_eq_right hβα
    have hjNot : j ∉ posCols (residualβ β j (min (α i) (β j))) := by
      intro hjIn
      have : residualβ β j (min (α i) (β j)) j = 0 := by simp [residualβ, hδeq]
      exact (pos_iff_ne_zero.mp (mem_filter.mp hjIn).2) this
    have hne : posCols (residualβ β j (min (α i) (β j))) ≠ posCols β := by
      intro heq
      exact hjNot (heq ▸ mem_filter.mpr ⟨mem_univ j, hj⟩)
    have hsub := posCols_residual_subset (β := β) (j := j) (δ := min (α i) (β j))
    have hlt : (posCols (residualβ β j (min (α i) (β j)))).card < (posCols β).card :=
      (Finset.card_lt_card (hsub.ssubset_of_ne hne))
    have : transportMeasure (residualα α i (min (α i) (β j)))
        (residualβ β j (min (α i) (β j))) ≤
        (posRows α).card + (posCols (residualβ β j (min (α i) (β j)))).card :=
      Nat.add_le_add_right (Finset.card_le_card (posRows_residual_subset (α := α) (i := i))) _
    exact lt_of_le_of_lt this (Nat.add_lt_add_left hlt _)

private theorem mem_neighbor_singleton_le (i : Fin r) {j : Fin s}
    (hj : j ∈ neighbor x y {i}) : x i ≤ y j := by
  rcases mem_biUnion.mp hj with ⟨i', hi', hj'⟩
  have hi : i' = i := mem_singleton.mp hi'
  subst hi
  exact (mem_filter.mp hj').2

private theorem neighbor_mem_of_single (i : Fin r) {j : Fin s} (hj : x i ≤ y j) :
    j ∈ neighbor x y {i} :=
  mem_biUnion.mpr ⟨i, Finset.mem_singleton.mpr rfl,
    mem_filter.mpr ⟨mem_univ j, hj⟩⟩

private theorem exists_positive_neighbor {α : Fin r → NNReal} {β : Fin s → NNReal}
    (i : Fin r) (hαi : 0 < α i)
    (hle : ∀ U : ScottOpen D,
      ∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U ≤
        ∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U) :
    ∃ j : Fin s, x i ≤ y j ∧ 0 < β j := by
  have hHall := hall_of_majorization (x := x) (y := y) (α := α) (β := β) hle {i}
  have hsup : supply α ({i} : Finset (Fin r)) = α i := by simp [supply]
  by_contra hall
  have hβzero : ∀ j ∈ neighbor x y {i}, β j = 0 := fun j hj => by
    have hxij : x i ≤ y j := by
      rcases mem_biUnion.mp hj with ⟨i', hi', hj'⟩
      have hi'eq : i' = i := Finset.mem_singleton.mp hi'
      subst hi'eq
      exact (mem_filter.mp hj').2
    by_cases hβpos : 0 < β j
    · exact (hall ⟨j, hxij, hβpos⟩).elim
    · exact le_antisymm (le_of_not_gt hβpos) bot_le
  have hzero : demand β (neighbor x y {i}) = 0 :=
    Finset.sum_eq_zero fun j hj => hβzero j hj
  have : α i ≤ 0 := by simpa [hsup, hzero] using hHall
  exact not_le_of_gt hαi this

private theorem splitting_transport_step {α : Fin r → NNReal} {β : Fin s → NNReal}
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
      have hEdge :
          ∑ j : Fin s, (if i₀ = i₀ ∧ j = j₀ then δ else 0) = δ := by
        simp
      rw [Finset.sum_add_distrib, hEdge, hrow' i₀]
      simp [residualα, hδα]
    · have hEdge :
          ∑ j : Fin s, (if i' = i₀ ∧ j = j₀ then δ else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi']
      simp [hi', hEdge, hrow', residualα]
  · intro j'
    by_cases hj' : j' = j₀
    · rw [hj']
      have hEdge :
          ∑ i : Fin r, (if i = i₀ ∧ j₀ = j₀ then δ else 0) = δ := by
        simp
      rw [Finset.sum_add_distrib, hEdge]
      exact le_trans (add_le_add_right (hcol' j₀) δ) (by simp [residualβ, hδβ])
    · have hEdge :
          ∑ i : Fin r, (if i = i₀ ∧ j' = j₀ then δ else 0) = 0 := by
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

private theorem splitting_lemma_simple_go {α : Fin r → NNReal} {β : Fin s → NNReal}
    (hle : ∀ U : ScottOpen D,
      ∑ i' : Fin r, (α i' : ℝ≥0∞) * dirac (x i') U ≤
        ∑ j' : Fin s, (β j' : ℝ≥0∞) * dirac (y j') U) :
    ∃ t : Fin r → Fin s → NNReal,
      (∀ i, ∑ j, t i j = α i) ∧
      (∀ j, ∑ i, t i j ≤ β j) ∧
      (∀ i j, 0 < t i j → x i ≤ y j) := by
  classical
  refine Nat.strongRecOn (transportMeasure α β)
    (motive := fun m =>
      ∀ (α' : Fin r → NNReal) (β' : Fin s → NNReal),
        transportMeasure α' β' = m →
          (∀ U : ScottOpen D,
            ∑ i' : Fin r, (α' i' : ℝ≥0∞) * dirac (x i') U ≤
              ∑ j' : Fin s, (β' j' : ℝ≥0∞) * dirac (y j') U) →
            ∃ t : Fin r → Fin s → NNReal,
              (∀ i, ∑ j, t i j = α' i) ∧
                (∀ j, ∑ i, t i j ≤ β' j) ∧
                  (∀ i j, 0 < t i j → x i ≤ y j))
    (fun m ih α' β' hm hle' => by
      by_cases hα : ∀ i₀, α' i₀ = 0
      · refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
        · intro iRow; simpa [hα iRow] using Finset.sum_const_zero
        · intro jCol; simpa using Finset.sum_const_zero
        · intro i j h; simpa using not_lt.mpr bot_le h
      · obtain ⟨iRec, hi⟩ := not_forall.mp hα
        have hiPos : 0 < α' iRec := pos_iff_ne_zero.mpr hi
        obtain ⟨jRec, hxij, hβj⟩ :=
          @exists_positive_neighbor D _ r s x y α' β' iRec hiPos hle'
        set δ := min (α' iRec) (β' jRec)
        have hδα : δ ≤ α' iRec := min_le_left _ _
        have hδβ : δ ≤ β' jRec := min_le_right _ _
        set α'' := residualα α' iRec δ
        set β'' := residualβ β' jRec δ
        have hres :=
          @residual_majorization D _ r s x y α' β' iRec jRec δ hδα hδβ hxij hle'
        have hlt := transportMeasure_residual_lt hiPos hβj rfl
        have hm' : transportMeasure α'' β'' < m := by simpa [α'', β'', hm] using hlt
        rcases ih (transportMeasure α'' β'') hm' α'' β'' rfl hres with ⟨t', hrow', hcol', hsupport'⟩
        refine ⟨fun i' j' => (if i' = iRec ∧ j' = jRec then δ else 0) + t' i' j', ?_⟩
        simpa using
          @splitting_transport_step D _ r s x y α' β' iRec jRec δ hxij hδα hδβ t' hrow' hcol' hsupport')
    α β rfl hle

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
  exact @splitting_lemma_simple_go D _ r s x y α β hle

end splittingLemmaSimple

end GoubaultLarrecq21