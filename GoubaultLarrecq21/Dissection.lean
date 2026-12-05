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

/-- Jones telescoping dissection of a crescent relative to open `V`. -/
noncomputable def mkTelescoping {n : ℕ} (V : ScottOpen D) (x : Fin n → D) :
    Dissection D where
  n := n
  x := x
  U i := telescopingW V x i.castSucc
  disjoint := by
    intro i j hij
    ext y
    constructor
    · intro ⟨hyi, hyj⟩
      have hlt : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) := by
        rcases lt_trichotomy (i : ℕ) (j : ℕ) with h | h | h
        · exact Or.inl h
        · exact (hij (Fin.ext h)).elim
        · exact Or.inr h
      have subset_W {a b : Fin n} (hltAB : (a : ℕ) < b)
          (hy : y ∈ (ScottOpen.wayBelow (x a)).carrier) :
          y ∈ (telescopingW V x b.castSucc).carrier := by
        simp only [telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier,
          Set.mem_union, Set.mem_iUnion]
        refine Or.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩, hy⟩
        simpa [Fin.val_castSucc] using hltAB
      exact hlt.elim
        (fun h => hyj.2 (subset_W h hyi.1))
        (fun h => hyi.2 (subset_W h hyj.1))
    · intro hy
      exact hy.elim

/-- **Subgoal** (Jones §5.1): `mkTelescoping` masses match telescoping `openDiff`. -/
theorem mkTelescoping_mass {n : ℕ} (V : ScottOpen D) (x : Fin n → D)
    (μ : ContValuation D) (i : Fin n) :
    (mkTelescoping V x).mass μ i =
      openDiff μ (ScottOpen.wayBelow (x i)) (telescopingW V x i.castSucc) :=
  rfl

/-- **Subgoal** (Jones §5.1): `μ(O ∪ V) - μ(V) ≤ μ(O)`. -/
theorem openDiff_union_le_left (μ : ContValuation D) (O V : ScottOpen D) :
    openDiff μ (ScottOpen.union O V) V ≤ μ O := by
  have hinter :
      (ScottOpen.inter (ScottOpen.union O V) V).carrier = V.carrier := by
    ext y; constructor
    · exact And.right
    · exact fun hy => ⟨Or.inr hy, hy⟩
  -- openDiff (O∪V) V = μ(O∪V) - μ V
  have hform :
      openDiff μ (ScottOpen.union O V) V = μ (ScottOpen.union O V) - μ V := by
    simp only [openDiff, ContValuation.congr_carrier μ hinter]
  rw [hform, tsub_le_iff_right]
  have hmod :=
    μ.modular O V (ScottOpen.union O V) (ScottOpen.inter O V) rfl rfl
  calc
    μ (ScottOpen.union O V)
        ≤ μ (ScottOpen.union O V) + μ (ScottOpen.inter O V) := le_self_add
    _ = μ O + μ V := hmod.symm

/-- **Subgoal** (Jones §5.1): if every support point lies in `O` and intermediate
`W_i` have finite mass, then `μ(D, r) O ≤ μ O` for `r ≤ 1`. -/
theorem toValuation_le_of_mem {n : ℕ} (V : ScottOpen D) (x : Fin n → D)
    (μ : ContValuation D) (O : ScottOpen D) {r : ℝ≥0∞} (hr : r ≤ 1)
    (hxO : ∀ i, x i ∈ O.carrier)
    (hW : ∀ i : Fin n, μ (telescopingW V x i.castSucc) ≠ ∞)
    (hV : μ V ≠ ∞) :
    (mkTelescoping V x).toValuation μ r O ≤ μ O := by
  rw [toValuation_apply]
  -- `(mkTelescoping V x).n = n` and `.x = x` definitionally
  change
      (∑ i : Fin n, if x i ∈ O.carrier then r * (mkTelescoping V x).mass μ i else 0) ≤ μ O
  have hsum :
      (∑ i : Fin n, if x i ∈ O.carrier then r * (mkTelescoping V x).mass μ i else 0) =
        ∑ i : Fin n, r * (mkTelescoping V x).mass μ i :=
    Finset.sum_congr rfl fun i _ => by simp [hxO i]
  rw [hsum]
  refine (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left bot_le hr).trans ?_
  have hmass :
      ∑ i : Fin n, (mkTelescoping V x).mass μ i =
        openDiff μ (telescopingW V x (Fin.last n)) V := by
    simpa [mkTelescoping_mass] using telescoping_sum_mass μ V x hW
  rw [hmass]
  have hWn :
      (telescopingW V x (Fin.last n)).carrier ⊆ (ScottOpen.union O V).carrier := by
    intro y hy
    simp only [telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier, Set.mem_union,
      Set.mem_iUnion] at hy ⊢
    refine hy.elim Or.inr fun ⟨j, _, hyj⟩ =>
      Or.inl (O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem _ _).mp hyj)) (hxO j))
  exact (openDiff.mono_left μ hWn hV).trans (openDiff_union_le_left μ O V)

/-- Finite approximation open `V ∪ ⋃_{x ∈ s} V_x`. -/
noncomputable def finsetApproxW (V : ScottOpen D) (s : Finset D) : ScottOpen D :=
  ScottOpen.union V (ScottOpen.finsetUnion s fun x => ScottOpen.wayBelow x)

/-- **Subgoal** (Jones §5.1 note): `δ_μ(W, V) = μ(W) - μ(V)` whenever `V ⊆ W`. -/
theorem openDiff_eq_sub_of_le (μ : ContValuation D) {W V : ScottOpen D}
    (h : V.carrier ⊆ W.carrier) :
    openDiff μ W V = μ W - μ V := by
  have hinter : (ScottOpen.inter W V).carrier = V.carrier := by
    ext x; exact ⟨And.right, fun hx => ⟨h hx, hx⟩⟩
  simp [openDiff, ContValuation.congr_carrier μ hinter]

/-- **Subgoal** (Jones Lemma 5.3 / errata): crescent points cover
`O ∪ V = V ∪ ⋃_{x ∈ O \ V} V_x`. -/
theorem union_eq_crescent_wayBelow (O V : ScottOpen D) :
    (ScottOpen.union O V).carrier =
      V.carrier ∪ ⋃ x ∈ O.carrier \ V.carrier, (ScottOpen.wayBelow x).carrier := by
  ext y
  constructor
  · intro hy
    rcases (hy : y ∈ O.carrier ∪ V.carrier) with hyO | hyV
    · by_cases hyV' : y ∈ V.carrier
      · exact Or.inl hyV'
      · have hyU : y ∈ ⋃ x ∈ O.carrier, (ScottOpen.wayBelow x).carrier := by
          rw [← ScottOpen.eq_iUnion_wayBelow O]; exact hyO
        obtain ⟨x, hxO, hyx⟩ := (Set.mem_iUnion₂).1 hyU
        have hxV : x ∉ V.carrier := fun hxV =>
          hyV' (V.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem _ _).mp hyx)) hxV)
        exact Or.inr ((Set.mem_iUnion₂).2 ⟨x, ⟨hxO, hxV⟩, hyx⟩)
    · exact Or.inl hyV
  · intro hy
    rcases hy with hyV | hyU
    · exact Or.inr hyV
    · obtain ⟨x, hxT, hyx⟩ := (Set.mem_iUnion₂).1 hyU
      exact Or.inl (O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem _ _).mp hyx)) hxT.1)

/-- **Subgoal** (Jones Lemma 5.3 / §5.1 note): Scott-continuity of crescent mass —
`δ_μ(O, V) = ⨆_{s ⊆ O \ V} δ_μ(V ∪ ⋃_{x∈s} V_x, V)` when `μ(V)` is finite. -/
theorem openDiff_eq_iSup_finsetApprox (μ : ContValuation D) (O V : ScottOpen D)
    (hV : μ V ≠ ∞) :
    openDiff μ O V =
      ⨆ s : { t : Finset D // (t : Set D) ⊆ O.carrier \ V.carrier },
        openDiff μ (finsetApproxW V s.1) V := by
  let T := O.carrier \ V.carrier
  let ι := { t : Finset D // (t : Set D) ⊆ T }
  let W : ι → ScottOpen D := fun s => finsetApproxW V s.1
  have hempty : ((∅ : Finset D) : Set D) ⊆ T :=
    fun _ hx => (Finset.notMem_empty _ hx).elim
  have hι : Nonempty ι := ⟨⟨∅, hempty⟩⟩
  have hdir : Directed (· ⊆ ·) fun i : ι => (W i).carrier := by
    intro a b
    refine ⟨⟨a.1 ∪ b.1, fun x hx =>
      (Finset.mem_union.mp hx).elim (fun h => a.2 h) (fun h => b.2 h)⟩, ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ (finsetApproxW V a.1).carrier := hy
      simp only [W, finsetApproxW, ScottOpen.union, ScottOpen.finsetUnion_carrier] at hy' ⊢
      rcases hy' with h | h
      · exact Or.inl h
      · obtain ⟨x, hx, hyx⟩ := (Set.mem_iUnion₂).1 h
        exact Or.inr ((Set.mem_iUnion₂).2 ⟨x, Finset.mem_union.mpr (Or.inl hx), hyx⟩)
    · intro y hy
      have hy' : y ∈ (finsetApproxW V b.1).carrier := hy
      simp only [W, finsetApproxW, ScottOpen.union, ScottOpen.finsetUnion_carrier] at hy' ⊢
      rcases hy' with h | h
      · exact Or.inl h
      · obtain ⟨x, hx, hyx⟩ := (Set.mem_iUnion₂).1 h
        exact Or.inr ((Set.mem_iUnion₂).2 ⟨x, Finset.mem_union.mpr (Or.inr hx), hyx⟩)
  have hUnion : (ScottOpen.union O V).carrier = ⋃ i : ι, (W i).carrier := by
    rw [union_eq_crescent_wayBelow O V]
    ext y
    constructor
    · intro hy
      rcases hy with hyV | hyT
      · refine (Set.mem_iUnion (s := fun i : ι => (W i).carrier)).2 ?_
        refine ⟨(⟨∅, hempty⟩ : ι), ?_⟩
        change y ∈ (finsetApproxW V (∅ : Finset D)).carrier
        exact Or.inl hyV
      · obtain ⟨x, hxT, hyx⟩ := (Set.mem_iUnion₂).1 hyT
        refine (Set.mem_iUnion (s := fun i : ι => (W i).carrier)).2 ?_
        refine ⟨(⟨{x}, fun z hz => (Finset.mem_singleton.mp hz) ▸ hxT⟩ : ι), ?_⟩
        change y ∈ (finsetApproxW V ({x} : Finset D)).carrier
        refine Or.inr ?_
        exact (Set.mem_iUnion₂).2 ⟨x, Finset.mem_singleton_self x, hyx⟩
    · intro h
      obtain ⟨s, hs⟩ := (Set.mem_iUnion (s := fun i : ι => (W i).carrier)).1 h
      have hs' : y ∈ (finsetApproxW V s.1).carrier := hs
      simp only [finsetApproxW, ScottOpen.union, ScottOpen.finsetUnion_carrier] at hs'
      rcases hs' with hyV | hCover
      · exact Or.inl hyV
      · obtain ⟨x, hx, hyx⟩ := (Set.mem_iUnion₂).1 hCover
        exact Or.inr ((Set.mem_iUnion₂).2 ⟨x, s.2 hx, hyx⟩)
  have hscott := μ.scott ι W (ScottOpen.union O V) hι hdir hUnion
  have hform : openDiff μ O V = μ (ScottOpen.union O V) - μ V :=
    openDiff.eq_union_sub μ O V hV
  have hVle : ∀ s : ι, V.carrier ⊆ (W s).carrier := fun _ _ hy => Or.inl hy
  have hform' : ∀ s : ι, openDiff μ (W s) V = μ (W s) - μ V := fun s =>
    openDiff_eq_sub_of_le μ (hVle s)
  rw [hform, hscott, ENNReal.iSup_sub]
  exact iSup_congr fun s => (hform' s).symm

/-- **Subgoal** (Jones Lemma 5.3): carrier of `telescopingW V x (last)` equals
`finsetApproxW V (image x univ)`. -/
theorem telescopingW_last_eq_finsetApprox {n : ℕ} (V : ScottOpen D) (x : Fin n → D) :
    (telescopingW V x (Fin.last n)).carrier =
      (finsetApproxW V (Finset.univ.image x)).carrier := by
  simp only [telescopingW, finsetApproxW, ScottOpen.union, ScottOpen.finsetUnion_carrier,
    Fin.val_last]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi, hyi⟩ := (Set.mem_iUnion₂).1 hy
    exact (Set.mem_iUnion₂).2 ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hyi⟩
  · intro hy
    obtain ⟨z, hz, hyz⟩ := (Set.mem_iUnion₂).1 hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (Set.mem_iUnion₂).2 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩, hyz⟩

/-- **Subgoal** (Jones Lemma 5.3): approximate crescent mass by a telescoping
dissection — any `t < δ_μ(O, V)` is strictly beaten by some finite `W_n`. -/
theorem exists_telescoping_openDiff_gt (μ : ContValuation D) (O V : ScottOpen D)
    (hV : μ V ≠ ∞) {t : ℝ≥0∞} (ht : t < openDiff μ O V) :
    ∃ (n : ℕ) (x : Fin n → D),
      (∀ i, x i ∈ O.carrier ∧ x i ∉ V.carrier) ∧
      t < openDiff μ (telescopingW V x (Fin.last n)) V := by
  have hrepr := openDiff_eq_iSup_finsetApprox μ O V hV
  rw [hrepr] at ht
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp ht
  classical
  let n := s.1.card
  let e : Fin n ≃ ↥s.1 := by
    change Fin s.1.card ≃ ↥s.1
    exact (Finset.equivFin s.1).symm
  let x : Fin n → D := fun i => (e i : D)
  have hx : ∀ i, x i ∈ O.carrier ∧ x i ∉ V.carrier := by
    intro i
    exact s.2 (e i).2
  refine ⟨n, x, hx, ?_⟩
  have himg : Finset.univ.image x = s.1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (e i).2
    · intro hz
      obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [x, hi]⟩
  have hcar : (telescopingW V x (Fin.last n)).carrier =
      (finsetApproxW V s.1).carrier := by
    simpa [himg] using telescopingW_last_eq_finsetApprox V x
  have hVle : V.carrier ⊆ (telescopingW V x (Fin.last n)).carrier := fun _ hy => Or.inl hy
  have hVle' : V.carrier ⊆ (finsetApproxW V s.1).carrier := fun _ hy => Or.inl hy
  have hEq :
      openDiff μ (telescopingW V x (Fin.last n)) V =
        openDiff μ (finsetApproxW V s.1) V := by
    rw [openDiff_eq_sub_of_le μ hVle, openDiff_eq_sub_of_le μ hVle',
      ContValuation.congr_carrier μ hcar]
  rwa [hEq]

/-- **Subgoal** (Jones Lemma 5.3 / Thm 5.2): `δ_μ(O, ∅) = μ(O)`. -/
theorem openDiff_empty (μ : ContValuation D) (O : ScottOpen D) :
    openDiff μ O (ScottOpen.empty D) = μ O := by
  have hinter :
      (ScottOpen.inter O (ScottOpen.empty D)).carrier =
        (ScottOpen.empty D).carrier := by
    ext y; simp [ScottOpen.inter, ScottOpen.empty]
  rw [openDiff, ContValuation.congr_carrier μ hinter,
    μ.strict (ScottOpen.empty D) rfl, tsub_zero]

/-- **Subgoal** (Jones Lemma 5.3 / Thm 5.2): any `t < μ(O)` is beaten by a
finite way-below union `W = ⋃_{i} V_{x_i}` with each `x_i ∈ O`. -/
theorem exists_finsetApprox_gt_on_open (μ : ContValuation D) (O : ScottOpen D)
    {t : ℝ≥0∞} (ht : t < μ O) :
    ∃ (n : ℕ) (x : Fin n → D),
      (∀ i, x i ∈ O.carrier) ∧
      t < μ (telescopingW (ScottOpen.empty D) x (Fin.last n)) := by
  have hV : μ (ScottOpen.empty D) ≠ ∞ := by
    simp [μ.strict (ScottOpen.empty D) rfl]
  have ht' : t < openDiff μ O (ScottOpen.empty D) := by
    rwa [openDiff_empty]
  obtain ⟨n, x, hx, hgt⟩ :=
    exists_telescoping_openDiff_gt μ O (ScottOpen.empty D) hV ht'
  refine ⟨n, x, fun i => (hx i).1, ?_⟩
  have hsub : (ScottOpen.empty D).carrier ⊆
      (telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier :=
    Set.empty_subset _
  rwa [openDiff_eq_sub_of_le μ hsub, μ.strict (ScottOpen.empty D) rfl, tsub_zero] at hgt

/-- **Subgoal** (Jones Lemma 5.3 crescent step): telescoping `μ(D, r)` on `S` is
bounded by the crescent `δ_μ(S ∩ W_n, S ∩ V)`. -/
theorem toValuation_le_openDiff_telescoping {n : ℕ} (V : ScottOpen D) (x : Fin n → D)
    (μ : ContValuation D) (S : ScottOpen D) {r : ℝ≥0∞} (hr : r ≤ 1)
    (hW : ∀ k : Fin (n + 1), μ (telescopingW V x k) ≠ ∞) :
    (mkTelescoping V x).toValuation μ r S ≤
      openDiff μ (ScottOpen.inter S (telescopingW V x (Fin.last n)))
        (ScottOpen.inter S V) := by
  let Δ := mkTelescoping V x
  let W : Fin (n + 1) → ScottOpen D := telescopingW V x
  let R : Fin (n + 1) → ScottOpen D := fun k => ScottOpen.inter S (W k)
  have hRfin : ∀ k, μ (R k) ≠ ∞ := fun k h =>
    hW k <| top_unique <| by
      rw [← h]; exact μ.mono _ _ Set.inter_subset_right
  have hnestR : ∀ i : Fin n, (R i.castSucc).carrier ⊆ (R i.succ).carrier := by
    intro i
    have hWW : (W i.castSucc).carrier ⊆ (W i.succ).carrier :=
      telescopingW_mono V x
        (show (i.castSucc : ℕ) ≤ (i.succ : ℕ) from by simp [Fin.val_castSucc, Fin.val_succ])
    exact Set.inter_subset_inter_right (u := S.carrier) hWW
  have htelR :
      ∑ i : Fin n, openDiff μ (R i.succ) (R i.castSucc) =
        openDiff μ (R (Fin.last n)) (R 0) :=
    openDiff.telescope_chain μ R hnestR
  have hR0 : (R 0).carrier = (ScottOpen.inter S V).carrier := by
    simp only [R, W, ScottOpen.inter]
    rw [telescopingW_zero V x]
  have hterm : ∀ i : Fin n,
      (if x i ∈ S.carrier then Δ.mass μ i else 0) ≤
        openDiff μ (R i.succ) (R i.castSucc) := by
    intro i
    by_cases hxi : x i ∈ S.carrier
    · have hxV : (ScottOpen.wayBelow (x i)).carrier ⊆ S.carrier := by
        intro y hy
        exact S.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem _ _).mp hy)) hxi
      have hWsubR : (R i.castSucc).carrier ⊆ (W i.castSucc).carrier :=
        Set.inter_subset_right
      have hmass_le_R :
          openDiff μ (ScottOpen.wayBelow (x i)) (W i.castSucc) ≤
            openDiff μ (ScottOpen.wayBelow (x i)) (R i.castSucc) := by
        simp only [openDiff]
        exact tsub_le_tsub_left
          (μ.mono _ _ (Set.inter_subset_inter_right (u := (ScottOpen.wayBelow (x i)).carrier)
            hWsubR)) _
      have hsucc := telescopingW_succ V x i
      have hcup :
          (R i.succ).carrier =
            (ScottOpen.union (R i.castSucc) (ScottOpen.wayBelow (x i))).carrier := by
        ext y
        simp only [R, W, ScottOpen.inter, ScottOpen.union, Set.mem_inter_iff, Set.mem_union]
        constructor
        · intro ⟨hyS, hyW⟩
          have hyW' : y ∈ (W i.castSucc).carrier ∪ (ScottOpen.wayBelow (x i)).carrier := by
            rwa [hsucc] at hyW
          rcases hyW' with hWi | hx
          · exact Or.inl ⟨hyS, hWi⟩
          · exact Or.inr hx
        · intro hy
          rcases hy with ⟨hyS, hyW⟩ | hyx
          · exact ⟨hyS, by rw [hsucc]; exact Or.inl hyW⟩
          · exact ⟨hxV hyx, by rw [hsucc]; exact Or.inr hyx⟩
      have hEq :
          openDiff μ (ScottOpen.wayBelow (x i)) (R i.castSucc) =
            openDiff μ (R i.succ) (R i.castSucc) := by
        have hform := openDiff.eq_union_sub μ (ScottOpen.wayBelow (x i))
          (R i.castSucc) (hRfin _)
        have hRform := openDiff_eq_sub_of_le μ (hnestR i)
        have hswap :
            (ScottOpen.union (ScottOpen.wayBelow (x i)) (R i.castSucc)).carrier =
              (R i.succ).carrier := by
          ext y
          simp only [ScottOpen.union, Set.mem_union, hcup, Or.comm]
        rw [hform, hRform, ContValuation.congr_carrier μ hswap]
      have hmass : Δ.mass μ i =
          openDiff μ (ScottOpen.wayBelow (x i)) (W i.castSucc) := by
        simp [Δ, mkTelescoping_mass, W]
      simp only [hxi, ↓reduceIte, hmass]
      exact hmass_le_R.trans hEq.le
    · simp only [hxi, ↓reduceIte]
      exact bot_le
  rw [toValuation_apply]
  change (∑ i : Fin n, if x i ∈ S.carrier then r * Δ.mass μ i else 0) ≤
    openDiff μ (ScottOpen.inter S (telescopingW V x (Fin.last n))) (ScottOpen.inter S V)
  calc
    ∑ i : Fin n, (if x i ∈ S.carrier then r * Δ.mass μ i else 0)
        ≤ ∑ i : Fin n, (if x i ∈ S.carrier then Δ.mass μ i else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · exact mul_le_of_le_one_left bot_le hr
          · exact le_rfl
    _ ≤ ∑ i : Fin n, openDiff μ (R i.succ) (R i.castSucc) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = openDiff μ (R (Fin.last n)) (R 0) := htelR
    _ = openDiff μ (ScottOpen.inter S (telescopingW V x (Fin.last n)))
          (ScottOpen.inter S V) := by
        have hR0eq : R 0 = ScottOpen.inter S V := SetLike.coe_injective hR0
        simp only [R, W, hR0eq]

/-- **Subgoal** (Jones §5.1): `μ(D, r) ≤ μ` for a telescoping dissection relative to
any open `V` when every `W_k` has finite mass and `r ≤ 1`. -/
theorem toValuation_le_telescoping {n : ℕ} (V : ScottOpen D) (x : Fin n → D)
    (μ : ContValuation D) {r : ℝ≥0∞} (hr : r ≤ 1)
    (hW : ∀ k : Fin (n + 1), μ (telescopingW V x k) ≠ ∞) :
    (mkTelescoping V x).toValuation μ r ≤ μ := by
  intro O
  refine (toValuation_le_openDiff_telescoping V x μ O hr hW).trans ?_
  exact (openDiff.le_left μ _ _).trans <|
    μ.mono _ _ Set.inter_subset_left

/-- **Subgoal** (Jones §5.1): `μ(D, r) ≤ μ` for a telescoping dissection of `∅`
when every `W_k` (`k ≤ n`) has finite mass and `r ≤ 1`. -/
theorem toValuation_le_empty {n : ℕ} (x : Fin n → D) (μ : ContValuation D)
    {r : ℝ≥0∞} (hr : r ≤ 1)
    (hW : ∀ k : Fin (n + 1), μ (telescopingW (ScottOpen.empty D) x k) ≠ ∞) :
    (mkTelescoping (ScottOpen.empty D) x).toValuation μ r ≤ μ :=
  toValuation_le_telescoping (ScottOpen.empty D) x μ hr hW

end Dissection

end GoubaultLarrecq21
