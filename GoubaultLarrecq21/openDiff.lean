/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- Jones crescent mass on opens, bypassing Pettis:
`δ_μ(O, V) := μ(O) - μ(O ∩ V)`. When `μ(V) ≠ ∞` this equals `μ(O ∪ V) - μ(V)`. -/
noncomputable def openDiff {D : Type*} [Dcpo D] (μ : ContValuation D)
    (O V : ScottOpen D) : ℝ≥0∞ :=
  μ O - μ (ScottOpen.inter O V)

namespace openDiff

/-- **Subgoal** (Jones §5.1 / §3.9 note): crescent formulas agree when `μ(V)` is finite. -/
theorem eq_union_sub {D : Type*} [Dcpo D] (μ : ContValuation D)
    (O V : ScottOpen D) (hV : μ V ≠ ∞) :
    openDiff μ O V = μ (ScottOpen.union O V) - μ V := by
  have hmod :
      μ O + μ V =
        μ (ScottOpen.union O V) + μ (ScottOpen.inter O V) :=
    μ.modular O V (ScottOpen.union O V) (ScottOpen.inter O V) rfl rfl
  have hIV : μ (ScottOpen.inter O V) ≠ ∞ :=
    fun h => hV <| top_unique <| by
      rw [← h]; exact μ.mono (ScottOpen.inter O V) V Set.inter_subset_right
  have hIO : μ (ScottOpen.inter O V) ≤ μ O :=
    μ.mono (ScottOpen.inter O V) O Set.inter_subset_left
  have hO : openDiff μ O V + μ (ScottOpen.inter O V) = μ O :=
    tsub_add_cancel_of_le hIO
  have hsum :
      μ (ScottOpen.union O V) + μ (ScottOpen.inter O V) =
        openDiff μ O V + μ V + μ (ScottOpen.inter O V) := by
    calc
      μ (ScottOpen.union O V) + μ (ScottOpen.inter O V)
          = μ O + μ V := hmod.symm
      _ = openDiff μ O V + μ (ScottOpen.inter O V) + μ V := by rw [← hO]
      _ = openDiff μ O V + μ V + μ (ScottOpen.inter O V) := by ac_rfl
  have hunion :
      μ (ScottOpen.union O V) = openDiff μ O V + μ V :=
    (ENNReal.add_left_inj hIV).mp hsum
  exact ENNReal.eq_sub_of_add_eq hV hunion.symm

/-- **Subgoal** (Jones §5.1 note): `δ_μ(-, V)` is monotone in the first open
when `μ(V)` is finite (so `δ` matches `μ(O ∪ V) - μ(V)`). -/
theorem mono_left {D : Type*} [Dcpo D] (μ : ContValuation D)
    {O₁ O₂ V : ScottOpen D} (h : O₁.carrier ⊆ O₂.carrier) (hV : μ V ≠ ∞) :
    openDiff μ O₁ V ≤ openDiff μ O₂ V := by
  rw [eq_union_sub μ O₁ V hV, eq_union_sub μ O₂ V hV]
  exact tsub_le_tsub_right
    (μ.mono _ _ (Set.union_subset_union_left (t := V.carrier) h)) _

/-- **Subgoal** (Jones §5.1 note): crescent mass vanishes when `O ⊆ V`. -/
theorem eq_zero_of_subset {D : Type*} [Dcpo D] (μ : ContValuation D)
    {O V : ScottOpen D} (h : O.carrier ⊆ V.carrier) :
    openDiff μ O V = 0 := by
  have hinter : (ScottOpen.inter O V).carrier = O.carrier := by
    ext x; exact ⟨And.left, fun hx => ⟨hx, h hx⟩⟩
  simp [openDiff, ContValuation.congr_carrier μ hinter]

/-- **Subgoal** (Jones §5.1 note): crescent mass is at most the mass of the first open. -/
theorem le_left {D : Type*} [Dcpo D] (μ : ContValuation D) (O V : ScottOpen D) :
    openDiff μ O V ≤ μ O :=
  tsub_le_self

/-- **Subgoal** (Jones §5.1 note): telescoping for a 3-term nested chain. -/
theorem telescope_pair {D : Type*} [Dcpo D] (μ : ContValuation D)
    (W₀ W₁ W₂ : ScottOpen D)
    (h01 : W₀.carrier ⊆ W₁.carrier) (h12 : W₁.carrier ⊆ W₂.carrier) :
    openDiff μ W₁ W₀ + openDiff μ W₂ W₁ = openDiff μ W₂ W₀ := by
  have hW10 : (ScottOpen.inter W₁ W₀).carrier = W₀.carrier := by
    ext x; exact ⟨And.right, fun hx => ⟨h01 hx, hx⟩⟩
  have hW21 : (ScottOpen.inter W₂ W₁).carrier = W₁.carrier := by
    ext x; exact ⟨And.right, fun hx => ⟨h12 hx, hx⟩⟩
  have hW20 : (ScottOpen.inter W₂ W₀).carrier = W₀.carrier := by
    ext x; exact ⟨And.right, fun hx => ⟨(h01.trans h12) hx, hx⟩⟩
  simp only [openDiff, ContValuation.congr_carrier μ hW10,
    ContValuation.congr_carrier μ hW21, ContValuation.congr_carrier μ hW20]
  exact add_comm (μ W₁ - μ W₀) _ ▸
    tsub_add_tsub_cancel (μ.mono _ _ h12) (μ.mono _ _ h01)

/-- **Subgoal** (Jones §5.1 note): nesting is transitive along a Fin-indexed chain. -/
theorem chain_mono {D : Type*} [Dcpo D] {n : ℕ}
    (W : Fin (n + 1) → ScottOpen D)
    (hnest : ∀ i : Fin n, (W i.castSucc).carrier ⊆ (W i.succ).carrier)
    {a b : Fin (n + 1)} (hab : (a : ℕ) ≤ b) :
    (W a).carrier ⊆ (W b).carrier := by
  have key :
      ∀ t : ℕ, ∀ (a b : Fin (n + 1)),
        (b : ℕ) = (a : ℕ) + t → (W a).carrier ⊆ (W b).carrier := by
    intro t
    induction t with
    | zero =>
      intro a b ht
      have : a = b := Fin.ext (by omega)
      subst this; exact subset_rfl
    | succ t ih =>
      intro a b ht
      have hb_le : (b : ℕ) ≤ n := Nat.lt_succ_iff.mp b.isLt
      have hc_lt : (a : ℕ) + t < n + 1 := by
        have := congrArg Nat.succ ht.symm
        omega
      let c : Fin (n + 1) := ⟨(a : ℕ) + t, hc_lt⟩
      have hac : (W a).carrier ⊆ (W c).carrier := ih a c rfl
      have hc_n : (c : ℕ) < n := by
        change (a : ℕ) + t < n
        have : (b : ℕ) = (a : ℕ) + t + 1 := by
          simpa [Nat.succ_eq_add_one, add_assoc] using ht
        omega
      let i : Fin n := ⟨c.val, hc_n⟩
      have hcast : i.castSucc = c := Fin.ext rfl
      have hsucc : i.succ = b := by
        apply Fin.ext
        change (c : ℕ) + 1 = (b : ℕ)
        have : (b : ℕ) = (a : ℕ) + t + 1 := by
          simpa [Nat.succ_eq_add_one, add_assoc] using ht
        simp [c, this]
      have hcb : (W c).carrier ⊆ (W b).carrier := by
        simpa [hcast, hsucc] using hnest i
      exact hac.trans hcb
  exact key ((b : ℕ) - (a : ℕ)) a b (by omega)

/-- **Subgoal** (Jones §5.1 note): nested chain telescope
`∑_i δ_μ(W_{i+1}, W_i) = δ_μ(W_n, W_0)`. -/
theorem telescope_chain {D : Type*} [Dcpo D] {n : ℕ} (μ : ContValuation D)
    (W : Fin (n + 1) → ScottOpen D)
    (hnest : ∀ i : Fin n, (W i.castSucc).carrier ⊆ (W i.succ).carrier) :
    ∑ i : Fin n, openDiff μ (W i.succ) (W i.castSucc) =
      openDiff μ (W (Fin.last n)) (W 0) := by
  induction n with
  | zero =>
    simp [eq_zero_of_subset μ (subset_rfl : (W 0).carrier ⊆ (W 0).carrier)]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hnest' : ∀ i : Fin n,
        ((fun j : Fin (n + 1) => W j.castSucc) i.castSucc).carrier ⊆
          ((fun j : Fin (n + 1) => W j.castSucc) i.succ).carrier := by
      intro i
      have := hnest i.castSucc
      rwa [Fin.succ_castSucc] at this
    have hprefix := ih (fun j : Fin (n + 1) => W j.castSucc) hnest'
    have h01 : (W 0).carrier ⊆ (W (Fin.last n).castSucc).carrier :=
      chain_mono W hnest (Nat.zero_le _)
    have h12 : (W (Fin.last n).castSucc).carrier ⊆ (W (Fin.last (n + 1))).carrier := by
      have := hnest (Fin.last n)
      rwa [Fin.succ_last] at this
    have htel := telescope_pair μ (W 0) (W (Fin.last n).castSucc) (W (Fin.last (n + 1)))
      h01 h12
    have hL :
        ∑ i : Fin n, openDiff μ (W i.castSucc.succ) (W i.castSucc.castSucc) =
          openDiff μ (W (Fin.last n).castSucc) (W 0) := by
      refine Eq.trans ?_ (hprefix.trans ?_)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.succ_castSucc]
      · rfl
    have hR :
        openDiff μ (W (Fin.last n).succ) (W (Fin.last n).castSucc) =
          openDiff μ (W (Fin.last (n + 1))) (W (Fin.last n).castSucc) := by
      rw [Fin.succ_last]
    rw [hL, hR, htel]

/-- **Subgoal** (Jones §5.1 note): Boolean-atom step
`δ_μ(O₁ ∪ O₂, V) = δ_μ(O₁, V) + δ_μ(O₂, V ∪ O₁)` when `μ(V ∪ O₁)` is finite. -/
theorem add_split {D : Type*} [Dcpo D] (μ : ContValuation D)
    (O₁ O₂ V : ScottOpen D) (hVO₁ : μ (ScottOpen.union V O₁) ≠ ∞) :
    openDiff μ (ScottOpen.union O₁ O₂) V =
      openDiff μ O₁ V + openDiff μ O₂ (ScottOpen.union V O₁) := by
  have hV : μ V ≠ ∞ := fun h =>
    hVO₁ <| top_unique <| by
      rw [← h]; exact μ.mono V (ScottOpen.union V O₁) Set.subset_union_left
  rw [eq_union_sub μ _ _ hV, eq_union_sub μ _ _ hV, eq_union_sub μ _ _ hVO₁]
  have hswap :
      (ScottOpen.union O₁ V).carrier = (ScottOpen.union V O₁).carrier := by
    ext x; simp [ScottOpen.union, Or.comm]
  have hbig :
      (ScottOpen.union (ScottOpen.union O₁ O₂) V).carrier =
        (ScottOpen.union O₂ (ScottOpen.union V O₁)).carrier := by
    ext x
    simp only [ScottOpen.union, Set.mem_union]
    tauto
  set A := μ (ScottOpen.union V O₁)
  set B := μ V
  set C := μ (ScottOpen.union O₂ (ScottOpen.union V O₁))
  have hμA : μ (ScottOpen.union O₁ V) = A := ContValuation.congr_carrier μ hswap
  have hμC : μ (ScottOpen.union (ScottOpen.union O₁ O₂) V) = C :=
    ContValuation.congr_carrier μ hbig
  have hAB : B ≤ A := μ.mono _ _ Set.subset_union_left
  have hAC : A ≤ C := μ.mono _ _ Set.subset_union_right
  rw [hμA, hμC, ← tsub_add_tsub_cancel hAC hAB, add_comm]

/-- **Subgoal** (Jones Lemma 5.3 / errata note 4): crescent split
`δ_μ(A, V) = δ_μ(A ∩ O, V) + δ_μ(A, V ∪ O)` when `μ(A ∩ (V ∪ O))` is finite. -/
theorem split {D : Type*} [Dcpo D] (μ : ContValuation D)
    (A V O : ScottOpen D) (hfin : μ (ScottOpen.inter A (ScottOpen.union V O)) ≠ ∞) :
    openDiff μ A V =
      openDiff μ (ScottOpen.inter A O) V +
        openDiff μ A (ScottOpen.union V O) := by
  have hcup :
      (ScottOpen.inter A (ScottOpen.union V O)).carrier =
        (ScottOpen.inter A V).carrier ∪ (ScottOpen.inter A O).carrier := by
    ext x
    simp only [ScottOpen.union, ScottOpen.inter, Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro ⟨hA, hVO⟩
      exact hVO.elim (fun hV => Or.inl ⟨hA, hV⟩) (fun hO => Or.inr ⟨hA, hO⟩)
    · intro h
      rcases h with ⟨hA, hV⟩ | ⟨hA, hO⟩
      · exact ⟨hA, Or.inl hV⟩
      · exact ⟨hA, Or.inr hO⟩
  have hcap :
      (ScottOpen.inter (ScottOpen.inter A O) V).carrier =
        (ScottOpen.inter A V).carrier ∩ (ScottOpen.inter A O).carrier := by
    ext x
    simp only [ScottOpen.inter, Set.mem_inter_iff]
    tauto
  have hmod :=
    μ.modular (ScottOpen.inter A V) (ScottOpen.inter A O)
      (ScottOpen.inter A (ScottOpen.union V O))
      (ScottOpen.inter (ScottOpen.inter A O) V) hcup hcap
  set v := μ (ScottOpen.inter A V)
  set o := μ (ScottOpen.inter A O)
  set w := μ (ScottOpen.inter A (ScottOpen.union V O))
  set i := μ (ScottOpen.inter (ScottOpen.inter A O) V)
  set a := μ A
  have hAV_le_w : v ≤ w :=
    μ.mono _ _ (Set.inter_subset_inter_right _ Set.subset_union_left)
  have hw_le_A : w ≤ a := μ.mono _ _ Set.inter_subset_left
  have hi_le_o : i ≤ o := μ.mono _ _ Set.inter_subset_left
  have hAV : v ≠ ∞ := fun h => hfin <| top_unique <| h ▸ hAV_le_w
  have hAO : o ≠ ∞ := fun h =>
    hfin <| top_unique <| by
      change μ (ScottOpen.inter A O) = ∞ at h
      rw [← h]
      exact μ.mono _ _ (Set.inter_subset_inter_right _ Set.subset_union_right)
  have hI : i ≠ ∞ := fun h => hAO <| top_unique <| h ▸ hi_le_o
  have hw_eq : w = v + (o - i) := by
    have hw0 : w = v + o - i := ENNReal.eq_sub_of_add_eq hI hmod.symm
    rw [hw0]
    -- `(v + o) - i = v + (o - i)`.
    have hre : v + o - i = (o - i) + v := by
      rw [add_comm v o, ← ENNReal.sub_add_eq_add_sub hi_le_o hI]
    rw [hre, add_comm]
  have hstep : w - v = o - i := by
    rw [hw_eq, ENNReal.add_sub_cancel_left hAV]
  simp only [openDiff, v, o, w, i, a] at hstep hw_le_A hAV_le_w ⊢
  -- Change goals back through the `set` abbreviations.
  change a - v = (o - i) + (a - w)
  calc
    a - v = a - w + (w - v) := (tsub_add_tsub_cancel hw_le_A hAV_le_w).symm
    _ = a - w + (o - i) := by rw [hstep]
    _ = (o - i) + (a - w) := add_comm _ _


/-- **Subgoal** (Jones Lemma 5.3 / errata note 4): boolean-atom openDiffs over a
finite index set telescope to the mass of the union, when that mass is finite.
Insert step: split powerset by the new index, apply `openDiff.split`, cancel. -/
theorem boolean_atoms_sum_finset {D : Type*} [Dcpo D] {ι : Type*} [DecidableEq ι]
    (μ : ContValuation D) (s : Finset ι) (O : ι → ScottOpen D)
    (hfin : μ (ScottOpen.finsetUnion s O) ≠ ∞) :
    ∑ J ∈ s.powerset.filter (· ≠ ∅),
      openDiff μ (ScottOpen.finsetInter J O) (ScottOpen.finsetUnion (s \ J) O) =
      μ (ScottOpen.finsetUnion s O) := by
  classical
  induction s using Finset.induction_on generalizing O with
  | empty =>
    simp [ScottOpen.finsetUnion_carrier]
    exact (μ.strict _ (by simp [ScottOpen.finsetUnion_carrier])).symm
  | insert a s ha ih =>
    -- Crescents only depend on the carriers of their two arguments.
    have hcongr : ∀ {A A' V V' : ScottOpen D}, A.carrier = A'.carrier →
        V.carrier = V'.carrier → openDiff μ A V = openDiff μ A' V' := by
      intro A A' V V' hA hV
      have hI : (ScottOpen.inter A V).carrier = (ScottOpen.inter A' V').carrier := by
        change A.carrier ∩ V.carrier = A'.carrier ∩ V'.carrier
        rw [hA, hV]
      simp only [openDiff, ContValuation.congr_carrier μ hA, ContValuation.congr_carrier μ hI]
    -- Finiteness of the smaller union, and the induction hypothesis.
    have hUcar : (ScottOpen.finsetUnion (insert a s) O).carrier =
        (ScottOpen.union (O a) (ScottOpen.finsetUnion s O)).carrier := by
      simp [ScottOpen.union, Finset.set_biUnion_insert]
    have hs_le : μ (ScottOpen.finsetUnion s O) ≤
        μ (ScottOpen.union (O a) (ScottOpen.finsetUnion s O)) :=
      μ.mono _ _ Set.subset_union_right
    have hs_fin : μ (ScottOpen.finsetUnion s O) ≠ ∞ := fun h =>
      hfin <| top_unique <| by
        rw [← h, ContValuation.congr_carrier μ hUcar]; exact hs_le
    have hIH := ih O hs_fin
    -- Split the atoms of `insert a s` into those omitting `a` and those containing `a`.
    have hidx : (insert a s).powerset.filter (· ≠ ∅) =
        s.powerset.filter (· ≠ ∅) ∪ s.powerset.image (insert a) := by
      rw [Finset.powerset_insert, Finset.filter_union]
      congr 1
      refine Finset.filter_true_of_mem ?_
      intro K hK
      obtain ⟨K', _, rfl⟩ := Finset.mem_image.mp hK
      exact Finset.insert_ne_empty a K'
    have hdisj : Disjoint (s.powerset.filter (· ≠ ∅)) (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro J hJ hJ'
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hJ'
      have hsub : insert a K ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
      exact ha (hsub (Finset.mem_insert_self a K))
    have hinj : Set.InjOn (insert a : Finset ι → Finset ι) ↑s.powerset := by
      intro K hK K' hK' h
      have hK : a ∉ K := fun h' => ha (Finset.mem_powerset.mp hK h')
      have hK' : a ∉ K' := fun h' => ha (Finset.mem_powerset.mp hK' h')
      rw [← Finset.erase_insert hK, ← Finset.erase_insert hK', h]
    -- Atoms omitting `a`: the exterior gains `O a`.
    have hA : ∀ J ∈ s.powerset.filter (· ≠ ∅),
        openDiff μ (ScottOpen.finsetInter J O)
            (ScottOpen.finsetUnion (insert a s \ J) O) =
          openDiff μ (ScottOpen.finsetInter J O)
            (ScottOpen.union (ScottOpen.finsetUnion (s \ J) O) (O a)) := by
      intro J hJ
      have haJ : a ∉ J := fun h' =>
        ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1 h')
      refine hcongr rfl ?_
      rw [Finset.insert_sdiff_of_notMem _ haJ]
      simp [ScottOpen.union, Finset.set_biUnion_insert, Set.union_comm]
    -- Atoms containing `a`: the interior is cut by `O a`, the exterior is unchanged.
    have hC : ∀ K ∈ s.powerset,
        openDiff μ (ScottOpen.finsetInter (insert a K) O)
            (ScottOpen.finsetUnion (insert a s \ insert a K) O) =
          openDiff μ (ScottOpen.inter (ScottOpen.finsetInter K O) (O a))
            (ScottOpen.finsetUnion (s \ K) O) := by
      intro K hK
      have hsd : insert a s \ insert a K = s \ K := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hx | hx, hn⟩
          · exact absurd (Or.inl hx) hn
          · exact ⟨hx, fun h => hn (Or.inr h)⟩
        · rintro ⟨hx, hn⟩
          exact ⟨Or.inr hx, fun h => h.elim (fun h => ha (h ▸ hx)) hn⟩
      rw [hsd]
      refine hcongr ?_ rfl
      simp [ScottOpen.inter, Finset.set_biInter_insert, Set.inter_comm]
    -- `openDiff.split` on each atom of `s`, summed, and combined with the IH.
    have hsplit :
        ∑ J ∈ s.powerset.filter (· ≠ ∅),
            openDiff μ (ScottOpen.inter (ScottOpen.finsetInter J O) (O a))
              (ScottOpen.finsetUnion (s \ J) O) +
          ∑ J ∈ s.powerset.filter (· ≠ ∅),
            openDiff μ (ScottOpen.finsetInter J O)
              (ScottOpen.union (ScottOpen.finsetUnion (s \ J) O) (O a)) =
          μ (ScottOpen.finsetUnion s O) := by
      rw [← hIH, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J hJ => (split μ _ _ (O a) ?_).symm
      refine fun h => hfin <| top_unique <| by
        rw [← h]
        refine μ.mono _ _ ?_
        rintro x ⟨-, hx | hx⟩
        · obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
          exact Set.mem_iUnion₂.2
            ⟨i, Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hi).1, hxi⟩
        · exact Set.mem_iUnion₂.2 ⟨a, Finset.mem_insert_self a s, hx⟩
    -- The `K = ∅` contain-atom is the crescent `δ(O a, ⋃ s)`.
    have hempty : s.powerset.filter (fun K => ¬ K ≠ ∅) = {∅} := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_powerset, not_not, Finset.mem_singleton]
      exact ⟨And.right, fun h => ⟨h ▸ Finset.empty_subset s, h⟩⟩
    have hzero :
        openDiff μ (ScottOpen.inter (ScottOpen.finsetInter ∅ O) (O a))
            (ScottOpen.finsetUnion (s \ ∅) O) =
          μ (ScottOpen.union (O a) (ScottOpen.finsetUnion s O)) -
            μ (ScottOpen.finsetUnion s O) := by
      rw [← eq_union_sub μ _ _ hs_fin]
      refine hcongr ?_ ?_
      · simp [ScottOpen.inter]
      · rw [Finset.sdiff_empty]
    rw [hidx, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.sum_congr rfl hA, Finset.sum_congr rfl hC,
      ← Finset.sum_filter_add_sum_filter_not s.powerset (· ≠ ∅)
        (fun K => openDiff μ (ScottOpen.inter (ScottOpen.finsetInter K O) (O a))
          (ScottOpen.finsetUnion (s \ K) O)),
      hempty, Finset.sum_singleton, hzero, ← add_assoc, add_comm (∑ J ∈ _, _) (∑ J ∈ _, _),
      hsplit, add_tsub_cancel_of_le hs_le]
    exact (ContValuation.congr_carrier μ hUcar).symm

/-- **Subgoal** (Jones Lemma 5.3 / errata note 4): boolean-atom openDiffs on
`Fin m` telescope to the mass of the union. -/
theorem boolean_atoms_sum {D : Type*} [Dcpo D] {m : ℕ}
    (μ : ContValuation D) (O : Fin m → ScottOpen D)
    (hfin : μ (ScottOpen.finsetUnion (Finset.univ : Finset (Fin m)) O) ≠ ∞) :
    ∑ J ∈ (Finset.univ : Finset (Fin m)).powerset.filter (· ≠ ∅),
      openDiff μ (ScottOpen.finsetInter J O)
        (ScottOpen.finsetUnion ((Finset.univ : Finset (Fin m)) \ J) O) =
      μ (ScottOpen.finsetUnion (Finset.univ : Finset (Fin m)) O) :=
  boolean_atoms_sum_finset μ Finset.univ O hfin

end openDiff

end GoubaultLarrecq21
