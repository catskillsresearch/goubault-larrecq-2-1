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
public import GoubaultLarrecq21.Dissection
public import GoubaultLarrecq21.openDiff

@[expose] public section

open scoped ENNReal BigOperators
open Classical

namespace GoubaultLarrecq21

def IsSimpleValuation {D : Type*} [Dcpo D] (μ : ContValuation D) : Prop :=
  ∃ (n : ℕ) (α : Fin n → NNReal) (x : Fin n → D),
    ∀ U : ScottOpen D, μ U = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) U

namespace IsSimpleValuation

/-- **Subgoal** (Jones / Jung–Tix): finite simple valuations have finite total mass. -/
theorem total_lt_top {D : Type*} [Dcpo D]
    {μ : ContValuation D} (hμ : IsSimpleValuation μ) :
    μ (ScottOpen.univ D) < ⊤ := by
  obtain ⟨n, α, x, hμ⟩ := hμ
  have hsum :
      μ (ScottOpen.univ D) = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) (ScottOpen.univ D) :=
    hμ _
  have hdirac : ∀ i, dirac (x i) (ScottOpen.univ D) = 1 := by
    intro i
    exact (dirac.apply (x i) (ScottOpen.univ D)).1 (by trivial)
  simp only [hsum, hdirac, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.coe_lt_top

/-- **Subgoal** (Jones §5.1): `μ(D, r)` is simple when `r` and all crescent masses are finite. -/
theorem toValuation_isSimple {D : Type*} [ContinuousDcpo D]
    (Δ : Dissection D) (μ : ContValuation D)
    (r : NNReal) (hmass : ∀ i, Δ.mass μ i ≠ ∞) :
    IsSimpleValuation (Δ.toValuation μ (r : ℝ≥0∞)) := by
  refine ⟨Δ.n, fun i => r * (Δ.mass μ i).toNNReal, Δ.x, ?_⟩
  intro O
  have happly := Dissection.toValuation_apply Δ μ (r : ℝ≥0∞) O
  rw [happly]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : ((Δ.mass μ i).toNNReal : ℝ≥0∞) = Δ.mass μ i :=
    ENNReal.coe_toNNReal (hmass i)
  by_cases hx : Δ.x i ∈ O.carrier
  · have hdir : dirac (Δ.x i) O = 1 := (dirac.apply (Δ.x i) O).1 hx
    simp [hx, hdir, ENNReal.coe_mul, hm]
  · have hdir : dirac (Δ.x i) O = 0 := (dirac.apply (Δ.x i) O).2 hx
    simp [hx, hdir]

/-- **Subgoal** (Jones Lemma 5.3 / Thm 5.2): a finite way-below approx of `O` with
finite mass packages as a simple `μ(D, 1) ≤ μ` beating `t` on `O`. -/
theorem exists_simple_gt_on_open {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (O : ScottOpen D) {t : ℝ≥0∞} (_ht : t < μ O)
    {n : ℕ} {x : Fin n → D}
    (hxO : ∀ i, x i ∈ O.carrier)
    (hgt : t < μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)))
    (hLast : μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) ≠ ∞) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ ν ≤ μ ∧ t < ν O := by
  let Δ := Dissection.mkTelescoping (ScottOpen.empty D) x
  have hW : ∀ k : Fin (n + 1),
      μ (Dissection.telescopingW (ScottOpen.empty D) x k) ≠ ∞ := by
    intro k
    have hsub :
        (Dissection.telescopingW (ScottOpen.empty D) x k).carrier ⊆
          (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier :=
      Dissection.telescopingW_mono (ScottOpen.empty D) x (Nat.lt_succ_iff.mp k.isLt)
    exact fun h => hLast <| top_unique <| by rw [← h]; exact μ.mono _ _ hsub
  have hW' : ∀ i : Fin n,
      μ (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc) ≠ ∞ :=
    fun i => hW i.castSucc
  have hle : Δ.toValuation μ 1 ≤ μ :=
    Dissection.toValuation_le_empty x μ le_rfl hW
  have hmass_ne : ∀ i : Fin n, Δ.mass μ i ≠ ∞ := by
    intro i
    have hnest :
        (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc).carrier ⊆
          (Dissection.telescopingW (ScottOpen.empty D) x i.succ).carrier :=
      Dissection.telescopingW_mono (ScottOpen.empty D) x (Nat.le_succ _)
    have hstep :=
      Dissection.telescoping_step_mass μ (ScottOpen.empty D) x i (hW i.castSucc)
    have hform := Dissection.openDiff_eq_sub_of_le μ hnest
    have hs : μ (Dissection.telescopingW (ScottOpen.empty D) x i.succ) ≠ ∞ :=
      hW i.succ
    change openDiff μ (ScottOpen.wayBelow (x i))
        (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc) ≠ ∞
    rw [hstep, hform]
    exact ENNReal.sub_ne_top hs
  have hsimple : IsSimpleValuation (Δ.toValuation μ 1) :=
    toValuation_isSimple Δ μ (1 : NNReal) hmass_ne
  have hval : t < Δ.toValuation μ 1 O := by
    have happly := Dissection.toValuation_apply Δ μ 1 O
    have hsum :
        ∑ i : Fin n, (if x i ∈ O.carrier then (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
          ∑ i : Fin n, Δ.mass μ i :=
      Finset.sum_congr rfl fun i _ => by simp [hxO i]
    have htel :
        ∑ i : Fin n, Δ.mass μ i =
          μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) := by
      have h := Dissection.telescoping_sum_mass μ (ScottOpen.empty D) x hW'
      have hsub :
          (ScottOpen.empty D).carrier ⊆
            (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier :=
        Set.empty_subset _
      have hδ := Dissection.openDiff_eq_sub_of_le μ hsub
      simp only [Dissection.mkTelescoping_mass, hδ, μ.strict (ScottOpen.empty D) rfl,
        tsub_zero] at h
      simpa [Δ, Dissection.mkTelescoping_mass] using h
    have heq : Δ.toValuation μ 1 O =
        μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) := by
      rw [happly]
      change ∑ i : Fin n, (if x i ∈ O.carrier then (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
        μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n))
      rw [hsum, htel]
    rwa [heq]
  exact ⟨Δ.toValuation μ 1, hsimple, hle, hval⟩

/-- **Subgoal** (Jones §2.1.3 / §5.1): if `x ∈ O` then some `y ∈ O` has `y ≪ x`. -/
theorem exists_mem_wayBelow_of_mem_open {D : Type*} [ContinuousDcpo D]
    (O : ScottOpen D) {x : D} (hx : x ∈ O.carrier) :
    ∃ y, y ∈ O.carrier ∧ y ≪ x := by
  have hyU : x ∈ ⋃ z ∈ O.carrier, (ScottOpen.wayBelow z).carrier := by
    rw [← ScottOpen.eq_iUnion_wayBelow O]; exact hx
  obtain ⟨y, hyO, hyx⟩ := (Set.mem_iUnion₂).1 hyU
  exact ⟨y, hyO, (ScottOpen.wayBelow_mem y x).mp hyx⟩

/-- **Subgoal** (Jones §5.1): evaluation of a finite Dirac combination. -/
theorem finsetDirac_apply {D : Type*} [Dcpo D] {n : ℕ}
    (α : Fin n → ℝ≥0∞) (x : Fin n → D) (O : ScottOpen D) :
    ContValuation.finsetSum Finset.univ (fun i => ContValuation.smul (α i) (dirac (x i))) O =
      ∑ i : Fin n, (if x i ∈ O.carrier then α i else 0) := by
  rw [ContValuation.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContValuation.smul]
  by_cases hx : x i ∈ O.carrier
  · simp [dirac, hx]
  · simp [dirac, hx]

/-- **Subgoal** (Jones §5.1): a finite Dirac combination with finite NNReal weights is simple. -/
theorem isSimple_finsetDirac {D : Type*} [Dcpo D] {n : ℕ}
    (α : Fin n → NNReal) (x : Fin n → D) :
    IsSimpleValuation
      (ContValuation.finsetSum Finset.univ
        (fun i => ContValuation.smul (α i : ℝ≥0∞) (dirac (x i)))) :=
  ⟨n, α, x, fun O => by
    rw [finsetDirac_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : x i ∈ O.carrier
    · simp [hx, dirac]
    · simp [hx, dirac]⟩


/-- **Subgoal** (Jones Lemma 4.12): if `y i ≪ x i` then
`(1-ε) ∑ α_i η_{y_i} ≪ ∑ α_i η_{x_i}` for `0 < ε < 1` and finite `α`. -/
theorem smul_diracs_wayBelow {D : Type*} [ContinuousDcpo D] {n : ℕ}
    (α : Fin n → NNReal) (y x : Fin n → D) (hyx : ∀ i, y i ≪ x i)
    {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContValuation.finsetSum Finset.univ
        (fun i => ContValuation.smul ((1 - ε) * (α i : ℝ≥0∞)) (dirac (y i))) ≪
      ContValuation.finsetSum Finset.univ
        (fun i => ContValuation.smul (α i : ℝ≥0∞) (dirac (x i))) := by
  intro S hne hdir hle
  have hw : ∀ i, ∃ w : D, y i ≪ w ∧ w ≪ x i := fun i => WayBelow.interpolation (hyx i)
  choose w hyw hwx using hw
  have hWit : ∀ I : Finset (Fin n),
      ∃ ν ∈ S,
        (1 - ε) * ∑ i ∈ I, (α i : ℝ≥0∞) ≤
          ν (ScottOpen.finsetUnion I fun i => ScottOpen.wayBelow (w i)) := by
    intro I
    let U := ScottOpen.finsetUnion I fun i => ScottOpen.wayBelow (w i)
    have hsum_le :
        ∑ i ∈ I, (α i : ℝ≥0∞) ≤ Dcpo.dSup S hne hdir U := by
      have hsimple_le := hle U
      rw [finsetDirac_apply] at hsimple_le
      refine le_trans ?_ hsimple_le
      classical
      have hEq :
          ∑ i ∈ I, (α i : ℝ≥0∞) =
            ∑ i : Fin n, (if i ∈ I then (α i : ℝ≥0∞) else 0) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp) fun j hj => by
          simp [Finset.mem_filter.mp hj]
      rw [hEq]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hI' : i ∈ I
      · have hxU : x i ∈ U.carrier :=
          (Set.mem_iUnion₂).2
            ⟨i, hI', (ScottOpen.wayBelow_mem (w i) (x i)).mpr (hwx i)⟩
        simp [hI', hxU]
      · simp [hI']
    by_cases hz : ∑ i ∈ I, (α i : ℝ≥0∞) = 0
    · obtain ⟨ν, hν⟩ := hne
      exact ⟨ν, hν, by simp [hz]⟩
    · have ha_lt_top : ∑ i ∈ I, (α i : ℝ≥0∞) < ∞ :=
        ENNReal.sum_lt_top.mpr fun i _ => ENNReal.coe_lt_top
      have h1e : (1 - ε) < (1 : ℝ≥0∞) :=
        ENNReal.sub_lt_self (by norm_num) (by norm_num) hε0.ne'
      have hmul : (1 - ε) * ∑ i ∈ I, (α i : ℝ≥0∞) < ∑ i ∈ I, (α i : ℝ≥0∞) := by
        simpa using (ENNReal.mul_lt_mul_iff_left hz ha_lt_top.ne).2 h1e
      have hlt : (1 - ε) * ∑ i ∈ I, (α i : ℝ≥0∞) < Dcpo.dSup S hne hdir U :=
        hmul.trans_le hsum_le
      have hdsup_eq : Dcpo.dSup S hne hdir U = ⨆ ν : S, (ν : ContValuation D) U := rfl
      rw [hdsup_eq] at hlt
      obtain ⟨ν, hν⟩ := lt_iSup_iff.mp hlt
      exact ⟨ν, ν.2, hν.le⟩
  classical
  have hJoin :
      ∃ ν ∈ S, ∀ I : Finset (Fin n),
        (1 - ε) * ∑ i ∈ I, (α i : ℝ≥0∞) ≤
          ν (ScottOpen.finsetUnion I fun i => ScottOpen.wayBelow (w i)) := by
    have fold :
        ∀ t : Finset (Finset (Fin n)),
          ∃ ν ∈ S, ∀ I ∈ t,
            (1 - ε) * ∑ i ∈ I, (α i : ℝ≥0∞) ≤
              ν (ScottOpen.finsetUnion I fun i => ScottOpen.wayBelow (w i)) := by
      intro t
      induction t using Finset.induction with
      | empty =>
        obtain ⟨a, ha⟩ := hne
        exact ⟨a, ha, fun I hI => (Finset.notMem_empty I hI).elim⟩
      | insert I t hInot ih =>
        obtain ⟨νt, hνtS, hνt⟩ := ih
        obtain ⟨νI, hνIS, hνI⟩ := hWit I
        obtain ⟨ν, hνS, hνtν, hνIν⟩ := hdir νt hνtS νI hνIS
        refine ⟨ν, hνS, fun J hJ => ?_⟩
        rcases Finset.mem_insert.mp hJ with rfl | hJt
        · exact hνI.trans (hνIν _)
        · exact (hνt J hJt).trans (hνtν _)
    obtain ⟨ν, hνS, hν⟩ := fold (Finset.powerset Finset.univ)
    exact ⟨ν, hνS, fun I => hν I (by simp [Finset.mem_powerset])⟩
  obtain ⟨ν, hνS, hν⟩ := hJoin
  refine ⟨ν, hνS, ?_⟩
  intro O
  rw [finsetDirac_apply]
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i => y i ∈ O.carrier
  have hsum :
      ∑ i : Fin n, (if y i ∈ O.carrier then (1 - ε) * (α i : ℝ≥0∞) else 0) =
        (1 - ε) * ∑ i ∈ I, (α i : ℝ≥0∞) := by
    have h1 :
        ∑ i : Fin n, (if y i ∈ O.carrier then (1 - ε) * (α i : ℝ≥0∞) else 0) =
          ∑ i ∈ I, (1 - ε) * (α i : ℝ≥0∞) := by
      simp [I, Finset.sum_filter]
    rw [h1, ← Finset.mul_sum]
  have hU_sub :
      (ScottOpen.finsetUnion I fun i => ScottOpen.wayBelow (w i)).carrier ⊆ O.carrier := by
    intro z hz
    obtain ⟨i, hi, hzw⟩ := (Set.mem_iUnion₂).1 hz
    have hyO : y i ∈ O.carrier := (Finset.mem_filter.mp hi).2
    have hwiO : w i ∈ O.carrier := O.isUpper (WayBelow.le (hyw i)) hyO
    exact O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem (w i) z).mp hzw)) hwiO
  have hνO : (1 - ε) * ∑ i ∈ I, (α i : ℝ≥0∞) ≤ ν O :=
    (hν I).trans (ν.mono _ _ hU_sub)
  rwa [hsum]

/-- **Subgoal** (Jones Lemma 5.3 / §4.4): package a finite-mass telescoping approx of
`O` as a simple `ν ≪ μ` with `t < ν O`. -/
theorem exists_simple_wayBelow_gt_on_open {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (O : ScottOpen D) {t : ℝ≥0∞} (_ht : t < μ O)
    {n : ℕ} {x : Fin n → D}
    (hxO : ∀ i, x i ∈ O.carrier)
    (hgt : t < μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)))
    (hLast : μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) ≠ ∞) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ ν ≪ μ ∧ t < ν O := by
  let Δ := Dissection.mkTelescoping (ScottOpen.empty D) x
  have hW : ∀ k : Fin (n + 1),
      μ (Dissection.telescopingW (ScottOpen.empty D) x k) ≠ ∞ := by
    intro k
    have hsub :
        (Dissection.telescopingW (ScottOpen.empty D) x k).carrier ⊆
          (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier :=
      Dissection.telescopingW_mono (ScottOpen.empty D) x (Nat.lt_succ_iff.mp k.isLt)
    exact fun h => hLast <| top_unique <| by rw [← h]; exact μ.mono _ _ hsub
  have hmass_ne : ∀ i : Fin n, Δ.mass μ i ≠ ∞ := by
    intro i
    have hnest :
        (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc).carrier ⊆
          (Dissection.telescopingW (ScottOpen.empty D) x i.succ).carrier :=
      Dissection.telescopingW_mono (ScottOpen.empty D) x (Nat.le_succ _)
    have hstep :=
      Dissection.telescoping_step_mass μ (ScottOpen.empty D) x i (hW i.castSucc)
    have hform := Dissection.openDiff_eq_sub_of_le μ hnest
    change openDiff μ (ScottOpen.wayBelow (x i))
        (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc) ≠ ∞
    rw [hstep, hform]
    exact ENNReal.sub_ne_top (hW i.succ)
  let α : Fin n → NNReal := fun i => (Δ.mass μ i).toNNReal
  have hα : ∀ i, (α i : ℝ≥0∞) = Δ.mass μ i :=
    fun i => ENNReal.coe_toNNReal (hmass_ne i)
  let ν₀ : ContValuation D :=
    ContValuation.finsetSum Finset.univ
      (fun i => ContValuation.smul (α i : ℝ≥0∞) (dirac (x i)))
  have hν₀_toVal : ν₀ = Δ.toValuation μ 1 := by
    refine le_antisymm ?_ ?_ <;> intro O' <;>
      (rw [finsetDirac_apply, Dissection.toValuation_apply];
        exact le_of_eq (Finset.sum_congr rfl fun i _ => by
          simp [hα i, Δ, Dissection.mkTelescoping]))
  have hν₀O :
      ν₀ O = μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) := by
    rw [hν₀_toVal]
    have happly := Dissection.toValuation_apply Δ μ 1 O
    have hsum :
        ∑ i : Fin n, (if x i ∈ O.carrier then (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
          ∑ i : Fin n, Δ.mass μ i :=
      Finset.sum_congr rfl fun i _ => by simp [hxO i]
    have hW' : ∀ i : Fin n,
        μ (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc) ≠ ∞ :=
      fun i => hW i.castSucc
    have htel :
        ∑ i : Fin n, Δ.mass μ i =
          μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) := by
      have h := Dissection.telescoping_sum_mass μ (ScottOpen.empty D) x hW'
      have hsub :
          (ScottOpen.empty D).carrier ⊆
            (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier :=
        Set.empty_subset _
      have hδ := Dissection.openDiff_eq_sub_of_le μ hsub
      simp only [Dissection.mkTelescoping_mass, hδ, μ.strict (ScottOpen.empty D) rfl,
        tsub_zero] at h
      simpa [Δ, Dissection.mkTelescoping_mass] using h
    rw [happly]
    change ∑ i : Fin n, (if x i ∈ O.carrier then (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
      μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n))
    rw [hsum, htel]
  have hle₀ : ν₀ ≤ μ := by
    rw [hν₀_toVal]; exact Dissection.toValuation_le_empty x μ le_rfl hW
  have hval₀ : t < ν₀ O := by rwa [hν₀O]
  have ha_ne_top : ν₀ O ≠ ∞ := by rwa [hν₀O]
  have ha_pos : 0 < ν₀ O := bot_le.trans_lt hval₀
  -- Pick ε ∈ (0,1) with t < (1-ε) · ν₀(O).
  let ε : ℝ≥0∞ := (1 - t / ν₀ O) / 2
  have hquot : t / ν₀ O < 1 :=
    (ENNReal.div_lt_iff (Or.inl ha_pos.ne') (Or.inl ha_ne_top)).2 (by simpa using hval₀)
  have hgap : 0 < 1 - t / ν₀ O := tsub_pos_of_lt hquot
  have hε0 : 0 < ε := ENNReal.div_pos hgap.ne' (by norm_num)
  have hε_lt_gap : ε < 1 - t / ν₀ O :=
    ENNReal.half_lt_self hgap.ne' (ENNReal.sub_ne_top (by norm_num))
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt_gap tsub_le_self
  have htε : t < (1 - ε) * ν₀ O := by
    have hadd : ε + t / ν₀ O < 1 := lt_tsub_iff_right.mp hε_lt_gap
    have hquot' : t / ν₀ O < 1 - ε := lt_tsub_iff_left.mpr hadd
    exact (ENNReal.div_lt_iff (Or.inl ha_pos.ne') (Or.inl ha_ne_top)).1 hquot'
  -- Refine support points into `O`.
  have hy : ∀ i, ∃ y : D, y ∈ O.carrier ∧ y ≪ x i :=
    fun i => exists_mem_wayBelow_of_mem_open O (hxO i)
  choose y hyO hyx using hy
  let ν : ContValuation D :=
    ContValuation.finsetSum Finset.univ
      (fun i => ContValuation.smul ((1 - ε) * (α i : ℝ≥0∞)) (dirac (y i)))
  refine ⟨ν, ?isSimple, ?wayBelow, ?gt⟩
  · let β : Fin n → NNReal := fun i => ((1 - ε) * (α i : ℝ≥0∞)).toNNReal
    have hβ : ∀ i, (β i : ℝ≥0∞) = (1 - ε) * (α i : ℝ≥0∞) := fun i =>
      ENNReal.coe_toNNReal
        (ENNReal.mul_ne_top (ENNReal.sub_ne_top (by norm_num)) ENNReal.coe_ne_top)
    have hνβ :
        ν = ContValuation.finsetSum Finset.univ
          (fun i => ContValuation.smul (β i : ℝ≥0∞) (dirac (y i))) := by
      refine le_antisymm ?_ ?_ <;> intro U' <;>
        (rw [finsetDirac_apply, finsetDirac_apply];
          exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp [hβ i]))
    refine ⟨n, β, y, fun U => ?_⟩
    rw [hνβ, finsetDirac_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hyU : y i ∈ U.carrier <;> simp [dirac, hyU]
  · have hwb : ν ≪ ν₀ := smul_diracs_wayBelow α y x hyx hε0 hε1
    exact WayBelow.trans_le hwb hle₀
  · rw [finsetDirac_apply]
    have hsum :
        ∑ i : Fin n, (if y i ∈ O.carrier then (1 - ε) * (α i : ℝ≥0∞) else 0) =
          (1 - ε) * ν₀ O := by
      have h1 :
          ∑ i : Fin n, (if y i ∈ O.carrier then (1 - ε) * (α i : ℝ≥0∞) else 0) =
            ∑ i : Fin n, (1 - ε) * (α i : ℝ≥0∞) :=
        Finset.sum_congr rfl fun i _ => by simp [hyO i]
      have hν₀sum : ν₀ O = ∑ i : Fin n, (α i : ℝ≥0∞) := by
        rw [finsetDirac_apply]
        exact Finset.sum_congr rfl fun i _ => by simp [hxO i]
      rw [h1, ← Finset.mul_sum, hν₀sum]
    rwa [hsum]

/-- Simple valuations way-below `μ`. -/
def simpleWayBelow {D : Type*} [ContinuousDcpo D] (μ : ContValuation D) :
    Set (ContValuation D) :=
  { ν | IsSimpleValuation ν ∧ ν ≪ μ }

/-- **Subgoal** (Jones §5.1): mass of a finite union of opens is ≤ the sum of masses. -/
theorem mu_finsetUnion_le_sum {D : Type*} [Dcpo D] (μ : ContValuation D)
    {ι : Type*} (s : Finset ι) (U : ι → ScottOpen D) :
    μ (ScottOpen.finsetUnion s U) ≤ ∑ i ∈ s, μ (U i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hempty :
        (ScottOpen.finsetUnion (∅ : Finset ι) U).carrier = (ScottOpen.empty D).carrier := by
      simp [ScottOpen.finsetUnion_carrier, ScottOpen.empty]
    rw [ContValuation.congr_carrier μ hempty, μ.strict (ScottOpen.empty D) rfl]
    simp
  | insert a s ha ih =>
    have hcup :
        (ScottOpen.finsetUnion (insert a s) U).carrier =
          (U a).carrier ∪ (ScottOpen.finsetUnion s U).carrier := by
      ext y
      simp only [ScottOpen.finsetUnion_carrier, Set.mem_union, Set.mem_iUnion,
        Finset.mem_insert]
      constructor
      · rintro ⟨i, hi | hi, hy⟩
        · exact Or.inl (by cases hi; exact hy)
        · exact Or.inr ⟨i, hi, hy⟩
      · rintro (hy | ⟨i, hi, hy⟩)
        · exact ⟨a, Or.inl rfl, hy⟩
        · exact ⟨i, Or.inr hi, hy⟩
    have hcap :
        (ScottOpen.inter (U a) (ScottOpen.finsetUnion s U)).carrier =
          (U a).carrier ∩ (ScottOpen.finsetUnion s U).carrier := rfl
    have hmod :=
      μ.modular (U a) (ScottOpen.finsetUnion s U)
        (ScottOpen.finsetUnion (insert a s) U)
        (ScottOpen.inter (U a) (ScottOpen.finsetUnion s U)) hcup hcap
    have : μ (ScottOpen.finsetUnion (insert a s) U) ≤
        μ (U a) + μ (ScottOpen.finsetUnion s U) := by
      calc
        μ (ScottOpen.finsetUnion (insert a s) U)
            ≤ μ (ScottOpen.finsetUnion (insert a s) U) +
                μ (ScottOpen.inter (U a) (ScottOpen.finsetUnion s U)) :=
              le_self_add
        _ = μ (U a) + μ (ScottOpen.finsetUnion s U) := by rw [← hmod]
    refine this.trans ?_
    rw [Finset.sum_insert ha]
    exact add_le_add le_rfl ih

/-- **Subgoal** (Jones §4.4): if `μ(V_y) = ∞` then every finite multiple `r δ_y` is `≪ μ`. -/
theorem smul_dirac_wayBelow_of_top {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (y : D) {r : ℝ≥0∞} (hr : r ≠ ∞)
    (hy : μ (ScottOpen.wayBelow y) = ∞) :
    ContValuation.smul r (dirac y) ≪ μ := by
  intro S hne hdir hle
  have hge : ∞ ≤ Dcpo.dSup S hne hdir (ScottOpen.wayBelow y) := by
    simpa [hy] using hle (ScottOpen.wayBelow y)
  have hdsup : Dcpo.dSup S hne hdir (ScottOpen.wayBelow y) =
      ⨆ ν : S, (ν : ContValuation D) (ScottOpen.wayBelow y) := rfl
  rw [hdsup, top_le_iff] at hge
  have hr_lt : r < ⨆ ν : S, (ν : ContValuation D) (ScottOpen.wayBelow y) := by
    rw [hge]; exact hr.lt_top
  obtain ⟨ν, hν⟩ := lt_iSup_iff.mp hr_lt
  refine ⟨ν, ν.2, ?_⟩
  intro U
  simp only [ContValuation.smul]
  by_cases hyU : y ∈ U.carrier
  · have hVy : (ScottOpen.wayBelow y).carrier ⊆ U.carrier := by
      intro z hz
      exact U.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem y z).mp hz)) hyU
    have hlt : r < ν.1 U := hν.trans_le (ν.1.mono _ _ hVy)
    simpa [dirac, hyU] using hlt.le
  · simp [dirac, hyU]

/-- **Subgoal** (Jones Lemma 4.8 / Thm 5.2): a finite Dirac sum is `≤ ν` once it is
dominated on all finite unions of `V_{x_i}` (sufficient since `x_i ∈ O ⇒ V_{x_i} ⊆ O`). -/
theorem finsetDirac_le_of_le_on_wayBelow_unions {D : Type*} [ContinuousDcpo D]
    {n : ℕ} (α : Fin n → NNReal) (x : Fin n → D) (ν : ContValuation D)
    (h : ∀ K : Finset (Fin n),
      ∑ i ∈ K, (α i : ℝ≥0∞) ≤
        ν (ScottOpen.finsetUnion K fun i => ScottOpen.wayBelow (x i))) :
    ContValuation.finsetSum Finset.univ
        (fun i => ContValuation.smul (α i : ℝ≥0∞) (dirac (x i))) ≤ ν := by
  intro O
  rw [finsetDirac_apply]
  classical
  let K : Finset (Fin n) := Finset.univ.filter fun i => x i ∈ O.carrier
  have hsum :
      ∑ i : Fin n, (if x i ∈ O.carrier then (α i : ℝ≥0∞) else 0) =
        ∑ i ∈ K, (α i : ℝ≥0∞) := by
    simp [K, Finset.sum_filter]
  have hsub :
      (ScottOpen.finsetUnion K fun i => ScottOpen.wayBelow (x i)).carrier ⊆ O.carrier := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := (Set.mem_iUnion₂).1 hz
    have hxiO : x i ∈ O.carrier := (Finset.mem_filter.mp hi).2
    exact O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem (x i) z).mp hzi)) hxiO
  rw [hsum]
  exact (h K).trans (ν.mono _ _ hsub)

/-- **Subgoal** (Jones Cor 5.4 / §4.4): `ν ≪ μ` yields some `t < 1` with `ν ≤ t · μ`. -/
theorem exists_lt_one_smul_ge {D : Type*} [Dcpo D]
    {ν μ : ContValuation D} (h : ν ≪ μ) :
    ∃ t : ℝ≥0∞, t < 1 ∧ ν ≤ ContValuation.smul t μ := by
  let S : Set (ContValuation D) :=
    { τ | ∃ t : ℝ≥0∞, t < 1 ∧ τ = ContValuation.smul t μ }
  have hSne : S.Nonempty := ⟨ContValuation.smul 0 μ, 0, by norm_num, rfl⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    intro τ1 hτ1 τ2 hτ2
    obtain ⟨t1, ht1, rfl⟩ := hτ1
    obtain ⟨t2, ht2, rfl⟩ := hτ2
    refine ⟨ContValuation.smul (max t1 t2) μ, ?_, ?_, ?_⟩
    · exact ⟨max t1 t2, max_lt ht1 ht2, rfl⟩
    · intro U; exact mul_le_mul' (le_max_left _ _) le_rfl
    · intro U; exact mul_le_mul' (le_max_right _ _) le_rfl
  have hμS : μ ≤ Dcpo.dSup S hSne hSdir := by
    intro U
    change μ U ≤ ⨆ τ : S, (τ : ContValuation D) U
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    by_cases hμ0 : μ U = 0
    · simp [hμ0] at hc
    · have hc_ne_top : c ≠ ∞ := (lt_of_lt_of_le hc le_top).ne
      have hc' : c / μ U < 1 :=
        (ENNReal.div_lt_iff (Or.inl hμ0) (Or.inr hc_ne_top)).2 (by simpa using hc)
      obtain ⟨t, hct, ht1⟩ := exists_between hc'
      have htS : ContValuation.smul t μ ∈ S := ⟨t, ht1, rfl⟩
      have : c < (ContValuation.smul t μ) U := by
        simp only [ContValuation.smul]
        exact (ENNReal.div_lt_iff (Or.inl hμ0) (Or.inr hc_ne_top)).1 hct
      exact this.le.trans (le_iSup (fun τ : S => (τ : ContValuation D) U) ⟨_, htS⟩)
  obtain ⟨τ, hτS, hντ⟩ := h S hSne hSdir hμS
  obtain ⟨t, ht, rfl⟩ := hτS
  exact ⟨t, ht, hντ⟩

/-- **Subgoal** (Jones §4.4 / Lemma 4.12): refine a simple `ν ≤ μ` to a simple
`ρ ≪ μ` with the same finite-support shape scaled by `(1-ε)` on lower points.
(Naive `ν ≤ t·μ` with `t < 1` does **not** imply `ν ≪ μ` — Jones 4.11 needs
lower support points.) -/
theorem exists_simple_wayBelow_le {D : Type*} [ContinuousDcpo D]
    {ν μ : ContValuation D} (hν : IsSimpleValuation ν) (hle : ν ≤ μ)
    {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : ContValuation D, IsSimpleValuation ρ ∧ ρ ≪ μ ∧
      ρ ≤ ContValuation.smul (1 - ε) ν := by
  obtain ⟨n, α, x, hνeq⟩ := hν
  have hy : ∀ i, ∃ y : D, y ≪ x i := fun i =>
    Exists.elim (ContinuousDcpo.wayBelow_nonempty (x i)) fun y hy => ⟨y, hy⟩
  choose y hyx using hy
  let ρ : ContValuation D :=
    ContValuation.finsetSum Finset.univ
      (fun i => ContValuation.smul ((1 - ε) * (α i : ℝ≥0∞)) (dirac (y i)))
  refine ⟨ρ, ?isSimple, ?wayBelow, ?le⟩
  · let β : Fin n → NNReal := fun i => ((1 - ε) * (α i : ℝ≥0∞)).toNNReal
    have hβ : ∀ i, (β i : ℝ≥0∞) = (1 - ε) * (α i : ℝ≥0∞) := fun i =>
      ENNReal.coe_toNNReal
        (ENNReal.mul_ne_top (ENNReal.sub_ne_top (by norm_num)) ENNReal.coe_ne_top)
    have hρβ :
        ρ = ContValuation.finsetSum Finset.univ
          (fun i => ContValuation.smul (β i : ℝ≥0∞) (dirac (y i))) := by
      refine le_antisymm ?_ ?_ <;> intro U <;>
        (rw [finsetDirac_apply, finsetDirac_apply];
          exact le_of_eq (Finset.sum_congr rfl fun i _ => by simp [hβ i]))
    refine ⟨n, β, y, fun U => ?_⟩
    rw [hρβ, finsetDirac_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hyU : y i ∈ U.carrier <;> simp [dirac, hyU]
  · have hνform :
        ν = ContValuation.finsetSum Finset.univ
          (fun i => ContValuation.smul (α i : ℝ≥0∞) (dirac (x i))) := by
      refine le_antisymm ?_ ?_ <;> intro O <;>
        (rw [hνeq O, finsetDirac_apply];
          exact le_of_eq (Finset.sum_congr rfl fun i _ => by
            by_cases hx : x i ∈ O.carrier <;> simp [dirac, hx]))
    have hwb : ρ ≪ ν := by
      rw [hνform]
      exact smul_diracs_wayBelow α y x hyx hε0 hε1
    exact WayBelow.trans_le hwb hle
  · intro O
    simp only [ContValuation.smul]
    rw [finsetDirac_apply, hνeq O]
    have hterm : ∀ i,
        (if y i ∈ O.carrier then (1 - ε) * (α i : ℝ≥0∞) else 0) ≤
          (1 - ε) * ((α i : ℝ≥0∞) * dirac (x i) O) := by
      intro i
      by_cases hyO : y i ∈ O.carrier
      · have hxO : x i ∈ O.carrier :=
          O.isUpper (WayBelow.le (hyx i)) hyO
        simp [hyO, dirac, hxO]
      · simp [hyO]
    calc
      ∑ i : Fin n, (if y i ∈ O.carrier then (1 - ε) * (α i : ℝ≥0∞) else 0)
          ≤ ∑ i : Fin n, (1 - ε) * ((α i : ℝ≥0∞) * dirac (x i) O) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = (1 - ε) * ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) O := by
            rw [← Finset.mul_sum]

/-- **Subgoal** (Jones Lemma 5.3 crescent step): approximate finite crescent mass
`δ_μ(O, V)` by a telescoping simple `ν ≤ μ` with `r · δ ≤ ν(O ∪ V)`. -/
theorem exists_simple_le_gt_on_crescent {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (O V : ScottOpen D)
    {r : ℝ≥0∞} (_hr0 : 0 < r) (hr1 : r < 1)
    (hV : μ V ≠ ∞) (hδfin : openDiff μ O V ≠ ∞) :
    ∃ (ν : ContValuation D) (n : ℕ) (x : Fin n → D),
      IsSimpleValuation ν ∧ ν ≤ μ ∧
        (∀ i, x i ∈ O.carrier ∧ x i ∉ V.carrier) ∧
        r * openDiff μ O V ≤ ν (ScottOpen.union O V) := by
  by_cases hδ0 : openDiff μ O V = 0
  · refine ⟨ContValuation.zero, 0, Fin.elim0,
      ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩,
      fun U => bot_le, ?_, ?_⟩
    · intro i; exact nomatch i
    · simp [hδ0, ContValuation.zero]
  · have hδpos : 0 < openDiff μ O V := bot_lt_iff_ne_bot.mpr hδ0
    have hrt : r * openDiff μ O V < openDiff μ O V := by
      simpa using (ENNReal.mul_lt_mul_iff_left hδpos.ne' hδfin).2 hr1
    obtain ⟨n, x, hx, hgt⟩ :=
      Dissection.exists_telescoping_openDiff_gt μ O V hV hrt
    let Δ := Dissection.mkTelescoping V x
    have hWlast :
        μ (Dissection.telescopingW V x (Fin.last n)) ≠ ∞ := by
      have hVle :
          V.carrier ⊆ (Dissection.telescopingW V x (Fin.last n)).carrier :=
        fun _ hy => Or.inl hy
      have hWn_le_δ :
          openDiff μ (Dissection.telescopingW V x (Fin.last n)) V ≤
            openDiff μ O V := by
        rw [Dissection.openDiff_eq_sub_of_le μ hVle, openDiff.eq_union_sub μ O V hV]
        refine tsub_le_tsub_right (μ.mono _ _ ?_) _
        intro z hz
        simp only [Dissection.telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier,
          Set.mem_union, Set.mem_iUnion] at hz ⊢
        exact hz.elim Or.inr fun ⟨i, _, hzi⟩ =>
          Or.inl (O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem _ _).mp hzi)) (hx i).1)
      intro htop
      have hδtop :
          openDiff μ (Dissection.telescopingW V x (Fin.last n)) V = ∞ := by
        rw [Dissection.openDiff_eq_sub_of_le μ hVle, htop]
        exact ENNReal.top_sub hV
      exact hδfin <| top_unique (hδtop ▸ hWn_le_δ)
    have hW : ∀ k : Fin (n + 1),
        μ (Dissection.telescopingW V x k) ≠ ∞ := by
      intro k htop
      have hsub :
          (Dissection.telescopingW V x k).carrier ⊆
            (Dissection.telescopingW V x (Fin.last n)).carrier :=
        Dissection.telescopingW_mono V x (Nat.lt_succ_iff.mp k.isLt)
      exact hWlast <| top_unique (htop ▸ μ.mono _ _ hsub)
    have hle : Δ.toValuation μ 1 ≤ μ :=
      Dissection.toValuation_le_telescoping V x μ le_rfl hW
    have hmass_ne : ∀ i : Fin n, Δ.mass μ i ≠ ∞ := by
      intro i
      have hnest :
          (Dissection.telescopingW V x i.castSucc).carrier ⊆
            (Dissection.telescopingW V x i.succ).carrier :=
        Dissection.telescopingW_mono V x (Nat.le_succ _)
      have hstep :=
        Dissection.telescoping_step_mass μ V x i (hW i.castSucc)
      have hform := Dissection.openDiff_eq_sub_of_le μ hnest
      change openDiff μ (ScottOpen.wayBelow (x i))
          (Dissection.telescopingW V x i.castSucc) ≠ ∞
      rw [hstep, hform]
      exact ENNReal.sub_ne_top (hW i.succ)
    have hsimple : IsSimpleValuation (Δ.toValuation μ 1) :=
      toValuation_isSimple Δ μ (1 : NNReal) hmass_ne
    refine ⟨Δ.toValuation μ 1, n, x, hsimple, hle, hx, ?_⟩
    have hxUV : ∀ i, Δ.x i ∈ (ScottOpen.union O V).carrier := fun i =>
      Or.inl (by simpa [Δ, Dissection.mkTelescoping] using (hx i).1)
    have hW' : ∀ i : Fin n, μ (Dissection.telescopingW V x i.castSucc) ≠ ∞ :=
      fun i => hW i.castSucc
    have htel :
        ∑ i : Fin n, Δ.mass μ i =
          openDiff μ (Dissection.telescopingW V x (Fin.last n)) V := by
      have h := Dissection.telescoping_sum_mass μ V x hW'
      simpa [Δ, Dissection.mkTelescoping_mass] using h
    have hδW :
        Δ.toValuation μ 1 (ScottOpen.union O V) =
          openDiff μ (Dissection.telescopingW V x (Fin.last n)) V := by
      rw [Dissection.toValuation_apply]
      change
          (∑ i : Fin n, if Δ.x i ∈ (ScottOpen.union O V).carrier then
            (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
            openDiff μ (Dissection.telescopingW V x (Fin.last n)) V
      have hsum :
          (∑ i : Fin n, if Δ.x i ∈ (ScottOpen.union O V).carrier then
            (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
            ∑ i : Fin n, Δ.mass μ i :=
        Finset.sum_congr rfl fun i _ => by simp [hxUV i]
      rw [hsum, htel]
    exact hgt.le.trans (le_of_eq hδW.symm)

/-- **Subgoal** (Jones Lemma 5.3, errata note 5): for opens `O_0..O_{m-1}` and
`0 < r < 1`, a simple `ν ≤ μ` with `r · μ(⋃_{i∈B} O_i) ≤ ν(⋃_{i∈B} O_i)` whenever
the union has finite mass. (When the mass is `∞`, NNReal-simple valuations cannot
meet `∞ ≤ ν(U)`; callers use a Dirac-of-top edge as in `wayBelow_basis`.) -/
theorem exists_simple_le_gt_on_opens {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) {m : ℕ} (O : Fin m → ScottOpen D)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ ν ≤ μ ∧
      ∀ B : Finset (Fin m),
        μ (ScottOpen.finsetUnion B O) ≠ ∞ →
          r * μ (ScottOpen.finsetUnion B O) ≤
            ν (ScottOpen.finsetUnion B O) := by
  -- Boolean-atom telescoping dissections (Jones pp. 93–94 / errata note 4).
  induction m with
  | zero =>
    refine ⟨ContValuation.zero, ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩,
      fun U => bot_le, ?_⟩
    intro B _
    have hB : B = ∅ := Subsingleton.elim _ _
    have hempty :
        (ScottOpen.finsetUnion B O).carrier = (ScottOpen.empty D).carrier := by
      simp [hB, ScottOpen.finsetUnion_carrier, ScottOpen.empty]
    rw [ContValuation.zero, ContValuation.congr_carrier μ hempty,
      μ.strict (ScottOpen.empty D) rfl]
    simp
  | succ m ih =>
    cases m with
    | zero =>
      -- One open: reduce to `exists_simple_gt_on_open` on finite-mass `O 0`.
      clear ih
      let O0 : ScottOpen D := O 0
      have hB_dichotomy (B : Finset (Fin 1)) : B = ∅ ∨ B = Finset.univ := by
        cases Finset.eq_empty_or_nonempty B with
        | inl h => exact Or.inl h
        | inr hne =>
          refine Or.inr (Finset.eq_univ_of_forall fun i => ?_)
          obtain ⟨j, hj⟩ := hne
          rwa [Fin.eq_zero i, ← Fin.eq_zero j]
      have hU_univ :
          (ScottOpen.finsetUnion (Finset.univ : Finset (Fin 1)) O).carrier = O0.carrier := by
        ext y
        constructor
        · intro hy
          obtain ⟨i, _, hyi⟩ := (Set.mem_iUnion₂).1 hy
          rwa [Fin.eq_zero i] at hyi
        · intro hy
          exact (Set.mem_iUnion₂).2 ⟨0, Finset.mem_univ _, hy⟩
      have hU_empty :
          (ScottOpen.finsetUnion (∅ : Finset (Fin 1)) O).carrier =
            (ScottOpen.empty D).carrier := by
        simp [ScottOpen.finsetUnion_carrier, ScottOpen.empty]
      by_cases h0 : μ O0 = 0
      · refine ⟨ContValuation.zero,
          ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩,
          fun U => bot_le, ?_⟩
        intro B _hfin
        rcases hB_dichotomy B with rfl | rfl
        · rw [ContValuation.zero, ContValuation.congr_carrier μ hU_empty,
            μ.strict (ScottOpen.empty D) rfl]
          simp
        · rw [ContValuation.zero, ContValuation.congr_carrier μ hU_univ, h0]
          simp
      · by_cases htop : μ O0 = ∞
        · refine ⟨ContValuation.zero,
            ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩,
            fun U => bot_le, ?_⟩
          intro B hfin
          rcases hB_dichotomy B with rfl | rfl
          · rw [ContValuation.zero, ContValuation.congr_carrier μ hU_empty,
              μ.strict (ScottOpen.empty D) rfl]
            simp
          · rw [ContValuation.congr_carrier μ hU_univ] at hfin
            exact (hfin htop).elim
        · have hμpos : 0 < μ O0 := bot_lt_iff_ne_bot.mpr h0
          have hrt : r * μ O0 < μ O0 := by
            simpa using (ENNReal.mul_lt_mul_iff_left hμpos.ne' htop).2 hr1
          obtain ⟨n, x, hxO, hgt⟩ :=
            Dissection.exists_finsetApprox_gt_on_open μ O0 hrt
          have hLast :
              μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) ≠ ∞ := by
            intro hTop
            have hsub :
                (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier ⊆
                  O0.carrier := by
              intro z hz
              simp only [Dissection.telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier,
                Set.mem_union, Set.mem_iUnion, ScottOpen.empty] at hz
              rcases hz with hE | ⟨i, _, hzi⟩
              · exact hE.elim
              · exact O0.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem (x i) z).mp hzi))
                  (hxO i)
            exact htop <| top_unique (hTop ▸ μ.mono _ _ hsub)
          obtain ⟨ν, hsimple, hleν, hνgt⟩ :=
            exists_simple_gt_on_open μ O0 hrt hxO hgt hLast
          refine ⟨ν, hsimple, hleν, ?_⟩
          intro B _hfin
          rcases hB_dichotomy B with rfl | rfl
          · rw [ContValuation.congr_carrier μ hU_empty, ContValuation.congr_carrier ν hU_empty,
              μ.strict (ScottOpen.empty D) rfl, ν.strict (ScottOpen.empty D) rfl]
            simp
          · rw [ContValuation.congr_carrier μ hU_univ, ContValuation.congr_carrier ν hU_univ]
            exact hνgt.le
    | succ m' =>
      -- Boolean atoms for `m ≥ 2` (Jones pp. 93–94 / errata note 4):
      -- for each nonempty `J`, approximate crescent
      -- `C_J = (⋂_{i∈J} O_i) \ (⋃_{i∉J} O_i)` by `mkTelescoping` / `toValuation_le_telescoping`,
      -- then `finsetSum` the atom valuations (scale so the sum stays `≤ μ`).
      clear ih
      sorry

/-- **Subgoal** (Jones Thm 5.2 / Lemma 5.3): join two simples way-below `μ` under a
common simple still way-below `μ`. -/
theorem exists_simple_wayBelow_join {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (a b : ContValuation D)
    (haS : IsSimpleValuation a) (ha : a ≪ μ)
    (hbS : IsSimpleValuation b) (hb : b ≪ μ) :
    ∃ c : ContValuation D, (IsSimpleValuation c ∧ c ≪ μ) ∧ a ≤ c ∧ b ≤ c := by
  obtain ⟨t1, ht1, ha1⟩ := exists_lt_one_smul_ge ha
  obtain ⟨t2, ht2, hb1⟩ := exists_lt_one_smul_ge hb
  -- Plan: apply Lemma 5.3 to the merged support opens `V_{x_i}`, `V_{y_j}` with
  -- `r > max t1 t2`, get `ν ≤ μ` dominating both; refine by
  -- `exists_simple_wayBelow_le` (Lemma 4.12) to a common `c ≪ μ` still above `a,b`
  -- (parameter choice `t < r(1-ε)` keeps the finite `V`-union test).
  have := @exists_simple_le_gt_on_opens D _ μ
  have := @finsetDirac_le_of_le_on_wayBelow_unions D _
  have := @exists_simple_wayBelow_le D _ a μ haS
  have := ht1; have := ht2; have := ha1; have := hb1
  sorry

/-- **Subgoal** (Jones Thm 5.2 / Cor 5.4): simple valuations way-below `μ` form a
directed basis with lub `μ`. -/
theorem wayBelow_basis {D : Type*} [ContinuousDcpo D] (μ : ContValuation D) :
    ∃ s : Set (ContValuation D),
      s.Nonempty ∧
      (∀ ν ∈ s, IsSimpleValuation ν ∧ ν ≪ μ) ∧
      DirectedOn (· ≤ ·) s ∧
      IsLUB s μ := by
  refine ⟨simpleWayBelow μ, ?_, fun ν hν => hν, ?_, ?_⟩
  · refine ⟨ContValuation.zero, ?isSimple, ?wayBelow⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩
    · intro s hsne _hdir _hle
      obtain ⟨a, ha⟩ := hsne
      exact ⟨a, ha, fun U => bot_le⟩
  · intro a ha b hb
    obtain ⟨c, hc, hac, hbc⟩ := exists_simple_wayBelow_join μ a b ha.1 ha.2 hb.1 hb.2
    exact ⟨c, hc, hac, hbc⟩
  · refine ⟨fun ν hν => WayBelow.le hν.2, fun ub hub => ?_⟩
    intro O
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    obtain ⟨n, x, hxO, hgt⟩ := Dissection.exists_finsetApprox_gt_on_open μ O ht
    by_cases hLast : μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) = ∞
    · -- Infinite-mass approx: some `V_{x_i}` is infinite; take a large finite Dirac.
      have hex : ∃ i, μ (ScottOpen.wayBelow (x i)) = ∞ := by
        by_contra h
        push Not at h
        have hWfin :
            μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) ≠ ∞ := by
          have hEq :
              (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier =
                (ScottOpen.finsetUnion (Finset.univ : Finset (Fin n))
                  fun i => ScottOpen.wayBelow (x i)).carrier := by
            simp [Dissection.telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier,
              ScottOpen.empty]
          have hμEq := ContValuation.congr_carrier μ hEq
          have hle :=
            mu_finsetUnion_le_sum μ (Finset.univ : Finset (Fin n))
              fun i => ScottOpen.wayBelow (x i)
          intro htop
          have hsum_top : ∑ i : Fin n, μ (ScottOpen.wayBelow (x i)) = ∞ := by
            rw [← hμEq, htop] at hle
            exact top_unique hle
          exact (ENNReal.sum_ne_top.mpr fun i _ => h i) hsum_top
        exact hWfin hLast
      obtain ⟨i, hi⟩ := hex
      obtain ⟨y, hyO, hyx⟩ := exists_mem_wayBelow_of_mem_open O (hxO i)
      have hy_top : μ (ScottOpen.wayBelow y) = ∞ := by
        have hsub : (ScottOpen.wayBelow (x i)).carrier ⊆ (ScottOpen.wayBelow y).carrier := by
          intro z hz
          have hxz : x i ≪ z := (ScottOpen.wayBelow_mem (x i) z).mp hz
          exact (ScottOpen.wayBelow_mem y z).mpr (WayBelow.trans_le hyx (WayBelow.le hxz))
        exact top_unique <| hi.symm ▸ μ.mono _ _ hsub
      have ht_lt_top : t < ∞ := lt_of_lt_of_le ht le_top
      obtain ⟨r, htr, _hr_top⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht_lt_top
      let ν : ContValuation D := ContValuation.smul (r : ℝ≥0∞) (dirac y)
      have hsimple : IsSimpleValuation ν :=
        ⟨1, fun _ => r, fun _ => y, fun U => by
          simp [ν, ContValuation.smul, Fin.sum_univ_one]⟩
      have hwb : ν ≪ μ := smul_dirac_wayBelow_of_top μ y ENNReal.coe_ne_top hy_top
      have hνt : t < ν O := by
        have : dirac y O = 1 := (dirac.apply y O).1 hyO
        simp only [ν, ContValuation.smul, this, mul_one]
        exact htr
      exact hνt.le.trans (hub ⟨hsimple, hwb⟩ O)
    · obtain ⟨ν, hsimple, hwb, hνt⟩ :=
        exists_simple_wayBelow_gt_on_open μ O ht hxO hgt hLast
      have hmem : ν ∈ simpleWayBelow μ := ⟨hsimple, hwb⟩
      exact hνt.le.trans (hub hmem O)

/-- **Subgoal** (Jones Cor. 5.4): package the simple way-below basis as a
`ContinuousDcpo` structure on `V(D)`. -/
noncomputable def continuousDcpo_of_wayBelow_basis {D : Type*} [ContinuousDcpo D]
    (hbasis : ∀ μ : ContValuation D,
      ∃ s : Set (ContValuation D),
        s.Nonempty ∧
        (∀ ν ∈ s, IsSimpleValuation ν ∧ ν ≪ μ) ∧
        DirectedOn (· ≤ ·) s ∧
        IsLUB s μ) :
    ContinuousDcpo (ContValuation D) :=
  let hne : ∀ μ : ContValuation D, {ν : ContValuation D | ν ≪ μ}.Nonempty := fun μ => by
    refine ⟨ContValuation.zero, fun s hsne _hdir _hle => ?_⟩
    obtain ⟨a, ha⟩ := hsne
    exact ⟨a, ha, fun U => bot_le⟩
  let hdir : ∀ μ : ContValuation D, DirectedOn (· ≤ ·) {ν | ν ≪ μ} := fun μ a ha b hb => by
    obtain ⟨s, hneS, hs, hdirS, hlub⟩ := hbasis μ
    have hdSup : Dcpo.dSup s hneS hdirS = μ :=
      IsLUB.unique (Dcpo.isLUB_dSup s hneS hdirS) hlub
    have hx_le : μ ≤ Dcpo.dSup s hneS hdirS := hdSup.symm.le
    obtain ⟨σ, hσ, haσ⟩ := ha s hneS hdirS hx_le
    obtain ⟨τ, hτ, hbτ⟩ := hb s hneS hdirS hx_le
    obtain ⟨ρ, hρ, hσρ, hτρ⟩ := hdirS σ hσ τ hτ
    exact ⟨ρ, (hs ρ hρ).2, haσ.trans hσρ, hbτ.trans hτρ⟩
  let hdSup : ∀ μ : ContValuation D,
      Dcpo.dSup {ν | ν ≪ μ} (hne μ) (hdir μ) = μ := fun μ => by
    obtain ⟨s, hneS, hs, hdirS, hlub⟩ := hbasis μ
    have hdSup_s : Dcpo.dSup s hneS hdirS = μ :=
      IsLUB.unique (Dcpo.isLUB_dSup s hneS hdirS) hlub
    refine le_antisymm ?_ ?_
    · exact Dcpo.dSup_le _ _ _ fun ν hν => WayBelow.le hν
    · have hsub : ∀ ν ∈ s, ν ≤ Dcpo.dSup {τ | τ ≪ μ} (hne μ) (hdir μ) := by
        intro ν hν
        exact Dcpo.le_dSup _ _ _ (hs ν hν).2
      have : Dcpo.dSup s hneS hdirS ≤ Dcpo.dSup {τ | τ ≪ μ} (hne μ) (hdir μ) :=
        Dcpo.dSup_le _ _ _ hsub
      rwa [hdSup_s] at this
  { wayBelow_nonempty := hne, wayBelow_directed := hdir, wayBelow_dSup := hdSup }

/-- Jones Cor. 5.4: `V(D)` is a continuous dcpo whenever `D` is. -/
noncomputable instance instContinuousDcpoContValuation (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (ContValuation D) :=
  continuousDcpo_of_wayBelow_basis wayBelow_basis

/-- **Subgoal** (Jones / Jung–Tix): interpolate a way-below constraint through a simple.
Needs denseness of ≪ among simples (Jones §4.4); not just domination in the basis. -/
theorem basis_interpolation {D : Type*} [ContinuousDcpo D]
    {σ μ : ContValuation D} (h : σ ≪ μ) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ σ ≪ ν ∧ ν ≤ μ :=
  sorry

end IsSimpleValuation

end GoubaultLarrecq21
