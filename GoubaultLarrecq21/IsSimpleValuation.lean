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

/-- **Subgoal** (Jones §5.1): sum of two simples is simple (concatenate supports). -/
theorem isSimple_add {D : Type*} [Dcpo D] {μ ν : ContValuation D}
    (hμ : IsSimpleValuation μ) (hν : IsSimpleValuation ν) :
    IsSimpleValuation (ContValuation.add μ ν) := by
  obtain ⟨n, α, x, hμeq⟩ := hμ
  obtain ⟨k, β, y, hνeq⟩ := hν
  refine ⟨n + k, Fin.addCases α β, Fin.addCases x y, fun U => ?_⟩
  simp only [ContValuation.add]
  rw [hμeq, hνeq, Fin.sum_univ_add]
  refine congrArg₂ _ ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => by simp [Fin.addCases_left]
  · exact Finset.sum_congr rfl fun j _ => by simp [Fin.addCases_right]

/-- **Subgoal** (Jones §5.1): finite sum of simples is simple. -/
theorem isSimple_finsetSum {D : Type*} [Dcpo D] {ι : Type*} (s : Finset ι)
    (v : ι → ContValuation D) (hv : ∀ i ∈ s, IsSimpleValuation (v i)) :
    IsSimpleValuation (ContValuation.finsetSum s v) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun U => ?_⟩
    simp [ContValuation.finsetSum_apply]
  | insert a s ha ih =>
    have hadd :
        ContValuation.finsetSum (insert a s) v =
          ContValuation.add (v a) (ContValuation.finsetSum s v) := by
      refine le_antisymm ?_ ?_ <;> intro U <;>
        simp [ContValuation.finsetSum_apply, ContValuation.add, Finset.sum_insert ha,
          add_comm]
    rw [hadd]
    exact isSimple_add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))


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
`δ_μ(O, V)` by a telescoping simple `ν ≤ μ` with `r · δ ≤ ν(O ∪ V)`, and with
the pointwise bound `ν W ≤ δ_μ(W ∩ (O ∪ V), W ∩ V)` used for atom summation. -/
theorem exists_simple_le_gt_on_crescent {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (O V : ScottOpen D)
    {r : ℝ≥0∞} (_hr0 : 0 < r) (hr1 : r < 1)
    (hV : μ V ≠ ∞) (hδfin : openDiff μ O V ≠ ∞) :
    ∃ (ν : ContValuation D) (n : ℕ) (x : Fin n → D),
      IsSimpleValuation ν ∧ ν ≤ μ ∧
        (∀ i, x i ∈ O.carrier ∧ x i ∉ V.carrier) ∧
        r * openDiff μ O V ≤ ν (ScottOpen.union O V) ∧
        (∀ W : ScottOpen D,
          ν W ≤ openDiff μ (ScottOpen.inter W (ScottOpen.union O V))
            (ScottOpen.inter W V)) ∧
        (∀ W W' : ScottOpen D,
          (∀ i, x i ∈ W.carrier ↔ x i ∈ W'.carrier) → ν W = ν W') := by
  by_cases hδ0 : openDiff μ O V = 0
  · refine ⟨ContValuation.zero, 0, Fin.elim0,
      ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩,
      fun U => bot_le, ?_, ?_, ?_, ?_⟩
    · intro i; exact nomatch i
    · simp [hδ0, ContValuation.zero]
    · intro W; simp [ContValuation.zero, openDiff]
    · intro W W' _; simp [ContValuation.zero]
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
    have hWfin : ∀ k : Fin (n + 1),
        μ (Dissection.telescopingW V x k) ≠ ∞ := by
      intro k htop
      have hsub :
          (Dissection.telescopingW V x k).carrier ⊆
            (Dissection.telescopingW V x (Fin.last n)).carrier :=
        Dissection.telescopingW_mono V x (Nat.lt_succ_iff.mp k.isLt)
      exact hWlast <| top_unique (htop ▸ μ.mono _ _ hsub)
    have hle : Δ.toValuation μ 1 ≤ μ :=
      Dissection.toValuation_le_telescoping V x μ le_rfl hWfin
    have hmass_ne : ∀ i : Fin n, Δ.mass μ i ≠ ∞ := by
      intro i
      have hnest :
          (Dissection.telescopingW V x i.castSucc).carrier ⊆
            (Dissection.telescopingW V x i.succ).carrier :=
        Dissection.telescopingW_mono V x (Nat.le_succ _)
      have hstep :=
        Dissection.telescoping_step_mass μ V x i (hWfin i.castSucc)
      have hform := Dissection.openDiff_eq_sub_of_le μ hnest
      change openDiff μ (ScottOpen.wayBelow (x i))
          (Dissection.telescopingW V x i.castSucc) ≠ ∞
      rw [hstep, hform]
      exact ENNReal.sub_ne_top (hWfin i.succ)
    have hsimple : IsSimpleValuation (Δ.toValuation μ 1) :=
      toValuation_isSimple Δ μ (1 : NNReal) hmass_ne
    refine ⟨Δ.toValuation μ 1, n, x, hsimple, hle, hx, ?_, ?_, ?_⟩
    · have hxUV : ∀ i, Δ.x i ∈ (ScottOpen.union O V).carrier := fun i =>
        Or.inl (by simpa [Δ, Dissection.mkTelescoping] using (hx i).1)
      have hW' : ∀ i : Fin n, μ (Dissection.telescopingW V x i.castSucc) ≠ ∞ :=
        fun i => hWfin i.castSucc
      have htel :
          ∑ i : Fin n, Δ.mass μ i =
            openDiff μ (Dissection.telescopingW V x (Fin.last n)) V := by
        have h := Dissection.telescoping_sum_mass μ V x hW'
        simpa [Δ, Dissection.mkTelescoping_mass] using h
      have hδUV :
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
      exact hgt.le.trans (le_of_eq hδUV.symm)
    · intro S
      have hbound :=
        Dissection.toValuation_le_openDiff_telescoping V x μ S le_rfl hWfin
      refine hbound.trans ?_
      -- `W_last ⊆ O ∪ V` since each `x i ∈ O` (upper set) and telescoping starts at `V`.
      have hWlast_sub :
          (Dissection.telescopingW V x (Fin.last n)).carrier ⊆
            (ScottOpen.union O V).carrier := by
        intro z hz
        simp only [Dissection.telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier,
          Set.mem_union, Set.mem_iUnion] at hz ⊢
        refine hz.elim Or.inr fun ⟨i, _, hzi⟩ => Or.inl ?_
        exact O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem _ _).mp hzi)) (hx i).1
      have hRlast_sub :
          (ScottOpen.inter S (Dissection.telescopingW V x (Fin.last n))).carrier ⊆
            (ScottOpen.inter S (ScottOpen.union O V)).carrier :=
        Set.inter_subset_inter_right _ hWlast_sub
      have hSV : μ (ScottOpen.inter S V) ≠ ∞ := fun h =>
        hV <| top_unique <| h ▸ μ.mono _ _ Set.inter_subset_right
      exact openDiff.mono_left μ hRlast_sub hSV
    · intro W W' hWW
      rw [Dissection.toValuation_apply, Dissection.toValuation_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hWi : Δ.x i ∈ W.carrier
      · have hW'i : Δ.x i ∈ W'.carrier := (hWW i).mp hWi
        simp [hWi, hW'i]
      · have hW'i : Δ.x i ∉ W'.carrier := fun h' => hWi ((hWW i).mpr h')
        simp [hWi, hW'i]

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
      -- Boolean atoms for `m ≥ 2` (Jones pp. 93–94 / errata note 4).
      clear ih
      classical
      let Atoms : Finset (Finset (Fin (m' + 1 + 1))) :=
        Finset.univ.powerset.filter (· ≠ ∅)
      let Inter (J : Finset (Fin (m' + 1 + 1))) : ScottOpen D :=
        ScottOpen.finsetInter J O
      let Ext (J : Finset (Fin (m' + 1 + 1))) : ScottOpen D :=
        ScottOpen.finsetUnion (Finset.univ \ J) O
      -- Use `Inter ∩ Ext` as the crescent base so `μ Ext = ∞` is allowed whenever
      -- `Inter ∩ Ext` is finite (since `openDiff Inter Ext = openDiff Inter (Inter ∩ Ext)`).
      let VJ (J : Finset (Fin (m' + 1 + 1))) : ScottOpen D :=
        ScottOpen.inter (Inter J) (Ext J)
      have hδVJ (J : Finset (Fin (m' + 1 + 1))) :
          openDiff μ (Inter J) (VJ J) = openDiff μ (Inter J) (Ext J) := by
        simp only [openDiff, VJ, ScottOpen.inter]
        congr 1
        refine ContValuation.congr_carrier μ ?_
        ext z
        simp only [Set.mem_inter_iff]
        tauto
      let νAtom : Finset (Fin (m' + 1 + 1)) → ContValuation D := fun J =>
        if hne : J ≠ ∅ then
          if hV : μ (VJ J) ≠ ∞ then
            if hδ : openDiff μ (Inter J) (Ext J) ≠ ∞ then
              Classical.choose
                (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                  (by simpa [hδVJ J] using hδ))
            else ContValuation.zero
          else ContValuation.zero
        else ContValuation.zero
      have hνAtom_simple : ∀ J ∈ Atoms, IsSimpleValuation (νAtom J) := by
        intro J hJ
        have hne : J ≠ ∅ := (Finset.mem_filter.mp hJ).2
        have : νAtom J =
            if hV : μ (VJ J) ≠ ∞ then
              if hδ : openDiff μ (Inter J) (Ext J) ≠ ∞ then
                Classical.choose
                  (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                    (by simpa [hδVJ J] using hδ))
              else ContValuation.zero
            else ContValuation.zero := by
          simp only [νAtom, dite_eq_left hne]
        rw [this]
        split_ifs with hV hδ
        · obtain ⟨_, _, hsimple, _, _, _, _, _⟩ :=
            Classical.choose_spec
              (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                (by simpa [hδVJ J] using hδ))
          exact hsimple
        · exact ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩
        · exact ⟨0, Fin.elim0, Fin.elim0, fun U => by simp [ContValuation.zero]⟩
      have hνAtom_le : ∀ J ∈ Atoms, νAtom J ≤ μ := by
        intro J hJ
        have hne : J ≠ ∅ := (Finset.mem_filter.mp hJ).2
        have : νAtom J =
            if hV : μ (VJ J) ≠ ∞ then
              if hδ : openDiff μ (Inter J) (Ext J) ≠ ∞ then
                Classical.choose
                  (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                    (by simpa [hδVJ J] using hδ))
              else ContValuation.zero
            else ContValuation.zero := by
          simp only [νAtom, dite_eq_left hne]
        rw [this]
        split_ifs with hV hδ
        · obtain ⟨_, _, _, hle, _, _, _, _⟩ :=
            Classical.choose_spec
              (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                (by simpa [hδVJ J] using hδ))
          exact hle
        · exact fun U => bot_le
        · exact fun U => bot_le
      let ν : ContValuation D := ContValuation.finsetSum Atoms νAtom
      have hsimple : IsSimpleValuation ν :=
        isSimple_finsetSum Atoms νAtom hνAtom_simple
      have hνAtom_bound (J : Finset (Fin (m' + 1 + 1))) (hJ : J ∈ Atoms) (S : ScottOpen D)
          (hSExt : μ (ScottOpen.inter S (Ext J)) ≠ ∞) :
          νAtom J S ≤
            openDiff μ (ScottOpen.inter S (Inter J)) (ScottOpen.inter S (Ext J)) := by
        have hne : J ≠ ∅ := (Finset.mem_filter.mp hJ).2
        have hrewrite : νAtom J =
            if hV : μ (VJ J) ≠ ∞ then
              if hδ : openDiff μ (Inter J) (Ext J) ≠ ∞ then
                Classical.choose
                  (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                    (by simpa [hδVJ J] using hδ))
              else ContValuation.zero
            else ContValuation.zero := by
          simp only [νAtom, dite_eq_left hne]
        rw [hrewrite]
        split_ifs with hV hδ
        · obtain ⟨_, _, _, _, _, _, hW, _⟩ :=
            Classical.choose_spec
              (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                (by simpa [hδVJ J] using hδ))
          refine (hW S).trans ?_
          -- `openDiff(S ∩ (Inter ∪ VJ), S ∩ VJ) = openDiff(S ∩ Inter, S ∩ Ext)`.
          have hL :
              (ScottOpen.inter S (ScottOpen.union (Inter J) (VJ J))).carrier =
                (ScottOpen.inter S (Inter J)).carrier := by
            ext z
            simp only [VJ, ScottOpen.inter, ScottOpen.union, Set.mem_inter_iff, Set.mem_union]
            constructor
            · intro ⟨hzS, h⟩
              exact h.elim (fun hI => ⟨hzS, hI⟩) (fun ⟨hI, _⟩ => ⟨hzS, hI⟩)
            · intro ⟨hzS, hI⟩
              exact ⟨hzS, Or.inl hI⟩
          have hR :
              (ScottOpen.inter S (VJ J)).carrier =
                (ScottOpen.inter (ScottOpen.inter S (Inter J))
                  (ScottOpen.inter S (Ext J))).carrier := by
            ext z
            simp only [VJ, ScottOpen.inter, Set.mem_inter_iff]
            tauto
          have hinter :
              (ScottOpen.inter
                  (ScottOpen.inter S (ScottOpen.union (Inter J) (VJ J)))
                  (ScottOpen.inter S (VJ J))).carrier =
                (ScottOpen.inter (ScottOpen.inter S (Inter J))
                  (ScottOpen.inter S (Ext J))).carrier := by
            -- `(S ∩ (I ∪ VJ)) ∩ (S ∩ VJ) = S ∩ VJ = (S ∩ I) ∩ (S ∩ Ext)`.
            have h1 :
                (ScottOpen.inter
                    (ScottOpen.inter S (ScottOpen.union (Inter J) (VJ J)))
                    (ScottOpen.inter S (VJ J))).carrier =
                  (ScottOpen.inter S (VJ J)).carrier := by
              ext z
              simp only [ScottOpen.inter, ScottOpen.union, Set.mem_inter_iff, Set.mem_union]
              constructor
              · exact And.right
              · intro ⟨hzS, hzV⟩
                exact ⟨⟨hzS, Or.inr hzV⟩, ⟨hzS, hzV⟩⟩
            simpa [h1] using hR
          simp only [openDiff, ContValuation.congr_carrier μ hL,
            ContValuation.congr_carrier μ hinter]
          exact le_rfl
        · exact bot_le
        · exact bot_le
      refine ⟨ν, hsimple, ?hle, ?hB⟩
      · intro S
        by_cases hStop : μ S = ∞
        · exact hStop ▸ le_top
        · have hSne : μ S ≠ ∞ := hStop
          rw [ContValuation.finsetSum_apply]
          -- Reduce to boolean-atom openDiffs of `S ∩ O_i`.
          let O' : Fin (m' + 1 + 1) → ScottOpen D := fun i => ScottOpen.inter S (O i)
          have hU'fin : μ (ScottOpen.finsetUnion Finset.univ O') ≠ ∞ := fun h =>
            hSne <| top_unique <| h ▸ μ.mono _ _ fun z hz => by
              simp only [ScottOpen.finsetUnion_carrier, O', ScottOpen.inter, Set.mem_iUnion] at hz ⊢
              obtain ⟨i, _, hzi⟩ := hz
              exact hzi.1
          have hatom := openDiff.boolean_atoms_sum μ O' hU'fin
          have hterm : ∀ J ∈ Atoms,
              νAtom J S ≤
                openDiff μ (ScottOpen.finsetInter J O')
                  (ScottOpen.finsetUnion (Finset.univ \ J) O') := by
            intro J hJ
            have hSExt : μ (ScottOpen.inter S (Ext J)) ≠ ∞ := fun h =>
              hSne <| top_unique <| h ▸ μ.mono _ _ Set.inter_subset_left
            refine (hνAtom_bound J hJ S hSExt).trans ?_
            -- Identify `S ∩ Inter J` / `S ∩ Ext J` with Inter/Ext of `O'`.
            have hI :
                (ScottOpen.inter S (Inter J)).carrier =
                  (ScottOpen.finsetInter J O').carrier := by
              simp only [Inter, O', ScottOpen.inter, ScottOpen.finsetInter_carrier]
              ext z
              simp only [Set.mem_inter_iff, Set.mem_iInter]
              constructor
              · intro ⟨hzS, hzI⟩ i hi
                exact ⟨hzS, hzI i hi⟩
              · intro hz
                have hne : J ≠ ∅ := (Finset.mem_filter.mp hJ).2
                obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
                refine ⟨(hz j hj).1, fun i hi => (hz i hi).2⟩
            have hE :
                (ScottOpen.inter S (Ext J)).carrier =
                  (ScottOpen.finsetUnion (Finset.univ \ J) O').carrier := by
              simp only [Ext, O', ScottOpen.inter, ScottOpen.finsetUnion_carrier]
              ext z
              simp only [Set.mem_inter_iff, Set.mem_iUnion]
              constructor
              · intro ⟨hzS, ⟨i, hi, hzi⟩⟩
                exact ⟨i, hi, ⟨hzS, hzi⟩⟩
              · intro ⟨i, hi, hzS, hzi⟩
                exact ⟨hzS, ⟨i, hi, hzi⟩⟩
            have hIeq : ScottOpen.inter S (Inter J) = ScottOpen.finsetInter J O' :=
              SetLike.coe_injective hI
            have hEeq : ScottOpen.inter S (Ext J) =
                ScottOpen.finsetUnion (Finset.univ \ J) O' :=
              SetLike.coe_injective hE
            rw [hIeq, hEeq]
          refine (Finset.sum_le_sum hterm).trans ?_
          -- Atoms = univ.powerset.filter (≠ ∅), so hatom applies.
          have hatom' :
              ∑ J ∈ Atoms,
                  openDiff μ (ScottOpen.finsetInter J O')
                    (ScottOpen.finsetUnion (Finset.univ \ J) O') =
                μ (ScottOpen.finsetUnion Finset.univ O') := by
            simpa [Atoms] using hatom
          rw [hatom']
          exact μ.mono _ _ fun z hz => by
            simp only [ScottOpen.finsetUnion_carrier, O', ScottOpen.inter, Set.mem_iUnion] at hz ⊢
            obtain ⟨i, _, hzi⟩ := hz
            exact hzi.1
      · intro B hμB
        let UB := ScottOpen.finsetUnion B O
        -- Atoms that meet `B` carry all the mass of `UB` (boolean partition).
        let AtomsB : Finset (Finset (Fin (m' + 1 + 1))) :=
          Atoms.filter fun J => (J ∩ B).Nonempty
        have hδ_sum :
            ∑ J ∈ AtomsB, openDiff μ (Inter J) (Ext J) = μ UB := by
          -- Full boolean atoms of `UB ∩ O_i` telescope to `μ UB`.
          let O' : Fin (m' + 1 + 1) → ScottOpen D := fun i => ScottOpen.inter UB (O i)
          have hU' :
              (ScottOpen.finsetUnion Finset.univ O').carrier = UB.carrier := by
            ext z
            constructor
            · intro hz
              simp only [ScottOpen.finsetUnion_carrier, O', ScottOpen.inter,
                Set.mem_iUnion, Set.mem_inter_iff] at hz
              obtain ⟨_i, _, hzUB, _⟩ := hz
              exact hzUB
            · intro hzUB
              obtain ⟨i, hiB, hzi⟩ := (Set.mem_iUnion₂).1 hzUB
              exact (Set.mem_iUnion₂).2
                ⟨i, Finset.mem_univ _, ⟨hzUB, hzi⟩⟩
          have hU'fin : μ (ScottOpen.finsetUnion Finset.univ O') ≠ ∞ := fun h =>
            hμB <| top_unique <| by
              rw [← h, ContValuation.congr_carrier μ hU']
          have hatom := openDiff.boolean_atoms_sum μ O' hU'fin
          -- Identify atom openDiffs of `O'` with those of `(Inter, Ext)` on `AtomsB`,
          -- and show atoms missing `B` contribute 0.
          have hcongr_openDiff {A A' V V' : ScottOpen D}
              (hA : A.carrier = A'.carrier) (hV : V.carrier = V'.carrier) :
              openDiff μ A V = openDiff μ A' V' := by
            have hI : (ScottOpen.inter A V).carrier =
                (ScottOpen.inter A' V').carrier := by
              change A.carrier ∩ V.carrier = A'.carrier ∩ V'.carrier
              rw [hA, hV]
            simp only [openDiff, ContValuation.congr_carrier μ hA,
              ContValuation.congr_carrier μ hI]
          have hInterO' (J : Finset (Fin (m' + 1 + 1))) (hne : J ≠ ∅) :
              (ScottOpen.finsetInter J O').carrier =
                (ScottOpen.inter UB (Inter J)).carrier := by
            simp only [Inter, O', ScottOpen.inter, ScottOpen.finsetInter_carrier]
            ext z
            simp only [Set.mem_inter_iff, Set.mem_iInter]
            constructor
            · intro hz
              obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
              exact ⟨(hz j hj).1, fun i hi => (hz i hi).2⟩
            · intro ⟨hzUB, hzI⟩ i hi
              exact ⟨hzUB, hzI i hi⟩
          have hExtO' (J : Finset (Fin (m' + 1 + 1))) :
              (ScottOpen.finsetUnion (Finset.univ \ J) O').carrier =
                (ScottOpen.inter UB (Ext J)).carrier := by
            ext z
            constructor
            · intro hz
              simp only [O', ScottOpen.inter, ScottOpen.finsetUnion_carrier,
                Set.mem_iUnion, Set.mem_inter_iff] at hz
              obtain ⟨i, hi, hzUB, hzi⟩ := hz
              exact ⟨hzUB, (Set.mem_iUnion₂).2 ⟨i, hi, hzi⟩⟩
            · intro hz
              obtain ⟨hzUB, hzE⟩ := hz
              obtain ⟨i, hi, hzi⟩ := (Set.mem_iUnion₂).1 hzE
              exact (Set.mem_iUnion₂).2 ⟨i, hi, ⟨hzUB, hzi⟩⟩
          have hδO' (J : Finset (Fin (m' + 1 + 1))) (hne : J ≠ ∅) :
              openDiff μ (ScottOpen.finsetInter J O')
                  (ScottOpen.finsetUnion (Finset.univ \ J) O') =
                openDiff μ (ScottOpen.inter UB (Inter J))
                  (ScottOpen.inter UB (Ext J)) :=
            hcongr_openDiff (hInterO' J hne) (hExtO' J)
          have hδ_outside (J : Finset (Fin (m' + 1 + 1)))
              (hne : J ≠ ∅) (hdisjJB : J ∩ B = ∅) :
              openDiff μ (ScottOpen.finsetInter J O')
                  (ScottOpen.finsetUnion (Finset.univ \ J) O') = 0 := by
            rw [hδO' J hne]
            refine openDiff.eq_zero_of_subset μ ?_
            intro z hz
            have hzUB : z ∈ UB.carrier := hz.1
            obtain ⟨b, hbB, hzb⟩ := (Set.mem_iUnion₂).1 hzUB
            have hbJ : b ∉ J := by
              intro hbJ
              exact Finset.notMem_empty b (hdisjJB ▸ Finset.mem_inter.mpr ⟨hbJ, hbB⟩)
            exact ⟨hzUB,
              (Set.mem_iUnion₂).2 ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbJ⟩, hzb⟩⟩
          have hδ_inside (J : Finset (Fin (m' + 1 + 1))) (hJ : J ∈ AtomsB) :
              openDiff μ (ScottOpen.finsetInter J O')
                  (ScottOpen.finsetUnion (Finset.univ \ J) O') =
                openDiff μ (Inter J) (Ext J) := by
            have hAtoms : J ∈ Atoms := (Finset.mem_filter.mp hJ).1
            have hne : J ≠ ∅ := (Finset.mem_filter.mp hAtoms).2
            have hmeet : (J ∩ B).Nonempty := (Finset.mem_filter.mp hJ).2
            rw [hδO' J hne]
            have hInter_sub : (Inter J).carrier ⊆ UB.carrier := by
              obtain ⟨j, hj⟩ := hmeet
              have hjJ : j ∈ J := (Finset.mem_inter.mp hj).1
              have hjB : j ∈ B := (Finset.mem_inter.mp hj).2
              intro z hz
              simp only [Inter, ScottOpen.finsetInter_carrier, Set.mem_iInter] at hz
              exact (Set.mem_iUnion₂).2 ⟨j, hjB, hz j hjJ⟩
            have hL :
                (ScottOpen.inter UB (Inter J)).carrier = (Inter J).carrier := by
              ext z; exact ⟨And.right, fun hz => ⟨hInter_sub hz, hz⟩⟩
            have hR :
                (ScottOpen.inter (ScottOpen.inter UB (Inter J))
                  (ScottOpen.inter UB (Ext J))).carrier =
                  (ScottOpen.inter (Inter J) (Ext J)).carrier := by
              ext z
              simp only [ScottOpen.inter, Set.mem_inter_iff]
              constructor
              · intro ⟨⟨_, hzI⟩, ⟨_, hzE⟩⟩
                exact ⟨hzI, hzE⟩
              · intro ⟨hzI, hzE⟩
                exact ⟨⟨hInter_sub hzI, hzI⟩, ⟨hInter_sub hzI, hzE⟩⟩
            simp only [openDiff, ContValuation.congr_carrier μ hL,
              ContValuation.congr_carrier μ hR]
          have hsum_all :
              ∑ J ∈ Atoms,
                  openDiff μ (ScottOpen.finsetInter J O')
                    (ScottOpen.finsetUnion (Finset.univ \ J) O') =
                μ (ScottOpen.finsetUnion Finset.univ O') := by
            simpa [Atoms] using hatom
          let AtomsOut : Finset (Finset (Fin (m' + 1 + 1))) :=
            Atoms.filter fun J => ¬(J ∩ B).Nonempty
          have hpartition : Atoms = AtomsB ∪ AtomsOut := by
            ext J
            simp only [AtomsB, AtomsOut, Finset.mem_union, Finset.mem_filter]
            constructor
            · intro h
              by_cases hne : (J ∩ B).Nonempty
              · exact Or.inl ⟨h, hne⟩
              · exact Or.inr ⟨h, hne⟩
            · intro h
              exact h.elim And.left And.left
          have hdisjAB : Disjoint AtomsB AtomsOut := by
            refine Finset.disjoint_left.mpr ?_
            intro J hB hN
            exact (Finset.mem_filter.mp hN).2 (Finset.mem_filter.mp hB).2
          have hsum_out :
              ∑ J ∈ AtomsOut,
                  openDiff μ (ScottOpen.finsetInter J O')
                    (ScottOpen.finsetUnion (Finset.univ \ J) O') = 0 := by
            refine Finset.sum_eq_zero fun J hJ => ?_
            have hAtoms : J ∈ Atoms := (Finset.mem_filter.mp hJ).1
            have hne : J ≠ ∅ := (Finset.mem_filter.mp hAtoms).2
            have hEmpty : J ∩ B = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hJ).2
            exact hδ_outside J hne hEmpty
          have hsum_in :
              ∑ J ∈ AtomsB,
                  openDiff μ (ScottOpen.finsetInter J O')
                    (ScottOpen.finsetUnion (Finset.univ \ J) O') =
                ∑ J ∈ AtomsB, openDiff μ (Inter J) (Ext J) :=
            Finset.sum_congr rfl fun J hJ => hδ_inside J hJ
          have hμUB : μ (ScottOpen.finsetUnion Finset.univ O') = μ UB :=
            ContValuation.congr_carrier μ hU'
          calc
            ∑ J ∈ AtomsB, openDiff μ (Inter J) (Ext J)
                = ∑ J ∈ AtomsB,
                    openDiff μ (ScottOpen.finsetInter J O')
                      (ScottOpen.finsetUnion (Finset.univ \ J) O') := hsum_in.symm
            _ = ∑ J ∈ AtomsB,
                    openDiff μ (ScottOpen.finsetInter J O')
                      (ScottOpen.finsetUnion (Finset.univ \ J) O') +
                  ∑ J ∈ AtomsOut,
                    openDiff μ (ScottOpen.finsetInter J O')
                      (ScottOpen.finsetUnion (Finset.univ \ J) O') := by
                  rw [hsum_out, add_zero]
            _ = ∑ J ∈ AtomsB ∪ AtomsOut,
                    openDiff μ (ScottOpen.finsetInter J O')
                      (ScottOpen.finsetUnion (Finset.univ \ J) O') :=
                  (Finset.sum_union hdisjAB).symm
            _ = ∑ J ∈ Atoms,
                    openDiff μ (ScottOpen.finsetInter J O')
                      (ScottOpen.finsetUnion (Finset.univ \ J) O') := by
                  rw [← hpartition]
            _ = μ UB := by rw [hsum_all, hμUB]
        have hatom_gt (J : Finset (Fin (m' + 1 + 1))) (hJ : J ∈ AtomsB) :
            r * openDiff μ (Inter J) (Ext J) ≤ νAtom J UB := by
          have hAtoms : J ∈ Atoms := (Finset.mem_filter.mp hJ).1
          have hne : J ≠ ∅ := (Finset.mem_filter.mp hAtoms).2
          have hmeet : (J ∩ B).Nonempty := (Finset.mem_filter.mp hJ).2
          have hrewrite : νAtom J =
              if hV : μ (VJ J) ≠ ∞ then
                if hδ : openDiff μ (Inter J) (Ext J) ≠ ∞ then
                  Classical.choose
                    (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                      (by simpa [hδVJ J] using hδ))
                else ContValuation.zero
              else ContValuation.zero := by
            simp only [νAtom, dite_eq_left hne]
          rw [hrewrite]
          split_ifs with hV hδ
          · obtain ⟨_, x, _, _, hx, hgt, _, hcongr⟩ :=
              Classical.choose_spec
                (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                  (by simpa [hδVJ J] using hδ))
            -- Support points lie in `Inter \\ Ext ⊆ UB` since `J ∩ B ≠ ∅`.
            have hxUB : ∀ i, x i ∈ UB.carrier := by
              intro i
              obtain ⟨j, hj⟩ := hmeet
              have hjJ : j ∈ J := (Finset.mem_inter.mp hj).1
              have hjB : j ∈ B := (Finset.mem_inter.mp hj).2
              have hxI := (hx i).1
              have : x i ∈ (O j).carrier := by
                have : (Inter J).carrier ⊆ (O j).carrier := by
                  intro z hz
                  simp only [Inter, ScottOpen.finsetInter_carrier, Set.mem_iInter] at hz
                  exact hz j hjJ
                exact this hxI
              exact (Set.mem_iUnion₂).2 ⟨j, hjB, this⟩
            have hxUV : ∀ i, x i ∈ (ScottOpen.union (Inter J) (VJ J)).carrier :=
              fun i => Or.inl (hx i).1
            have hleUB :
                Classical.choose
                    (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                      (by simpa [hδVJ J] using hδ))
                  (ScottOpen.union (Inter J) (VJ J)) ≤
                Classical.choose
                    (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                      (by simpa [hδVJ J] using hδ))
                  UB := by
              refine le_of_eq (hcongr _ _ fun i => ?_)
              exact ⟨fun _ => hxUB i, fun _ => hxUV i⟩
            have hgt' :
                r * openDiff μ (Inter J) (Ext J) ≤
                  Classical.choose
                      (exists_simple_le_gt_on_crescent μ (Inter J) (VJ J) hr0 hr1 hV
                        (by simpa [hδVJ J] using hδ))
                    (ScottOpen.union (Inter J) (VJ J)) := by
              simpa [hδVJ J] using hgt
            exact hgt'.trans hleUB
          · -- `openDiff = ∞` is impossible: `Inter ⊆ UB` has finite mass under `hμB`.
            have hInter_le : μ (Inter J) ≤ μ UB := by
              obtain ⟨j, hj⟩ := hmeet
              have hjJ : j ∈ J := (Finset.mem_inter.mp hj).1
              have hjB : j ∈ B := (Finset.mem_inter.mp hj).2
              refine μ.mono _ _ ?_
              intro z hz
              simp only [Inter, ScottOpen.finsetInter_carrier, Set.mem_iInter] at hz
              exact (Set.mem_iUnion₂).2 ⟨j, hjB, hz j hjJ⟩
            have hInter_fin : μ (Inter J) ≠ ∞ := fun h =>
              hμB <| top_unique <| h ▸ hInter_le
            exact (hδ (openDiff.le_left μ _ _ |>.trans_lt (lt_top_iff_ne_top.mpr hInter_fin) |>.ne)).elim
          · -- `VJ = Inter ∩ Ext` infinite ⇒ `Inter` infinite, contradicting `Inter ⊆ UB`.
            have hInter_le : μ (Inter J) ≤ μ UB := by
              obtain ⟨j, hj⟩ := hmeet
              have hjJ : j ∈ J := (Finset.mem_inter.mp hj).1
              have hjB : j ∈ B := (Finset.mem_inter.mp hj).2
              refine μ.mono _ _ ?_
              intro z hz
              simp only [Inter, ScottOpen.finsetInter_carrier, Set.mem_iInter] at hz
              exact (Set.mem_iUnion₂).2 ⟨j, hjB, hz j hjJ⟩
            have hInter_fin : μ (Inter J) ≠ ∞ := fun h =>
              hμB <| top_unique <| h ▸ hInter_le
            exact (hV (fun htop => hInter_fin <| top_unique <|
              htop ▸ μ.mono _ _ Set.inter_subset_left)).elim
        calc
          r * μ UB = r * ∑ J ∈ AtomsB, openDiff μ (Inter J) (Ext J) := by rw [hδ_sum]
          _ = ∑ J ∈ AtomsB, r * openDiff μ (Inter J) (Ext J) := by
              rw [Finset.mul_sum]
          _ ≤ ∑ J ∈ AtomsB, νAtom J UB :=
              Finset.sum_le_sum fun J hJ => hatom_gt J hJ
          _ ≤ ∑ J ∈ Atoms, νAtom J UB :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun _ _ _ => bot_le
          _ = ν UB := (ContValuation.finsetSum_apply _ _ _).symm

/-- **Subgoal** (Jones Lemma 4.8 / Thm 5.2): a valuation forced below every `c'` that passes
finitely many tests `g ≤ c'(G)`, each strict under `μ` (`g < μ G`) or trivial (`g = 0`),
is way-below `μ`. -/
theorem wayBelow_of_finite_strict_tests {D : Type*} [Dcpo D]
    (μ c : ContValuation D) (T : Finset (ScottOpen D × ℝ≥0∞))
    (hT : ∀ p ∈ T, p.2 = 0 ∨ p.2 < μ p.1)
    (hc : ∀ c' : ContValuation D, (∀ p ∈ T, p.2 ≤ c' p.1) → c ≤ c') :
    c ≪ μ := by
  intro S hne hdir hle
  have hWit : ∀ p ∈ T, ∃ ν ∈ S, p.2 ≤ ν p.1 := by
    intro p hp
    rcases hT p hp with h0 | hlt
    · obtain ⟨ν, hν⟩ := hne
      exact ⟨ν, hν, by simp [h0]⟩
    · have hlt' : p.2 < Dcpo.dSup S hne hdir p.1 := hlt.trans_le (hle p.1)
      have hdsup_eq : Dcpo.dSup S hne hdir p.1 = ⨆ ν : S, (ν : ContValuation D) p.1 := rfl
      rw [hdsup_eq] at hlt'
      obtain ⟨ν, hν⟩ := lt_iSup_iff.mp hlt'
      exact ⟨ν, ν.2, hν.le⟩
  have fold : ∀ T' : Finset (ScottOpen D × ℝ≥0∞), T' ⊆ T →
      ∃ ν ∈ S, ∀ p ∈ T', p.2 ≤ ν p.1 := by
    intro T'
    induction T' using Finset.induction with
    | empty =>
      intro _
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, fun p hp => (Finset.notMem_empty p hp).elim⟩
    | insert p T' hp ih =>
      intro hsub
      obtain ⟨ν1, hν1S, hν1⟩ := ih fun q hq => hsub (Finset.mem_insert_of_mem hq)
      obtain ⟨ν2, hν2S, hν2⟩ := hWit p (hsub (Finset.mem_insert_self _ _))
      obtain ⟨ν, hνS, h1, h2⟩ := hdir ν1 hν1S ν2 hν2S
      refine ⟨ν, hνS, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hν2.trans (h2 _)
      · exact (hν1 q hq').trans (h1 _)
  obtain ⟨ν, hνS, hν⟩ := fold T (Finset.Subset.refl T)
  exact ⟨ν, hνS, hc ν hν⟩

/-- **Subgoal** (Jones §5.1): if a telescoping union `⋃ V_{x_i}` (from `∅`) has infinite
mass, then some `V_{x_i}` already has infinite mass. -/
theorem exists_wayBelow_top_of_telescopingW_top {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) {n : ℕ} (x : Fin n → D)
    (hLast : μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) = ∞) :
    ∃ i, μ (ScottOpen.wayBelow (x i)) = ∞ := by
  by_contra h
  push Not at h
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
  have hsum_top : ∑ i : Fin n, μ (ScottOpen.wayBelow (x i)) = ∞ := by
    rw [← hμEq, hLast] at hle
    exact top_unique hle
  exact (ENNReal.sum_ne_top.mpr fun i _ => h i) hsum_top

/-- **Subgoal** (Jones Thm 5.2, infinite-mass edge): a test `g < μ G` (or `g = 0`) is
witnessed either by a finite-mass open `W ⊆ G` with `g ≤ r · μ W` for some `r < 1`, or by
a point of `G` whose way-above open `V_y` has infinite mass. -/
theorem exists_finite_open_or_top_point {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (G : ScottOpen D) (g : ℝ≥0∞) :
    ∃ (W : ScottOpen D) (r : ℝ≥0∞) (Y : Finset D),
      W.carrier ⊆ G.carrier ∧ μ W ≠ ∞ ∧ r < 1 ∧
        (∀ y ∈ Y, y ∈ G.carrier ∧ μ (ScottOpen.wayBelow y) = ∞) ∧
        ((g = 0 ∨ g < μ G) → g ≤ r * μ W ∨ Y.Nonempty) := by
  have hE : μ (ScottOpen.empty D) = 0 := μ.strict (ScottOpen.empty D) rfl
  by_cases hlt : g < μ G
  · obtain ⟨n, x, hxG, hgt⟩ := Dissection.exists_finsetApprox_gt_on_open μ G hlt
    by_cases hLast : μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) = ∞
    · obtain ⟨i, hi⟩ := exists_wayBelow_top_of_telescopingW_top μ x hLast
      refine ⟨ScottOpen.empty D, 0, {x i}, Set.empty_subset _, by simp [hE], by norm_num,
        ?_, fun _ => Or.inr (Finset.singleton_nonempty _)⟩
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      exact ⟨hxG i, hi⟩
    · have hpos : 0 < μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) :=
        zero_le.trans_lt hgt
      refine ⟨Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n),
        g / μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)), ∅,
        ?_, hLast, ?_, by simp, fun _ => Or.inl ?_⟩
      · intro z hz
        simp only [Dissection.telescopingW, ScottOpen.union, ScottOpen.finsetUnion_carrier,
          Set.mem_union, Set.mem_iUnion, ScottOpen.empty] at hz
        rcases hz with hE' | ⟨i, _, hzi⟩
        · exact hE'.elim
        · exact G.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem (x i) z).mp hzi)) (hxG i)
      · exact (ENNReal.div_lt_iff (Or.inl hpos.ne') (Or.inl hLast)).2 (by simpa using hgt)
      · exact (ENNReal.div_mul_cancel hpos.ne' hLast).ge
  · refine ⟨ScottOpen.empty D, 0, ∅, Set.empty_subset _, by simp [hE], by norm_num, by simp,
      fun h => Or.inl ?_⟩
    rcases h with h0 | h1
    · simp [h0]
    · exact (hlt h1).elim

/-- **Subgoal** (Jones Lemma 5.3): finset form — a simple `ν ≤ μ` with `r · μ W ≤ ν W` on
each finite-mass open `W` of a finite family. -/
theorem exists_simple_le_gt_on_finset {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (𝒲 : Finset (ScottOpen D))
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ ν ≤ μ ∧
      ∀ W ∈ 𝒲, μ W ≠ ∞ → r * μ W ≤ ν W := by
  let O : Fin 𝒲.card → ScottOpen D := fun j => ((𝒲.equivFin.symm j : 𝒲) : ScottOpen D)
  obtain ⟨ν, hS, hle, h⟩ := exists_simple_le_gt_on_opens μ O hr0 hr1
  refine ⟨ν, hS, hle, fun W hW hfin => ?_⟩
  have hcar :
      (ScottOpen.finsetUnion {𝒲.equivFin ⟨W, hW⟩} O).carrier = W.carrier := by
    simp [ScottOpen.finsetUnion_carrier, O]
  have h1 := h {𝒲.equivFin ⟨W, hW⟩} (by rwa [ContValuation.congr_carrier μ hcar])
  rwa [ContValuation.congr_carrier μ hcar, ContValuation.congr_carrier ν hcar] at h1

/-- **Subgoal** (Jones Thm 5.2 / Lemma 5.3): any finite family of tests `g ≤ c(G)` that are
strict under `μ` is passed by a simple valuation `c` which itself carries a finite strict
test certificate under `μ` (so `c ≪ μ`, and any passer of its tests dominates it). -/
theorem exists_simple_passing_tests {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (T : Finset (ScottOpen D × ℝ≥0∞))
    (hT : ∀ p ∈ T, p.2 = 0 ∨ p.2 < μ p.1) :
    ∃ c : ContValuation D, IsSimpleValuation c ∧ (∀ p ∈ T, p.2 ≤ c p.1) ∧
      ∃ T' : Finset (ScottOpen D × ℝ≥0∞),
        (∀ p ∈ T', p.2 = 0 ∨ p.2 < μ p.1) ∧
        ∀ c' : ContValuation D, (∀ p ∈ T', p.2 ≤ c' p.1) → c ≤ c' := by
  -- Per-test reduction: finite-mass witness open `W p` with ratio `r p`, or top points `Y p`.
  choose W r Y hWG hWfin hr1 hY hWr using
    fun p : ScottOpen D × ℝ≥0∞ => exists_finite_open_or_top_point μ p.1 p.2
  -- Uniform ratio `r0 < 1`, split as `r0 = s * rr` with `s, rr < 1`.
  let r0 : ℝ≥0∞ := max 2⁻¹ (T.sup r)
  have hr0_lt : r0 < 1 :=
    max_lt ENNReal.one_half_lt_one
      ((Finset.sup_lt_iff (by norm_num : (⊥ : ℝ≥0∞) < 1)).2 fun p _ => hr1 p)
  have hr0_pos : 0 < r0 :=
    lt_of_lt_of_le (ENNReal.inv_pos.2 (by norm_num)) (le_max_left _ _)
  obtain ⟨s, hr0s, hs1⟩ := exists_between hr0_lt
  have hs0 : s ≠ 0 := (hr0_pos.trans hr0s).ne'
  have hsT : s ≠ ∞ := hs1.ne_top
  let rr : ℝ≥0∞ := r0 / s
  have hrr0 : 0 < rr := ENNReal.div_pos hr0_pos.ne' hsT
  have hrr1 : rr < 1 :=
    (ENNReal.div_lt_iff (Or.inl hs0) (Or.inl hsT)).2 (by simpa using hr0s)
  have hsrr : s * rr = r0 := ENNReal.mul_div_cancel hs0 hsT
  -- Lemma 5.3 on the finite-mass witness opens.
  obtain ⟨ν, hνS, hνμ, hν⟩ := exists_simple_le_gt_on_finset μ (T.image W) hrr0 hrr1
  obtain ⟨n, γ, z, hνeq⟩ := hνS
  -- Lower each support point, staying inside every witness open that contains it.
  have hu : ∀ k : Fin n, ∃ u : D, u ≪ z k ∧
      ∀ p ∈ T, z k ∈ (W p).carrier → u ∈ (W p).carrier := by
    intro k
    have hz : z k ∈
        (ScottOpen.finsetInter (T.filter fun p => z k ∈ (W p).carrier) W).carrier := by
      simp only [ScottOpen.finsetInter_carrier, Set.mem_iInter]
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    obtain ⟨u, huO, huz⟩ := exists_mem_wayBelow_of_mem_open _ hz
    refine ⟨u, huz, fun p hp hzp => ?_⟩
    simp only [ScottOpen.finsetInter_carrier, Set.mem_iInter] at huO
    exact huO p (Finset.mem_filter.mpr ⟨hp, hzp⟩)
  choose u huz huW using hu
  -- Light part: scaled Diracs at the lowered points.
  let sN : NNReal := s.toNNReal
  have hsN : (sN : ℝ≥0∞) = s := ENNReal.coe_toNNReal hsT
  let wL : Fin n → NNReal := fun k => sN * γ k
  let cL : ContValuation D :=
    ContValuation.finsetSum Finset.univ
      (fun k : Fin n => ContValuation.smul (wL k : ℝ≥0∞) (dirac (u k)))
  have hcLS : IsSimpleValuation cL := isSimple_finsetDirac wL u
  -- Heavy part: Diracs at the top points.
  let dH : ScottOpen D × ℝ≥0∞ → ContValuation D := fun p =>
    ContValuation.finsetSum (Y p) (fun y => ContValuation.smul p.2 (dirac y))
  let cH : ContValuation D := ContValuation.finsetSum T dH
  have hcHS : IsSimpleValuation cH :=
    isSimple_finsetSum T dH fun p hp =>
      isSimple_finsetSum (Y p) _ fun y _ => by
        have hfin : p.2 ≠ ∞ := by
          rcases hT p hp with h0 | hlt
          · simp [h0]
          · exact hlt.ne_top
        refine ⟨1, fun _ => p.2.toNNReal, fun _ => y, fun U => ?_⟩
        simp [ContValuation.smul, ENNReal.coe_toNNReal hfin]
  let c : ContValuation D := ContValuation.add cL cH
  have hcS : IsSimpleValuation c := isSimple_add hcLS hcHS
  have hc_fin : c (ScottOpen.univ D) < ∞ := total_lt_top hcS
  -- The certificate of `c`.
  let UL : Finset (Fin n) → ScottOpen D := fun L =>
    ScottOpen.finsetUnion L fun k => ScottOpen.wayBelow (u k)
  let gL : Finset (Fin n) → ℝ≥0∞ := fun L => ∑ k ∈ L, (wL k : ℝ≥0∞)
  let YY : Finset D := T.biUnion Y
  let T' : Finset (ScottOpen D × ℝ≥0∞) :=
    ((Finset.univ : Finset (Fin n)).powerset.image fun L => (UL L, gL L)) ∪
      (YY.image fun y => (ScottOpen.wayBelow y, c (ScottOpen.univ D)))
  refine ⟨c, hcS, ?pass, T', ?strict, ?sound⟩
  case pass =>
    intro p hp
    rcases hWr p (hT p hp) with hlight | hheavy
    · have h1 : p.2 ≤ r0 * μ (W p) :=
        hlight.trans (mul_le_mul' ((Finset.le_sup hp).trans (le_max_right _ _)) le_rfl)
      have h2 : r0 * μ (W p) ≤ s * ν (W p) := by
        rw [← hsrr, mul_assoc]
        exact mul_le_mul' le_rfl (hν (W p) (Finset.mem_image_of_mem W hp) (hWfin p))
      have h3 : s * ν (W p) ≤ cL (W p) := by
        rw [finsetDirac_apply, hνeq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hz : z k ∈ (W p).carrier
        · have hu' := huW k p hp hz
          simp [dirac, hz, hu', wL, ENNReal.coe_mul, hsN]
        · simp [dirac, hz]
      exact h1.trans (h2.trans (h3.trans ((cL.mono _ _ (hWG p)).trans le_self_add)))
    · obtain ⟨y, hy⟩ := hheavy
      have hyG := (hY p y hy).1
      have h1 : p.2 ≤ cH p.1 := by
        change p.2 ≤ ContValuation.finsetSum T dH p.1
        rw [ContValuation.finsetSum_apply]
        refine le_trans ?_
          (Finset.single_le_sum (f := fun q => dH q p.1) (fun _ _ => zero_le) hp)
        change p.2 ≤
          ContValuation.finsetSum (Y p) (fun y => ContValuation.smul p.2 (dirac y)) p.1
        rw [ContValuation.finsetSum_apply]
        refine le_trans ?_
          (Finset.single_le_sum (f := fun y => ContValuation.smul p.2 (dirac y) p.1)
            (fun _ _ => zero_le) hy)
        simp [ContValuation.smul, dirac, hyG]
      exact h1.trans le_add_self
  case strict =>
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hq
      change gL L = 0 ∨ gL L < μ (UL L)
      have hsum : gL L = s * ∑ k ∈ L, (γ k : ℝ≥0∞) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [wL, ENNReal.coe_mul, hsN]
      have hzU : ∀ k ∈ L, z k ∈ (UL L).carrier := fun k hk =>
        (Set.mem_iUnion₂).2 ⟨k, hk, (ScottOpen.wayBelow_mem (u k) (z k)).mpr (huz k)⟩
      have hXle : ∑ k ∈ L, (γ k : ℝ≥0∞) ≤ μ (UL L) := by
        refine le_trans ?_ (hνμ _)
        rw [hνeq]
        calc ∑ k ∈ L, (γ k : ℝ≥0∞)
            = ∑ k ∈ L, (γ k : ℝ≥0∞) * dirac (z k) (UL L) :=
              Finset.sum_congr rfl fun k hk => by simp [dirac, hzU k hk]
          _ ≤ ∑ k : Fin n, (γ k : ℝ≥0∞) * dirac (z k) (UL L) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ L)
      by_cases hX0 : ∑ k ∈ L, (γ k : ℝ≥0∞) = 0
      · exact Or.inl (by rw [hsum, hX0, mul_zero])
      · have hXfin : ∑ k ∈ L, (γ k : ℝ≥0∞) ≠ ∞ :=
          (ENNReal.sum_lt_top.mpr fun k _ => ENNReal.coe_lt_top).ne
        have hlt : s * ∑ k ∈ L, (γ k : ℝ≥0∞) < ∑ k ∈ L, (γ k : ℝ≥0∞) := by
          simpa using (ENNReal.mul_lt_mul_iff_left hX0 hXfin).2 hs1
        exact Or.inr (by rw [hsum]; exact hlt.trans_le hXle)
    · obtain ⟨y, hyYY, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨p, _, hyp⟩ := Finset.mem_biUnion.mp hyYY
      change c (ScottOpen.univ D) = 0 ∨ c (ScottOpen.univ D) < μ (ScottOpen.wayBelow y)
      exact Or.inr (by rw [(hY p y hyp).2]; exact hc_fin)
  case sound =>
    intro c' hc' O
    by_cases hO : ∃ y ∈ YY, y ∈ O.carrier
    · obtain ⟨y, hyYY, hyO⟩ := hO
      have h1 : c (ScottOpen.univ D) ≤ c' (ScottOpen.wayBelow y) :=
        hc' (ScottOpen.wayBelow y, c (ScottOpen.univ D))
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyYY, rfl⟩))
      have hsub : (ScottOpen.wayBelow y).carrier ⊆ O.carrier := fun w hw =>
        O.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem y w).mp hw)) hyO
      exact (c.mono O (ScottOpen.univ D) fun _ _ => trivial).trans
        (h1.trans (c'.mono _ _ hsub))
    · push Not at hO
      have hcH0 : cH O = 0 := by
        change ContValuation.finsetSum T dH O = 0
        rw [ContValuation.finsetSum_apply]
        refine Finset.sum_eq_zero fun q hq => ?_
        change ContValuation.finsetSum (Y q) (fun y => ContValuation.smul q.2 (dirac y)) O = 0
        rw [ContValuation.finsetSum_apply]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyO : y ∉ O.carrier := hO y (Finset.mem_biUnion.mpr ⟨q, hq, hy⟩)
        simp [ContValuation.smul, dirac, hyO]
      have hcL : cL ≤ c' :=
        finsetDirac_le_of_le_on_wayBelow_unions wL u c' fun K =>
          hc' (UL K, gL K)
            (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨K, Finset.mem_powerset.mpr (Finset.subset_univ K), rfl⟩))
      change cL O + cH O ≤ c' O
      rw [hcH0, add_zero]
      exact hcL O

/-- **Subgoal** (Jones Thm 5.2 / Lemma 5.3): join two simples way-below `μ` under a
common simple still way-below `μ`. -/
theorem exists_simple_wayBelow_join {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (a b : ContValuation D)
    (haS : IsSimpleValuation a) (ha : a ≪ μ)
    (hbS : IsSimpleValuation b) (hb : b ≪ μ) :
    ∃ c : ContValuation D, (IsSimpleValuation c ∧ c ≪ μ) ∧ a ≤ c ∧ b ≤ c := by
  -- Jones' directed family: simples carrying a finite strict test certificate under `μ`.
  let J : Set (ContValuation D) :=
    { c | IsSimpleValuation c ∧
        ∃ T : Finset (ScottOpen D × ℝ≥0∞),
          (∀ p ∈ T, p.2 = 0 ∨ p.2 < μ p.1) ∧
          ∀ c' : ContValuation D, (∀ p ∈ T, p.2 ≤ c' p.1) → c ≤ c' }
  have hJne : J.Nonempty := by
    obtain ⟨c, hcS, _, hcert⟩ := exists_simple_passing_tests μ ∅ (by simp)
    exact ⟨c, hcS, hcert⟩
  have hJdir : DirectedOn (· ≤ ·) J := by
    rintro c1 ⟨_, T1, hT1, hc1⟩ c2 ⟨_, T2, hT2, hc2⟩
    obtain ⟨c, hcS, hpass, hcert⟩ :=
      exists_simple_passing_tests μ (T1 ∪ T2)
        fun p hp => (Finset.mem_union.mp hp).elim (hT1 p) (hT2 p)
    exact ⟨c, ⟨hcS, hcert⟩,
      hc1 c fun p hp => hpass p (Finset.mem_union_left _ hp),
      hc2 c fun p hp => hpass p (Finset.mem_union_right _ hp)⟩
  have hμJ : μ ≤ Dcpo.dSup J hJne hJdir := by
    intro O
    change μ O ≤ ⨆ c : J, (c : ContValuation D) O
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    obtain ⟨c, hcS, hpass, hcert⟩ :=
      exists_simple_passing_tests μ {(O, t)} fun p hp => by
        rw [Finset.mem_singleton.mp hp]; exact Or.inr ht
    have h1 : t ≤ c O := hpass (O, t) (Finset.mem_singleton_self _)
    exact h1.trans (le_iSup (fun c : J => (c : ContValuation D) O) ⟨c, hcS, hcert⟩)
  obtain ⟨j1, hj1, haj1⟩ := ha J hJne hJdir hμJ
  obtain ⟨j2, hj2, hbj2⟩ := hb J hJne hJdir hμJ
  obtain ⟨c, ⟨hcS, T, hT, hc⟩, hj1c, hj2c⟩ := hJdir j1 hj1 j2 hj2
  exact ⟨c, ⟨hcS, wayBelow_of_finite_strict_tests μ c T hT hc⟩,
    haj1.trans hj1c, hbj2.trans hj2c⟩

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
      obtain ⟨i, hi⟩ := exists_wayBelow_top_of_telescopingW_top μ x hLast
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
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ σ ≪ ν ∧ ν ≤ μ := by
  -- Cor 5.4 denseness: interpolate in the continuous dcpo `V(D)`, then pick a
  -- simple from the Jones basis between the interpolant and `μ`.
  obtain ⟨τ, hστ, hτμ⟩ := WayBelow.interpolation (X := ContValuation D) h
  obtain ⟨s, hsne, hsmem, hdir, hlub⟩ := wayBelow_basis μ
  have hdSup : Dcpo.dSup s hsne hdir = μ :=
    IsLUB.unique (Dcpo.isLUB_dSup s hsne hdir) hlub
  obtain ⟨ν, hνs, hτν⟩ := hτμ s hsne hdir hdSup.symm.le
  exact ⟨ν, (hsmem ν hνs).1, WayBelow.trans_le hστ hτν, WayBelow.le (hsmem ν hνs).2⟩

end IsSimpleValuation

end GoubaultLarrecq21
