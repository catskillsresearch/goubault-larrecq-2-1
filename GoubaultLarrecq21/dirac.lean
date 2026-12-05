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

@[expose] public section

open scoped ENNReal
open Classical

namespace GoubaultLarrecq21

/-- Dirac valuation `δ_x`. -/
noncomputable def dirac {D : Type*} [Dcpo D] (x : D) : ContValuation D where
  toFun := fun U => if x ∈ U.carrier then (1 : ℝ≥0∞) else 0
  strict := by
    intro U hU
    simp [hU]
  mono := by
    intro U V h
    split_ifs with hxU hxV hxV
    · exact le_rfl
    · exact (hxV (h hxU)).elim
    · exact bot_le
    · exact le_rfl
  modular := by
    intro U V Ucup Ucap hcup hcap
    by_cases hxU : x ∈ U.carrier <;> by_cases hxV : x ∈ V.carrier <;>
      simp [hxU, hxV, hcup, hcap]
  scott := by
    intro ι U Utop _hι _hdir hUnion
    by_cases hx : x ∈ Utop.carrier
    · have : ∃ i, x ∈ (U i).carrier := by
        simpa [hUnion] using hx
      obtain ⟨i, hi⟩ := this
      refine le_antisymm ?_ ?_
      · simp [hx]
        exact le_iSup_of_le i (by simp [hi])
      · exact iSup_le fun j => by split_ifs <;> simp
    · have hxj : ∀ j, x ∉ (U j).carrier := by
        intro j hj
        exact hx (hUnion ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)
      simp [hx, hxj]

namespace dirac

/-- **Subgoal** (Dirac δ_x): existence form of the Dirac valuation. -/
theorem is_valuation {D : Type*} [Dcpo D] (x : D) :
    ∃ δ : ContValuation D,
      ∀ U : ScottOpen D,
        (x ∈ U.carrier → δ U = 1) ∧ (x ∉ U.carrier → δ U = 0) :=
  ⟨dirac x, fun U => by
    constructor
    · intro hx; simp [dirac, hx]
    · intro hx; simp [dirac, hx]⟩

/-- **Subgoal** (Dirac δ_x): evaluation of `dirac x` on a Scott-open. -/
theorem apply {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    (x ∈ U.carrier → dirac x U = 1) ∧ (x ∉ U.carrier → dirac x U = 0) := by
  constructor <;> intro h <;> simp [dirac, h]

/-- **Subgoal** (Dirac δ_x): closed form for evaluation (passs1 `dirac_apply`). -/
theorem apply_eq {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    dirac x U = if x ∈ U.carrier then (1 : ℝ≥0∞) else 0 := rfl

/-- **Subgoal** (Dirac δ_x): `δ_a ≤ δ_b` iff `a ≤ b`. -/
theorem le_iff {D : Type*} [Dcpo D] (a b : D) :
    dirac a ≤ dirac b ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := ScottOpen.compl_finset_Iic (fun _ : Fin 1 => b) Finset.univ
    have hU' : U.carrier = {x : D | ¬ x ≤ b} := by
      ext x; simp [hU]
    by_contra hab
    have haU : a ∈ U.carrier := by simp [hU', hab]
    have hbU : b ∉ U.carrier := by simp [hU']
    have : (1 : ℝ≥0∞) ≤ 0 := by
      simpa [dirac, haU, hbU] using h U
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) this
  · intro hab U
    by_cases ha : a ∈ U.carrier
    · have hb : b ∈ U.carrier := U.isUpper hab ha
      simp [dirac, ha, hb]
    · simp [dirac, ha]

/-- **Subgoal** (Dirac δ_x): image of a directed set under `dirac` is directed. -/
theorem directed_image {D : Type*} [Dcpo D] {s : Set D}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    DirectedOn (· ≤ ·) (dirac '' s) := by
  intro x hx y hy
  obtain ⟨dx, hdx, rfl⟩ := hx
  obtain ⟨dy, hdy, rfl⟩ := hy
  obtain ⟨z, hz, hxz, hyz⟩ := hdir dx hdx dy hdy
  exact ⟨dirac z, ⟨z, hz, rfl⟩, (le_iff dx z).mpr hxz, (le_iff dy z).mpr hyz⟩

/-- **Subgoal** (Dirac δ_x): if `b ≤ ⊔ s` then `δ_b ≤ ⊔ (δ '' s)`. -/
theorem le_dSup_image {D : Type*} [Dcpo D] {s : Set D}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {b : D}
    (hb : b ≤ Dcpo.dSup s hne hdir) :
    dirac b ≤ Dcpo.dSup (dirac '' s) (hne.image _) (directed_image hne hdir) := by
  intro U
  by_cases hbU : b ∈ U.carrier
  · obtain ⟨d, hd, hdU⟩ := U.scott s hne hdir (U.isUpper hb hbU)
    have hle := Dcpo.le_dSup (dirac '' s) (hne.image _) (directed_image hne hdir)
      ⟨d, hd, rfl⟩
    have hd1 : dirac d U = 1 := (apply d U).1 hdU
    have : (1 : ℝ≥0∞) ≤ Dcpo.dSup (dirac '' s) (hne.image _) (directed_image hne hdir) U := by
      have := hle U
      rwa [hd1] at this
    simpa [dirac, hbU] using this
  · simp [dirac, hbU]

/-- **Subgoal** (Jones Lemma 4.11 ⇒): `(1-ε) δ_a ≪ δ_b` implies `a ≪ b`. -/
theorem wayBelow_of_smul_wayBelow {D : Type*} [Dcpo D]
    {a b : D} {ε : ℝ≥0∞} (_hε0 : 0 < ε) (hε1 : ε < 1)
    (h : ContValuation.smul (1 - ε) (dirac a) ≪ dirac b) :
    a ≪ b := by
  intro s hne hdir hb
  have hdirac_le := le_dSup_image hne hdir hb
  obtain ⟨ν, hν, hsmul⟩ :=
    h (dirac '' s) (hne.image _) (directed_image hne hdir) hdirac_le
  obtain ⟨d, hd, rfl⟩ := hν
  refine ⟨d, hd, ?_⟩
  have hle : dirac a ≤ dirac d := by
    intro U
    have hU := hsmul U
    simp only [ContValuation.smul] at hU
    by_cases ha : a ∈ U.carrier
    · have hpos : (0 : ℝ≥0∞) < 1 - ε := tsub_pos_of_lt hε1
      have hdU : d ∈ U.carrier := by
        by_contra hdn
        have hle0 : 1 - ε ≤ 0 := by
          have := hU
          simpa [dirac, ha, hdn] using this
        exact (not_lt.mpr hle0) hpos
      simp [dirac, ha, hdU]
    · simp [dirac, ha]
  exact (le_iff a d).mp hle

/-- **Subgoal** (Jones Lemma 4.11 ⇐): `a ≪ b` implies `(1-ε) δ_a ≪ δ_b` for `0 < ε < 1`. -/
theorem smul_wayBelow_of_wayBelow {D : Type*} [ContinuousDcpo D]
    {a b : D} {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hab : a ≪ b) :
    ContValuation.smul (1 - ε) (dirac a) ≪ dirac b := by
  intro s hne hdir hb
  obtain ⟨x, hax, hxb⟩ := WayBelow.interpolation hab
  have hbVx : dirac b (ScottOpen.wayBelow x) = 1 :=
    (apply b _).1 ((ScottOpen.wayBelow_mem x b).mpr hxb)
  have hge : (1 : ℝ≥0∞) ≤ Dcpo.dSup s hne hdir (ScottOpen.wayBelow x) := by
    simpa [hbVx] using hb (ScottOpen.wayBelow x)
  have hdsup_eq :
      Dcpo.dSup s hne hdir (ScottOpen.wayBelow x) =
        ⨆ ν : s, ν.1 (ScottOpen.wayBelow x) := rfl
  rw [hdsup_eq] at hge
  have hlt : 1 - ε < ⨆ ν : s, ν.1 (ScottOpen.wayBelow x) :=
    lt_of_lt_of_le
      (ENNReal.sub_lt_self (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (by norm_num) hε0.ne') hge
  obtain ⟨ν, hν⟩ := (lt_iSup_iff).mp hlt
  refine ⟨ν.1, ν.2, ?_⟩
  intro U
  simp only [ContValuation.smul]
  by_cases ha : a ∈ U.carrier
  · -- `a ≪ x` and `a ∈ U` ⇒ `V_x ⊆ U`, so `ν U ≥ ν(V_x) > 1-ε`.
    have hxU : x ∈ U.carrier := U.isUpper (WayBelow.le hax) ha
    have hVx_sub : (ScottOpen.wayBelow x).carrier ⊆ U.carrier := by
      intro y hy
      exact U.isUpper (WayBelow.le ((ScottOpen.wayBelow_mem x y).mp hy)) hxU
    have hνU : 1 - ε ≤ ν.1 U :=
      (lt_of_lt_of_le hν (ν.1.mono _ _ hVx_sub)).le
    simp [dirac, ha]
    exact tsub_le_iff_right.mp hνU
  · simp [dirac, ha]

end dirac

end GoubaultLarrecq21
