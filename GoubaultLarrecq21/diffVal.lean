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

universe u

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

namespace diffVal

/-- **Subgoal** (Component 3 / Layer 3.2): difference mass vanishes on the empty open. -/
theorem strict {D : Type*} [Dcpo D] (μ : ContValuation D)
    (A B : ScottOpen D) (U : ScottOpen D) (hU : U.carrier = ∅) :
    μ (ScottOpen.inter A U) - μ (ScottOpen.inter B U) = 0 := by
  have h1 : (ScottOpen.inter A U).carrier = ∅ := by
    simp [ScottOpen.inter, hU]
  have h2 : (ScottOpen.inter B U).carrier = ∅ := by
    simp [ScottOpen.inter, hU]
  rw [μ.strict _ h1, μ.strict _ h2, tsub_zero]

/-- **Subgoal** (Component 3 / Layer 3.2a): monotonicity of
`U ↦ μ(A ∩ U) - μ(B ∩ U)` when `B ⊆ A` and `μ A < ⊤`. -/
theorem mono {D : Type*} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : B.carrier ⊆ A.carrier) (hfin : μ A < ⊤)
    {U V : ScottOpen D} (hUV : U.carrier ⊆ V.carrier) :
    μ (ScottOpen.inter A U) - μ (ScottOpen.inter B U) ≤
      μ (ScottOpen.inter A V) - μ (ScottOpen.inter B V) := by
  have hfinA : μ A ≠ ∞ := hfin.ne
  have hBU_le_AU : μ (ScottOpen.inter B U) ≤ μ (ScottOpen.inter A U) :=
    μ.mono _ _ (Set.inter_subset_inter_left _ hBA)
  have hBV_le_AV : μ (ScottOpen.inter B V) ≤ μ (ScottOpen.inter A V) :=
    μ.mono _ _ (Set.inter_subset_inter_left _ hBA)
  have hAV_le_A : μ (ScottOpen.inter A V) ≤ μ A :=
    μ.mono _ _ Set.inter_subset_left
  have hAV_ne : μ (ScottOpen.inter A V) ≠ ∞ :=
    fun h => hfinA <| top_unique <| h ▸ hAV_le_A
  have hBV_ne : μ (ScottOpen.inter B V) ≠ ∞ :=
    fun h => hAV_ne <| top_unique <| h ▸ hBV_le_AV
  -- Modular on `A∩U` and `B∩V`.
  let W : ScottOpen D := ScottOpen.union (ScottOpen.inter A U) (ScottOpen.inter B V)
  let I : ScottOpen D := ScottOpen.inter (ScottOpen.inter A U) (ScottOpen.inter B V)
  have hmod :=
    μ.modular (ScottOpen.inter A U) (ScottOpen.inter B V) W I rfl rfl
  have hI_eq : I.carrier = (ScottOpen.inter B U).carrier := by
    ext x
    simp only [I, ScottOpen.inter, Set.mem_inter_iff]
    constructor
    · intro ⟨⟨_, hxU⟩, hxB, _⟩
      exact ⟨hxB, hxU⟩
    · intro ⟨hxB, hxU⟩
      exact ⟨⟨hBA hxB, hxU⟩, hxB, hUV hxU⟩
  have hIμ : μ I = μ (ScottOpen.inter B U) := ContValuation.congr_carrier μ hI_eq
  have hW_sub : W.carrier ⊆ (ScottOpen.inter A V).carrier := by
    intro x hx
    simp only [W, ScottOpen.union, ScottOpen.inter, Set.mem_union, Set.mem_inter_iff] at hx ⊢
    rcases hx with ⟨hxA, hxU⟩ | ⟨hxB, hxV⟩
    · exact ⟨hxA, hUV hxU⟩
    · exact ⟨hBA hxB, hxV⟩
  have hW_le : μ W ≤ μ (ScottOpen.inter A V) := μ.mono _ _ hW_sub
  have hmod' :
      μ (ScottOpen.inter A U) + μ (ScottOpen.inter B V) =
        μ W + μ (ScottOpen.inter B U) := by
    simpa [hIμ] using hmod
  have hkey :
      μ (ScottOpen.inter A U) + μ (ScottOpen.inter B V) ≤
        μ (ScottOpen.inter A V) + μ (ScottOpen.inter B U) :=
    hmod'.trans_le (add_le_add hW_le le_rfl)
  -- Rewrite goal via `tsub_le_iff_right`.
  rw [tsub_le_iff_right]
  have hstep :
      μ (ScottOpen.inter A U) ≤
        (μ (ScottOpen.inter A V) + μ (ScottOpen.inter B U)) -
          μ (ScottOpen.inter B V) :=
    ENNReal.le_sub_of_add_le_left hBV_ne (by
      simpa [add_comm] using hkey)
  have hrewrite :
      (μ (ScottOpen.inter A V) + μ (ScottOpen.inter B U)) -
          μ (ScottOpen.inter B V) =
        (μ (ScottOpen.inter A V) - μ (ScottOpen.inter B V)) +
          μ (ScottOpen.inter B U) := by
    have := ENNReal.sub_add_eq_add_sub hBV_le_AV hBV_ne
      (c := μ (ScottOpen.inter B U))
    -- `AV - BV + BU = AV + BU - BV`
    simpa [add_comm] using this.symm
  rwa [hrewrite] at hstep

/-- **Subgoal** (Component 3 / Layer 3.2b): modularity of
`U ↦ μ(A ∩ U) - μ(B ∩ U)` when `B ⊆ A` and `μ A < ⊤`. -/
theorem modular {D : Type*} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : B.carrier ⊆ A.carrier) (hfin : μ A < ⊤)
    (U V UcupV UcapV : ScottOpen D)
    (hcup : UcupV.carrier = U.carrier ∪ V.carrier)
    (hcap : UcapV.carrier = U.carrier ∩ V.carrier) :
    (μ (ScottOpen.inter A U) - μ (ScottOpen.inter B U)) +
        (μ (ScottOpen.inter A V) - μ (ScottOpen.inter B V)) =
      (μ (ScottOpen.inter A UcupV) - μ (ScottOpen.inter B UcupV)) +
        (μ (ScottOpen.inter A UcapV) - μ (ScottOpen.inter B UcapV)) := by
  have hfinA : μ A ≠ ∞ := hfin.ne
  have hleA (W : ScottOpen D) : μ (ScottOpen.inter A W) ≤ μ A :=
    μ.mono _ _ Set.inter_subset_left
  have hleBA (W : ScottOpen D) :
      μ (ScottOpen.inter B W) ≤ μ (ScottOpen.inter A W) :=
    μ.mono _ _ (Set.inter_subset_inter_left _ hBA)
  have hA_ne (W : ScottOpen D) : μ (ScottOpen.inter A W) ≠ ∞ :=
    fun h => hfinA <| top_unique <| h ▸ hleA W
  have hB_ne (W : ScottOpen D) : μ (ScottOpen.inter B W) ≠ ∞ :=
    fun h => hA_ne W <| top_unique <| h ▸ hleBA W
  have hAcup :
      (ScottOpen.inter A UcupV).carrier =
        (ScottOpen.inter A U).carrier ∪ (ScottOpen.inter A V).carrier := by
    ext x
    simp only [ScottOpen.inter, hcup, Set.mem_inter_iff, Set.mem_union]
    tauto
  have hAcap :
      (ScottOpen.inter A UcapV).carrier =
        (ScottOpen.inter A U).carrier ∩ (ScottOpen.inter A V).carrier := by
    ext x
    simp only [ScottOpen.inter, hcap, Set.mem_inter_iff]
    tauto
  have hBcup :
      (ScottOpen.inter B UcupV).carrier =
        (ScottOpen.inter B U).carrier ∪ (ScottOpen.inter B V).carrier := by
    ext x
    simp only [ScottOpen.inter, hcup, Set.mem_inter_iff, Set.mem_union]
    tauto
  have hBcap :
      (ScottOpen.inter B UcapV).carrier =
        (ScottOpen.inter B U).carrier ∩ (ScottOpen.inter B V).carrier := by
    ext x
    simp only [ScottOpen.inter, hcap, Set.mem_inter_iff]
    tauto
  have hAmod :=
    μ.modular (ScottOpen.inter A U) (ScottOpen.inter A V)
      (ScottOpen.inter A UcupV) (ScottOpen.inter A UcapV) hAcup hAcap
  have hBmod :=
    μ.modular (ScottOpen.inter B U) (ScottOpen.inter B V)
      (ScottOpen.inter B UcupV) (ScottOpen.inter B UcapV) hBcup hBcap
  set aU := μ (ScottOpen.inter A U)
  set aV := μ (ScottOpen.inter A V)
  set aCup := μ (ScottOpen.inter A UcupV)
  set aCap := μ (ScottOpen.inter A UcapV)
  set bU := μ (ScottOpen.inter B U)
  set bV := μ (ScottOpen.inter B V)
  set bCup := μ (ScottOpen.inter B UcupV)
  set bCap := μ (ScottOpen.inter B UcapV)
  have ha : aU + aV = aCup + aCap := hAmod
  have hb : bU + bV = bCup + bCap := hBmod
  have hbU_le : bU ≤ aU := hleBA U
  have hbV_le : bV ≤ aV := hleBA V
  have hbCup_le : bCup ≤ aCup := hleBA UcupV
  have hbCap_le : bCap ≤ aCap := hleBA UcapV
  have hbU_ne : bU ≠ ∞ := hB_ne U
  have hbV_ne : bV ≠ ∞ := hB_ne V
  have hbCup_ne : bCup ≠ ∞ := hB_ne UcupV
  have hbCap_ne : bCap ≠ ∞ := hB_ne UcapV
  have hpair {x y p q : ℝ≥0∞} (hpx : p ≤ x) (hqy : q ≤ y)
      (hp : p ≠ ∞) (hq : q ≠ ∞) :
      (x - p) + (y - q) = (x + y) - (p + q) := by
    calc
      (x - p) + (y - q)
          = (y - q) + (x - p) := add_comm _ _
      _ = y + (x - p) - q := ENNReal.sub_add_eq_add_sub hqy hq
      _ = y + x - p - q := by
            have : y + (x - p) = y + x - p := by
              rw [add_comm y, ENNReal.sub_add_eq_add_sub hpx hp, add_comm]
            rw [this]
      _ = (y + x) - (p + q) := (tsub_add_eq_tsub_tsub (y + x) p q).symm
      _ = (x + y) - (p + q) := by rw [add_comm y x]
  have hL : (aU - bU) + (aV - bV) = (aU + aV) - (bU + bV) :=
    hpair hbU_le hbV_le hbU_ne hbV_ne
  have hR : (aCup - bCup) + (aCap - bCap) = (aCup + aCap) - (bCup + bCap) :=
    hpair hbCup_le hbCap_le hbCup_ne hbCap_ne
  calc
    (aU - bU) + (aV - bV)
        = (aU + aV) - (bU + bV) := hL
    _ = (aCup + aCap) - (bCup + bCap) := by rw [ha, hb]
    _ = (aCup - bCup) + (aCap - bCap) := hR.symm

/-- **Subgoal** (Component 3 / Layer 3.2): Scott-continuity of
`U ↦ μ(A ∩ U) - μ(B ∩ U)` when `B ⊆ A` and `μ A < ⊤`. -/
theorem scott {D : Type u} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : B.carrier ⊆ A.carrier) (hfin : μ A < ⊤)
    (ι : Type u) (U : ι → ScottOpen D) (Utop : ScottOpen D)
    (hne : Nonempty ι)
    (hdir : Directed (· ⊆ ·) (fun i => (U i).carrier))
    (htop : Utop.carrier = ⋃ i, (U i).carrier) :
    μ (ScottOpen.inter A Utop) - μ (ScottOpen.inter B Utop) =
      ⨆ i, μ (ScottOpen.inter A (U i)) - μ (ScottOpen.inter B (U i)) := by
  apply le_antisymm
  · rw [tsub_le_iff_right]
    have hA_top : μ (ScottOpen.inter A Utop) = ⨆ i, μ (ScottOpen.inter A (U i)) :=
      μ.scott ι (fun i => ScottOpen.inter A (U i)) (ScottOpen.inter A Utop) hne
        (fun i j => by
          obtain ⟨k, hik, hjk⟩ := hdir i j
          exact ⟨k, Set.inter_subset_inter_right _ hik, Set.inter_subset_inter_right _ hjk⟩)
        (by
          ext x
          simp only [ScottOpen.inter, htop, Set.mem_inter_iff, Set.mem_iUnion]
          tauto)
    rw [hA_top]
    refine iSup_le fun i => ?_
    have hle : μ (ScottOpen.inter B (U i)) ≤ μ (ScottOpen.inter A (U i)) :=
      μ.mono _ _ (Set.inter_subset_inter_left _ hBA)
    calc
      μ (ScottOpen.inter A (U i))
          = (μ (ScottOpen.inter A (U i)) - μ (ScottOpen.inter B (U i))) +
              μ (ScottOpen.inter B (U i)) :=
            (tsub_add_cancel_of_le hle).symm
      _ ≤ (⨆ k, μ (ScottOpen.inter A (U k)) - μ (ScottOpen.inter B (U k))) +
            μ (ScottOpen.inter B Utop) := by
          gcongr
          · exact le_iSup
              (fun k => μ (ScottOpen.inter A (U k)) - μ (ScottOpen.inter B (U k))) i
          · exact μ.mono _ _
              (Set.inter_subset_inter_right _
                (by rw [htop]; exact Set.subset_iUnion (fun i => (U i).carrier) i))
  · refine iSup_le fun i => ?_
    exact mono μ hBA hfin
      (by rw [htop]; exact Set.subset_iUnion (fun i => (U i).carrier) i)

end diffVal

/-- Finite-mass difference valuation `μ_{A \\ B}`. -/
noncomputable def diffVal {D : Type u} [Dcpo D] (μ : ContValuation D)
    {A B : ScottOpen D} (hBA : B.carrier ⊆ A.carrier) (hfin : μ A < ⊤) :
    ContValuation D where
  toFun U := μ (ScottOpen.inter A U) - μ (ScottOpen.inter B U)
  strict U hU := diffVal.strict μ A B U hU
  mono _ _ hUV := diffVal.mono μ hBA hfin hUV
  modular U V Ucup Ucap hcup hcap := diffVal.modular μ hBA hfin U V Ucup Ucap hcup hcap
  scott ι U Utop hι hdir hUnion := diffVal.scott μ hBA hfin ι U Utop hι hdir hUnion

end GoubaultLarrecq21
