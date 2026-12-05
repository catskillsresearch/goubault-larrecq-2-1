/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottContinuous
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus
public import GoubaultLarrecq21.psiBuf
public import GoubaultLarrecq21.indReal
public import GoubaultLarrecq21.cellPushReal
public import GoubaultLarrecq21.cellSelfTaperLe
public import GoubaultLarrecq21.upwardMoveUpdates

@[expose] public section

open scoped BigOperators ENNReal

namespace GoubaultLarrecq21

namespace approxOpReal

noncomputable def cellRow {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D)
    (U : ScottOpen D) (V : { x // x ∈ P.R }) : ℝ :=
  wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
    psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U +
    (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
      indReal (P.h V.1 V.2) U

noncomputable def realSum {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) : ℝ :=
  ∑ V ∈ P.R.attach, cellRow P p hg μ U V

private theorem indReal_le_of_le {D : Type*} [Dcpo D] (U : ScottOpen D) {a b : D} (hle : a ≤ b) :
    indReal a U ≤ indReal b U := by
  classical
  dsimp [indReal]
  split_ifs with ha hb
  · rfl
  · exact absurd (U.isUpper hle ha) hb
  · norm_num
  · norm_num

private theorem indReal_ffx_le_hS {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (S : Finset D) (hS : S ∈ P.R) {x : D} (hxS : S = P.k x) (U : ScottOpen D) :
    indReal (f (f x)) U ≤ indReal (P.h S hS) U :=
  indReal_le_of_le U (P.cell_dom S hS x hxS.symm)

/-- Neutral cells (`V ∉ {S,T}`) in the strict upward-move case. -/
private theorem mono_upward_ssubset_neutral {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D} (hfin : μ (ScottOpen.univ D) < ⊤)
    (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D)
    (hr_le : ∀ V, μ (P.A V) ≤ μ' (P.A V))
    (hneutral : ∀ V, V ≠ S → V ≠ T → cellPushReal P hg μ' V U = cellPushReal P hg μ V U)
    {V : { x // x ∈ P.R }} (hVS : V.1 ≠ S) (hVT : V.1 ≠ T) :
    cellRow P p hg μ U V ≤ cellRow P p hg μ' U V := by
  classical
  dsimp [cellRow]
  set AV := P.A V.1
  have hVmem : V.1 ∈ P.R := V.2
  have hr_fin : μ AV ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (μ.mono AV (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin)
  have hr'_fin : μ' AV ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (μ'.mono AV (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin')
  have h1 :
      wTent p (μ AV) * cellPushReal P hg μ V.1 U +
          psiBuf p (μ AV) * indReal (P.h V.1 hVmem) U ≤
        wTent p (μ' AV) * cellPushReal P hg μ' V.1 U +
          psiBuf p (μ' AV) * indReal (P.h V.1 hVmem) U := by
    have hst :=
      cell_self_taper_le p (ENNReal.toReal_nonneg : 0 ≤ (μ AV).toReal)
        (ENNReal.toReal_mono hr'_fin (hr_le V.1))
        (cellPushReal.bounds P hg (μ := μ) (hfin := hfin) (V := V.1) (hV := hVmem) U).1
        (indReal.nonneg (P.h V.1 hVmem) U)
        (cellPushReal.bounds P hg (μ := μ) (hfin := hfin) (V := V.1) (hV := hVmem) U).2
    have hst' :
        wTent p (μ AV) * cellPushReal P hg μ V.1 U +
            psiBuf p (μ AV) * indReal (P.h V.1 hVmem) U ≤
          wTent p (μ' AV) * cellPushReal P hg μ V.1 U +
            psiBuf p (μ' AV) * indReal (P.h V.1 hVmem) U := by
      simpa [ENNReal.ofReal_toReal hr_fin, ENNReal.ofReal_toReal hr'_fin] using hst
    have hnew :
        wTent p (μ' AV) * cellPushReal P hg μ V.1 U ≤
          wTent p (μ' AV) * cellPushReal P hg μ' V.1 U :=
      mul_le_mul_of_nonneg_left (le_of_eq (hneutral V.1 hVS hVT).symm) (wTent.nonneg p _)
    linarith
  have h2 :
      (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ AV) (μ (P.A W))) *
          indReal (P.h V.1 hVmem) U ≤
        (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ' AV) (μ' (P.A W))) *
          indReal (P.h V.1 hVmem) U := by
    refine mul_le_mul_of_nonneg_right ?_ (indReal.nonneg (P.h V.1 hVmem) U)
    exact Finset.sum_le_sum fun W _ => FPlus.mono p (hr_le V.1) (hr_le W)
  linarith

/-- Moved-mass compensation on indicators (passs1: `g(x)∈U ⇒ g(y)∈U ∧ h_S∈U`). -/
private theorem moved_mass_nonneg (_p : TentParams) {wS wT' qR dgx : ℝ}
    (_hwS0 : 0 ≤ wS) (_hwT'0 : 0 ≤ wT') (hq0 : 0 ≤ qR) (hdgx0 : 0 ≤ dgx) :
    -(wS * (qR * dgx)) + (qR * max (wS - wT') 0) * dgx + wT' * (qR * dgx) ≥ 0 := by
  by_cases hw : wT' ≤ wS
  · have hmax : max (wS - wT') 0 = wS - wT' := max_eq_left (sub_nonneg.mpr hw)
    rw [hmax]
    have hEq :
        -(wS * (qR * dgx)) + (qR * (wS - wT')) * dgx + wT' * (qR * dgx) = 0 := by ring
    linarith [hEq]
  · have hw' : wS ≤ wT' := le_of_not_ge hw
    have hmax : max (wS - wT') 0 = 0 := max_eq_right (sub_nonpos.mpr hw')
    rw [hmax]
    have hEq :
        -(wS * (qR * dgx)) + (qR * (0 : ℝ)) * dgx + wT' * (qR * dgx) =
          (wT' - wS) * (qR * dgx) := by ring
    rw [hEq]
    exact mul_nonneg (sub_nonneg.mpr hw') (mul_nonneg hq0 hdgx0)

/-- **Subgoal** (approxOpReal): combined `S`/`T` rows (cross-transport on `(S,T)`). -/
private theorem mono_upward_ssubset_ST {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} {S T : Finset D} (hS : S = P.k x) (_hT : T = P.k y) (hST : S ⊂ T)
    (hxy : x ≤ y) (U : ScottOpen D) (hSmem : S ∈ P.R) (hTmem : T ∈ P.R)
    (hr_le : ∀ V, μ (P.A V) ≤ μ' (P.A V)) (hrS : μ' (P.A S) = μ (P.A S))
    (hrT_toReal : (μ' (P.A T)).toReal = (μ (P.A T)).toReal + (q : ℝ))
    (hrT_le_rS : (μ (P.A T)).toReal + (q : ℝ) ≤ (μ (P.A S)).toReal)
    (hcellS :
      cellPushReal P hg μ S U =
        cellPushReal P hg μ' S U + (q : ℝ) * indReal (f (f x)) U)
    (hcellT :
      cellPushReal P hg μ' T U =
        cellPushReal P hg μ T U + (q : ℝ) * indReal (f (f y)) U) :
    cellRow P p hg μ U ⟨S, hSmem⟩ + cellRow P p hg μ U ⟨T, hTmem⟩ ≤
      cellRow P p hg μ' U ⟨S, hSmem⟩ + cellRow P p hg μ' U ⟨T, hTmem⟩ := by
  classical
  set rS := (μ (P.A S)).toReal with hrS_def
  set rT := (μ (P.A T)).toReal with hrT_def
  set qR := (q : ℝ)
  set dS := indReal (P.h S hSmem) U
  set dT := indReal (P.h T hTmem) U
  set dgx := indReal (f (f x)) U
  set dgy := indReal (f (f y)) U
  set mS := cellPushReal P hg μ S U
  set mS' := cellPushReal P hg μ' S U
  set mT := cellPushReal P hg μ T U
  set mT' := cellPushReal P hg μ' T U
  set wS := wTent p (μ (P.A S))
  set wT := wTent p (μ (P.A T))
  set wT' := wTent p (μ' (P.A T))
  set ψS := psiBuf p (μ (P.A S))
  set ψT := psiBuf p (μ (P.A T))
  set ψT' := psiBuf p (μ' (P.A T))
  have hrS_fin : μ (P.A S) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (μ.mono (P.A S) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin)
  have hrT_fin : μ (P.A T) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (μ.mono (P.A T) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin)
  have hAT'ne : μ' (P.A T) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (μ'.mono (P.A T) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin')
  have hdgx_le_hS : dgx ≤ dS := indReal_ffx_le_hS P S hSmem (by rw [hS]) U
  have hdx_le_dy : dgx ≤ dgy := indReal_le_of_le U (hg.1 hxy)
  have hq0 : 0 ≤ qR := NNReal.coe_nonneg _
  have hrT0 : 0 ≤ rT := ENNReal.toReal_nonneg
  have hμS : μ (P.A S) = ENNReal.ofReal rS := (ENNReal.ofReal_toReal hrS_fin).symm
  have hμT : μ (P.A T) = ENNReal.ofReal rT := (ENNReal.ofReal_toReal hrT_fin).symm
  have hμT' : μ' (P.A T) = ENNReal.ofReal (rT + qR) := by
    have := (ENNReal.ofReal_toReal hAT'ne).symm
    simpa [ENNReal.toReal_add hrT_fin (ne_of_lt ENNReal.coe_lt_top), hrT_toReal, qR] using this
  have hFpair :
      FPlus p (μ (P.A S)) (μ' (P.A T)) - FPlus p (μ (P.A S)) (μ (P.A T)) ≥
        qR * max (wS - wT') 0 := by
    have hcross :=
      FPlus.cross_transport_comp p (ht := hrT0) (hq := hq0) (hle := hrT_le_rS)
    have hw1 : wTent p (ENNReal.ofReal rS) = wS := by
      dsimp [wS]; congr 1; exact hμS.symm
    have hw2 : wTent p (ENNReal.ofReal (rT + qR)) = wT' := by
      dsimp [wT']; congr 1; exact hμT'.symm
    simpa [hμS, hμT, hμT', hw1, hw2] using hcross
  have htaperT : wT * mT + ψT * dT ≤ wT' * mT + ψT' * dT := by
    have hst :=
      cell_self_taper_le p hrT0 (ENNReal.toReal_mono hAT'ne (hr_le T))
        (cellPushReal.bounds P hg (μ := μ) (hfin := hfin) (V := T) (hV := hTmem) U).1
        (indReal.nonneg (P.h T hTmem) U)
        (cellPushReal.bounds P hg (μ := μ) (hfin := hfin) (V := T) (hV := hTmem) U).2
    -- rewrite ofReal rT back to μ (A T)
    have hw : wTent p (ENNReal.ofReal rT) = wT := by
      dsimp [wT]; congr 1; exact hμT.symm
    have hψ : psiBuf p (ENNReal.ofReal rT) = ψT := by
      dsimp [ψT]; congr 1; exact hμT.symm
    have hw' : wTent p (ENNReal.ofReal (μ' (P.A T)).toReal) = wT' := by
      dsimp [wT']; congr 1; exact ENNReal.ofReal_toReal hAT'ne
    have hψ' : psiBuf p (ENNReal.ofReal (μ' (P.A T)).toReal) = ψT' := by
      dsimp [ψT']; congr 1; exact ENNReal.ofReal_toReal hAT'ne
    simpa [hw, hψ, hw', hψ', mT, dT] using hst
  set FSμ := ∑ W ∈ P.R.filter (fun W => S ⊂ W), FPlus p (μ (P.A S)) (μ (P.A W))
  set FSμ' := ∑ W ∈ P.R.filter (fun W => S ⊂ W), FPlus p (μ (P.A S)) (μ' (P.A W))
  set FTμ := ∑ W ∈ P.R.filter (fun W => T ⊂ W), FPlus p (μ (P.A T)) (μ (P.A W))
  set FTμ' := ∑ W ∈ P.R.filter (fun W => T ⊂ W), FPlus p (μ' (P.A T)) (μ' (P.A W))
  have hT_in : T ∈ P.R.filter (fun W => S ⊂ W) := by
    simp [Finset.mem_filter, hTmem, hST]
  have hFS_ge_pair :
      FSμ' - FSμ ≥
        FPlus p (μ (P.A S)) (μ' (P.A T)) - FPlus p (μ (P.A S)) (μ (P.A T)) := by
    set rest := (P.R.filter (fun W => S ⊂ W)).erase T
    have hμ_split :
        FSμ =
          FPlus p (μ (P.A S)) (μ (P.A T)) +
            ∑ W ∈ rest, FPlus p (μ (P.A S)) (μ (P.A W)) :=
      (Finset.add_sum_erase _ (fun W => FPlus p (μ (P.A S)) (μ (P.A W))) hT_in).symm
    have hμ'_split :
        FSμ' =
          FPlus p (μ (P.A S)) (μ' (P.A T)) +
            ∑ W ∈ rest, FPlus p (μ (P.A S)) (μ' (P.A W)) :=
      (Finset.add_sum_erase _ (fun W => FPlus p (μ (P.A S)) (μ' (P.A W))) hT_in).symm
    have hrest :
        ∑ W ∈ rest, FPlus p (μ (P.A S)) (μ (P.A W)) ≤
          ∑ W ∈ rest, FPlus p (μ (P.A S)) (μ' (P.A W)) :=
      Finset.sum_le_sum fun W _ => FPlus.mono p le_rfl (hr_le W)
    linarith [hμ_split, hμ'_split, hrest]
  have hFT_mono : FTμ ≤ FTμ' :=
    Finset.sum_le_sum fun W _ => FPlus.mono p (hr_le T) (hr_le W)
  have hmS : mS = mS' + qR * dgx := by simpa [mS, mS', qR, dgx] using hcellS
  have hmT : mT' = mT + qR * dgy := by simpa [mT, mT', qR, dgy] using hcellT
  have hwSμ' : wTent p (μ' (P.A S)) = wS := by dsimp [wS]; rw [hrS]
  have hψSμ' : psiBuf p (μ' (P.A S)) = ψS := by dsimp [ψS]; rw [hrS]
  have hFSμ'_eq :
      (∑ W ∈ P.R.filter (fun W => S ⊂ W), FPlus p (μ' (P.A S)) (μ' (P.A W))) = FSμ' := by
    simp [FSμ', hrS]
  have hrowS :
      cellRow P p hg μ U ⟨S, hSmem⟩ = wS * mS + ψS * dS + FSμ * dS := by
    rfl
  have hrowS' :
      cellRow P p hg μ' U ⟨S, hSmem⟩ = wS * mS' + ψS * dS + FSμ' * dS := by
    dsimp [cellRow]
    simp [hwSμ', hψSμ', hFSμ'_eq, mS', dS, ψS, wS]
  have hrowT :
      cellRow P p hg μ U ⟨T, hTmem⟩ = wT * mT + ψT * dT + FTμ * dT := by
    rfl
  have hrowT' :
      cellRow P p hg μ' U ⟨T, hTmem⟩ = wT' * mT' + ψT' * dT + FTμ' * dT := by
    rfl
  have hS_delta :
      wS * mS' + ψS * dS + FSμ' * dS - (wS * mS + ψS * dS + FSμ * dS) ≥
        -(wS * (qR * dgx)) + (qR * max (wS - wT') 0) * dgx := by
    have hww : wS * mS' - wS * mS = -(wS * (qR * dgx)) := by
      calc wS * mS' - wS * mS
          = wS * (mS' - mS) := by ring
        _ = wS * (mS' - (mS' + qR * dgx)) := by rw [hmS]
        _ = -(wS * (qR * dgx)) := by ring
    have hF :
        FSμ' * dS - FSμ * dS ≥
          (FPlus p (μ (P.A S)) (μ' (P.A T)) - FPlus p (μ (P.A S)) (μ (P.A T))) * dS := by
      have hnn : 0 ≤ dS := indReal.nonneg _ _
      have hEq : FSμ' * dS - FSμ * dS = (FSμ' - FSμ) * dS := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hFS_ge_pair hnn
    have hFd :
        (FPlus p (μ (P.A S)) (μ' (P.A T)) - FPlus p (μ (P.A S)) (μ (P.A T))) * dS ≥
          (qR * max (wS - wT') 0) * dgx := by
      have h1 := mul_le_mul_of_nonneg_right hFpair (indReal.nonneg (P.h S hSmem) U)
      have hmax0 : 0 ≤ max (wS - wT') 0 := le_max_right _ _
      have h2 :
          (qR * max (wS - wT') 0) * dgx ≤ (qR * max (wS - wT') 0) * dS :=
        mul_le_mul_of_nonneg_left hdgx_le_hS (mul_nonneg hq0 hmax0)
      linarith
    linarith
  have hT_delta :
      wT' * mT' + ψT' * dT + FTμ' * dT - (wT * mT + ψT * dT + FTμ * dT) ≥
        wT' * (qR * dgx) := by
    have ht : wT' * mT' + ψT' * dT - (wT * mT + ψT * dT) ≥ wT' * (qR * dgy) := by
      calc wT' * mT' + ψT' * dT - (wT * mT + ψT * dT)
          = wT' * (mT + qR * dgy) + ψT' * dT - (wT * mT + ψT * dT) := by rw [hmT]
        _ = (wT' * mT + ψT' * dT - (wT * mT + ψT * dT)) + wT' * (qR * dgy) := by ring
        _ ≥ 0 + wT' * (qR * dgy) := by
            have := htaperT; linarith
        _ = wT' * (qR * dgy) := by ring
    have hF : FTμ' * dT - FTμ * dT ≥ 0 := by
      have hEq : FTμ' * dT - FTμ * dT = (FTμ' - FTμ) * dT := by ring
      rw [hEq]
      exact mul_nonneg (sub_nonneg.mpr hFT_mono) (indReal.nonneg (P.h T hTmem) U)
    have hd : wT' * (qR * dgy) ≥ wT' * (qR * dgx) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdx_le_dy hq0) (wTent.nonneg p _)
    linarith
  have hmoved :=
    moved_mass_nonneg p (wS := wS) (wT' := wT') (qR := qR) (dgx := dgx)
      (wTent.nonneg p _) (wTent.nonneg p _) hq0 (indReal.nonneg _ _)
  calc cellRow P p hg μ U ⟨S, hSmem⟩ + cellRow P p hg μ U ⟨T, hTmem⟩
      = (wS * mS + ψS * dS + FSμ * dS) + (wT * mT + ψT * dT + FTμ * dT) := by
        rw [hrowS, hrowT]
    _ ≤ (wS * mS' + ψS * dS + FSμ' * dS) + (wT' * mT' + ψT' * dT + FTμ' * dT) := by
        linarith [hS_delta, hT_delta, hmoved]
    _ = cellRow P p hg μ' U ⟨S, hSmem⟩ + cellRow P p hg μ' U ⟨T, hTmem⟩ := by
        rw [hrowS', hrowT']

/-- Helper: monotonicity on `realSum` under strict upward move. -/
private theorem mono_upward_ssubset_realSum {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    realSum P p hg μ U ≤ realSum P p hg μ' U := by
  classical
  let S := P.k x
  let T := P.k y
  obtain ⟨hr_le, hrS, hrT_toReal, hrT_le_rS, hneutral, hcellS, hcellT⟩ :=
    upward_move_updates_ssubset P hg hfin hfin' hxy hST hmove U
  have hSmem : S ∈ P.R := P.mem_R x
  have hTmem : T ∈ P.R := P.mem_R y
  have hSneT : S ≠ T := ne_of_ssubset hST
  refine
    (show
        ∑ V ∈ P.R.attach, cellRow P p hg μ U V ≤
          ∑ V ∈ P.R.attach, cellRow P p hg μ' U V from ?_)
  -- peel off S then T
  have hVSmem : (⟨S, hSmem⟩ : { x // x ∈ P.R }) ∈ P.R.attach := Finset.mem_attach _ _
  have hVTmem : (⟨T, hTmem⟩ : { x // x ∈ P.R }) ∈ P.R.attach := Finset.mem_attach _ _
  set VS : { x // x ∈ P.R } := ⟨S, hSmem⟩
  set VT : { x // x ∈ P.R } := ⟨T, hTmem⟩
  have hVS_ne_VT : VS ≠ VT := fun h => hSneT (Subtype.ext_iff.mp h)
  have hVT_in_erase : VT ∈ P.R.attach.erase VS :=
    Finset.mem_erase.mpr ⟨Ne.symm hVS_ne_VT, hVTmem⟩
  set rest := (P.R.attach.erase VS).erase VT
  have hsum (ν : ContValuation D) :
      ∑ V ∈ P.R.attach, cellRow P p hg ν U V =
        cellRow P p hg ν U VS + cellRow P p hg ν U VT +
          ∑ V ∈ rest, cellRow P p hg ν U V := by
    have h1 := Finset.add_sum_erase (P.R.attach) (cellRow P p hg ν U) (by exact hVSmem)
    have h2 := Finset.add_sum_erase (P.R.attach.erase VS) (cellRow P p hg ν U) hVT_in_erase
    dsimp [rest] at h2 ⊢
    linarith [h1, h2]
  have hST_le :=
    mono_upward_ssubset_ST P p hg hfin hfin' (S := S) (T := T) rfl rfl hST hxy U hSmem hTmem
      hr_le hrS hrT_toReal hrT_le_rS hcellS hcellT
  have hrest :
      ∑ V ∈ rest, cellRow P p hg μ U V ≤ ∑ V ∈ rest, cellRow P p hg μ' U V := by
    refine Finset.sum_le_sum fun V hV => ?_
    have hneT : V ≠ VT := (Finset.mem_erase.mp hV).1
    have hneS : V ≠ VS := (Finset.mem_erase.mp (Finset.mem_erase.mp hV).2).1
    exact mono_upward_ssubset_neutral P p hg hfin hfin' (S := S) (T := T) rfl rfl hST hmove U
      hr_le hneutral (fun h => hneS (Subtype.ext h)) (fun h => hneT (Subtype.ext h))
  calc ∑ V ∈ P.R.attach, cellRow P p hg μ U V
      = cellRow P p hg μ U VS + cellRow P p hg μ U VT + ∑ V ∈ rest, cellRow P p hg μ U V :=
        hsum μ
    _ ≤ cellRow P p hg μ' U VS + cellRow P p hg μ' U VT + ∑ V ∈ rest, cellRow P p hg μ' U V := by
        linarith [hST_le, hrest]
    _ = ∑ V ∈ P.R.attach, cellRow P p hg μ' U V := (hsum μ').symm

theorem realSum_eq {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) :
    realSum P p hg μ U =
      ∑ V ∈ P.R.attach,
        (wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
          psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U +
          (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
            indReal (P.h V.1 V.2) U) := by
  rfl

end approxOpReal

/-- Real-valued `(1 - η)⁻¹`-normalized formula for `Q(μ)(U)` (passs1 Layer 6.2). -/
noncomputable def approxOpReal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) : ℝ := by
  classical
  exact ∑ V ∈ P.R.attach,
    (wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
      psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U +
      (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
        indReal (P.h V.1 V.2) U)

namespace approxOpReal

/-- **Subgoal** (approxOpReal): monotonicity under strict upward move `k x ⊂ k y` (passs1 Layer 6.2e). -/
theorem mono_upward_ssubset {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    approxOpReal P p hg μ U ≤ approxOpReal P p hg μ' U := by
  classical
  -- Under `classical`, `approxOpReal` matches `realSum`/`cellRow`.
  change realSum P p hg μ U ≤ realSum P p hg μ' U
  exact mono_upward_ssubset_realSum P p hg hfin hfin' hxy hST hmove U

end approxOpReal

end GoubaultLarrecq21
