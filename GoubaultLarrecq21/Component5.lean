/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.DirectedHelpers
public import GoubaultLarrecq21.ScottContinuous
public import GoubaultLarrecq21.WayBelow
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.IsFinitelySeparated
public import GoubaultLarrecq21.IsFSDomain
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.SubprobSet
public import GoubaultLarrecq21.SubprobValuation
public import GoubaultLarrecq21.ProbValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.diffVal
public import GoubaultLarrecq21.profile
public import GoubaultLarrecq21.profileRange
public import GoubaultLarrecq21.preimageUpperScottOpen
public import GoubaultLarrecq21.openA
public import GoubaultLarrecq21.openB
public import GoubaultLarrecq21.cellC
public import GoubaultLarrecq21.profileRep
public import GoubaultLarrecq21.anchor
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.wPlusReal
public import GoubaultLarrecq21.wTentReal
public import GoubaultLarrecq21.WPlusReal
public import GoubaultLarrecq21.FPlusReal
public import GoubaultLarrecq21.psiReal
public import GoubaultLarrecq21.wPlus
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus
public import GoubaultLarrecq21.psiBuf
public import GoubaultLarrecq21.eta
public import GoubaultLarrecq21.kappa
public import GoubaultLarrecq21.rawTerm
public import GoubaultLarrecq21.rawCoeff
public import GoubaultLarrecq21.anchorCoeff
public import GoubaultLarrecq21.coeffMax
public import GoubaultLarrecq21.approxOp
public import GoubaultLarrecq21.anchorBound
public import GoubaultLarrecq21.activeProfiles
public import GoubaultLarrecq21.gridMesh
public import GoubaultLarrecq21.gridVal
public import GoubaultLarrecq21.approxOpReal
public import GoubaultLarrecq21.cellPushReal
public import GoubaultLarrecq21.indReal
public import GoubaultLarrecq21.sqFamily
public import GoubaultLarrecq21.Misc
public import GoubaultLarrecq21.Component1
public import GoubaultLarrecq21.Component2
public import GoubaultLarrecq21.Component3

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 5.3): upward closure of active profiles (alias of
`activeProfiles.upperClosure_props`). -/
theorem active_upperClosure_props {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (U : ScottOpen D) :
    ∃ (W : Finset (Finset D)) (UW : ScottOpen D),
      activeProfiles P U ⊆ W ∧
      W ⊆ P.R ∧
      (∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) ∧
      (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) ∧
      (UW : Set D) ⊆ (U : Set D) ∧
      (∀ S ∈ activeProfiles P U, (P.A S : Set D) ⊆ (UW : Set D)) :=
  activeProfiles.upperClosure_props P U

/-- **Subgoal** (Component 5.4a): uniform ceiling grid on `[0, C]` of mesh `δ > 0`. -/
theorem roundGrid_spec {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ (N : ℕ) (idx : ℝ → Fin (N + 1)),
      (∀ c, 0 ≤ c → c ≤ C → c ≤ (idx c : ℝ) * δ ∧ (idx c : ℝ) * δ ≤ c + δ) ∧
      (∀ c, c ≤ 0 → (idx c : ℝ) * δ = 0) := by
  classical
  let N : ℕ := ⌈C / δ⌉₊
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  have hN_bound : C ≤ (N : ℝ) * δ := by
    have : C / δ ≤ (N : ℝ) := Nat.le_ceil (C / δ)
    calc
      C = (C / δ) * δ := (div_mul_cancel₀ C hδ0).symm
      _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_right this (le_of_lt hδ)
  have hceil_ge (c : ℝ) (hc : 0 ≤ c) : c ≤ (⌈c / δ⌉₊ : ℝ) * δ := by
    have : c / δ ≤ (⌈c / δ⌉₊ : ℝ) := Nat.le_ceil _
    calc
      c = (c / δ) * δ := (div_mul_cancel₀ c hδ0).symm
      _ ≤ (⌈c / δ⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right this (le_of_lt hδ)
  have hceil_le (c : ℝ) (hc : 0 ≤ c) : (⌈c / δ⌉₊ : ℝ) * δ ≤ c + δ := by
    have hx0 : 0 ≤ c / δ := div_nonneg hc (le_of_lt hδ)
    have hx : (⌈c / δ⌉₊ : ℝ) ≤ c / δ + 1 := le_of_lt (Nat.ceil_lt_add_one hx0)
    calc
      (⌈c / δ⌉₊ : ℝ) * δ ≤ (c / δ + 1) * δ :=
        mul_le_mul_of_nonneg_right hx (le_of_lt hδ)
      _ = c + δ := by field_simp [hδ0]
  refine ⟨N, fun c =>
      if hc : 0 < c then
        ⟨min ⌈c / δ⌉₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩
      else ⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
  · intro c hc0 hcC
    by_cases hc : 0 < c
    · have hceil_ge' := hceil_ge c (le_of_lt hc)
      have hceil_le' := hceil_le c (le_of_lt hc)
      simp only [hc, ↓reduceDIte, Fin.val_mk]
      set m := min ⌈c / δ⌉₊ N with hm
      by_cases hcap : ⌈c / δ⌉₊ ≤ N
      · have : m = ⌈c / δ⌉₊ := by simp [hm, hcap]
        simpa [this] using And.intro hceil_ge' hceil_le'
      · have : m = N := by simp [hm, min_eq_right (le_of_not_ge hcap)]
        have h1 : c ≤ (N : ℝ) * δ := hcC.trans hN_bound
        have h2 : (N : ℝ) * δ ≤ c + δ := by
          have hN_le : (N : ℝ) ≤ ⌈c / δ⌉₊ := by exact_mod_cast (le_of_not_ge hcap)
          exact (mul_le_mul_of_nonneg_right hN_le (le_of_lt hδ)).trans hceil_le'
        simpa [this] using And.intro h1 h2
    · have hc_eq : c = 0 := le_antisymm (le_of_not_gt hc) hc0
      simp [hc, hc_eq, mul_zero]
      exact le_of_lt hδ
  · intro c hc
    simp [not_lt.mpr hc, mul_zero]

/-- **Subgoal** (Component 5.4): finite separator for `approxOp` via ceiling grid. -/
theorem component5_finite_separation {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ∃ M : Finset (ContValuation D),
      ∀ μ : ContValuation D, ∃ m ∈ M, approxOp P p hg μ ≤ m ∧ m ≤ μ := by
  classical
  rcases P.R.eq_empty_or_nonempty with hRempty | hRne
  · refine ⟨{ContValuation.zero}, fun μ => ⟨ContValuation.zero, by simp, ?_, ?_⟩⟩
    · intro U
      simp [approxOp, hRempty, ContValuation.finsetSum_apply, ContValuation.zero]
    · intro U; exact bot_le
  · have hδ : 0 < gridMesh P p := gridMesh.pos P p hRne
    have hCmax : 0 ≤ coeffMax P p := by
      unfold coeffMax
      exact mul_nonneg (le_of_lt (eta.one_sub_pos P p hEta))
        (add_nonneg (add_nonneg (le_of_lt p.K_pos)
          (mul_nonneg (le_of_lt p.hb) (sub_nonneg.mpr (le_of_lt p.K0_lt_K))))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt p.hb))
            (sub_nonneg.mpr (le_of_lt p.a_lt_a1))))
    obtain ⟨N, idx, hidx_bounds, hidx_zero⟩ := roundGrid_spec hCmax hδ
    let M : Finset (ContValuation D) :=
      Finset.univ.image (fun g : ({S // S ∈ P.R} → Fin (N + 1)) =>
        gridVal P (gridMesh P p) N g)
    refine ⟨M, fun μ => ?_⟩
    let gμ : {S // S ∈ P.R} → Fin (N + 1) := fun S => idx (anchorCoeff P p μ S.1)
    let lam : ContValuation D := gridVal P (gridMesh P p) N gμ
    refine ⟨lam, Finset.mem_image_of_mem _ (Finset.mem_univ gμ), ?_, ?_⟩
    · refine (approxOp.le_anchorBound P p hEta hg μ).trans ?_
      intro U
      simp only [anchorBound, lam, gridVal, ContValuation.finsetSum_apply, ContValuation.smul]
      refine Finset.sum_le_sum fun S _ => ?_
      have hle := (hidx_bounds (anchorCoeff P p μ S.1)
        (anchorCoeff.nonneg P p hEta μ S.1)
        (coeffMax.anchorCoeff_le P p hEta μ S.1)).1
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl
    · intro U
      have hzero : ∀ S : {S // S ∈ P.R}, μ (P.A S.1) ≤ ENNReal.ofReal p.a →
          (gμ S : ℝ) * gridMesh P p = 0 := fun S hr =>
        hidx_zero _ (le_of_eq (anchorCoeff.eq_zero_of_le_a P p μ hr))
      set Jplus := P.R.attach.filter
        (fun S => P.h S.1 S.2 ∈ U.carrier ∧ ENNReal.ofReal p.a < μ (P.A S.1))
      have hlam_eq :
          lam U = ∑ S ∈ Jplus, ENNReal.ofReal ((gμ S : ℝ) * gridMesh P p) :=
        gridVal.apply_eq_sum_Jplus P p.a (gridMesh P p) N gμ μ hzero U
      rw [hlam_eq]
      rcases Jplus.eq_empty_or_nonempty with hJempty | ⟨S₀, hS₀⟩
      · simp [hJempty]
      · have hS₀_mem : P.h S₀.1 S₀.2 ∈ U.carrier ∧ ENNReal.ofReal p.a < μ (P.A S₀.1) :=
          (Finset.mem_filter.mp hS₀).2
        have hA₀_sub : (P.A S₀.1 : Set D) ⊆ (U : Set D) := fun y hy =>
          U.isUpper (P.upper_dom S₀.1 S₀.2 y ((P.A_def S₀.1 y).mp hy)) hS₀_mem.1
        have ha_le_U : ENNReal.ofReal p.a ≤ μ U :=
          (le_of_lt hS₀_mem.2).trans (μ.mono _ _ hA₀_sub)
        have hstep1 : ∑ S ∈ Jplus, ENNReal.ofReal ((gμ S : ℝ) * gridMesh P p) ≤
            (∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1)) +
            (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun S _ => ?_
          rw [← ENNReal.ofReal_add (anchorCoeff.nonneg P p hEta μ S.1) (le_of_lt hδ)]
          exact ENNReal.ofReal_le_ofReal
            (hidx_bounds _ (anchorCoeff.nonneg P p hEta μ S.1)
              (coeffMax.anchorCoeff_le P p hEta μ S.1)).2
        have hstep2 : ∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1) ≤
            ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U := by
          have hle_tau :
              ∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1) ≤
                anchorBound P p μ U := by
            simp only [anchorBound, ContValuation.finsetSum_apply, ContValuation.smul]
            have h1 :
                ∑ S ∈ Jplus, ENNReal.ofReal (anchorCoeff P p μ S.1) =
                  ∑ S ∈ Jplus,
                    ENNReal.ofReal (anchorCoeff P p μ S.1) * dirac (P.h S.1 S.2) U := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hhU : P.h S.1 S.2 ∈ U.carrier := (Finset.mem_filter.mp hS).2.1
              simp [dirac.apply_eq, hhU]
            rw [h1]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          exact hle_tau.trans (anchorBound.le_capacity P p hEta μ U)
        have hstep3 : (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p) ≤
            ENNReal.ofReal ((eta P p) ^ 2) * μ U := by
          have hcard : (Jplus.card : ℝ) ≤ (P.R.card : ℝ) := by
            have := Finset.card_le_card (Finset.filter_subset
              (fun S : {S // S ∈ P.R} =>
                P.h S.1 S.2 ∈ U.carrier ∧ ENNReal.ofReal p.a < μ (P.A S.1))
              P.R.attach)
            rw [Finset.card_attach] at this
            exact Nat.cast_le.mpr this
          have hcard_pos : (P.R.card : ℝ) ≠ 0 :=
            ne_of_gt (Nat.cast_pos.mpr hRne.card_pos)
          have hmul : (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p) ≤
              ENNReal.ofReal ((eta P p) ^ 2 * p.a) := by
            rw [← ENNReal.ofReal_natCast Jplus.card,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg Jplus.card)]
            apply ENNReal.ofReal_le_ofReal
            calc (Jplus.card : ℝ) * gridMesh P p
                ≤ (P.R.card : ℝ) * gridMesh P p :=
                  mul_le_mul_of_nonneg_right hcard (le_of_lt hδ)
              _ = (eta P p) ^ 2 * p.a := by
                  unfold gridMesh; field_simp [hcard_pos]
          calc (Jplus.card : ℝ≥0∞) * ENNReal.ofReal (gridMesh P p)
              ≤ ENNReal.ofReal ((eta P p) ^ 2 * p.a) := hmul
            _ = ENNReal.ofReal ((eta P p) ^ 2) * ENNReal.ofReal p.a :=
                ENNReal.ofReal_mul (sq_nonneg _)
            _ ≤ ENNReal.ofReal ((eta P p) ^ 2) * μ U := mul_le_mul' le_rfl ha_le_U
        calc ∑ S ∈ Jplus, ENNReal.ofReal ((gμ S : ℝ) * gridMesh P p)
            ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U +
              ENNReal.ofReal ((eta P p) ^ 2) * μ U :=
                hstep1.trans (add_le_add hstep2 hstep3)
          _ = (ENNReal.ofReal (1 - (eta P p) ^ 2) +
                ENNReal.ofReal ((eta P p) ^ 2)) * μ U := (add_mul _ _ _).symm
          _ = μ U := by
              rw [← ENNReal.ofReal_add (le_of_lt (eta.one_sub_sq_pos P p hEta))
                (sq_nonneg _)]
              simp

/-- **Subgoal** (Component 5): capacity bound and finite separation for `approxOp`. -/
theorem component5_capacity_and_separation {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    (∀ μ U, approxOp P p hg μ U ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U) ∧
    (∃ M : Finset (ContValuation D), ∀ μ, ∃ lam ∈ M, approxOp P p hg μ ≤ lam ∧ lam ≤ μ) :=
  ⟨approxOp.le_capacity P p hEta hg, component5_finite_separation P p hEta hg⟩

end GoubaultLarrecq21
