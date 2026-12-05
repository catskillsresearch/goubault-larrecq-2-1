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
/-- **Subgoal** (component5_capacity_and_separation): open tip — body contains `sorry`. -/

theorem component5_capacity_and_separation {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ∃ M : Finset (ContValuation D), ∀ μ, ∃ lam ∈ M, approxOp P p hg μ ≤ lam ∧ lam ≤ μ :=
  sorry
/-- **Subgoal** (component5_finite_separation): open tip — body contains `sorry`. -/

theorem component5_finite_separation {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ∃ M : Finset (ContValuation D),
      ∀ μ : ContValuation D, ∃ m ∈ M, approxOp P p hg μ ≤ m ∧ m ≤ μ :=
  sorry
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

end GoubaultLarrecq21
