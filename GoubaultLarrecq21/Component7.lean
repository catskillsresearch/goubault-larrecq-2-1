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
public import GoubaultLarrecq21.Component5
public import GoubaultLarrecq21.Component6

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 7.1a): single way-below pair reached by scaled FS pushforward. -/
theorem single_fs_pushforward_reach {D : Type*} [ContinuousDcpo D]
    (F : Set (D → D)) (hFne : F.Nonempty) (hFdir : DirectedOn (· ≤ ·) F)
    (hFfs : ∀ f ∈ F, IsFinitelySeparated f)
    (hFlub : ∀ x : D, IsLUB ((fun f : D → D => f x) '' F) x)
    {σ ν : ContValuation D} (hwb : σ ≪ ν) :
    ∃ (ε : ℝ) (f : D → D) (hf : f ∈ F),
      0 < ε ∧ ε < 1 / 2 ∧
      ∀ U : ScottOpen D,
        σ U ≤ ENNReal.ofReal (1 - ε) *
          pushforward (f ∘ f) (ScottContinuous.comp (hFfs f hf).1 (hFfs f hf).1) ν U := by
  sorry

/-- **Subgoal** (Component 7.1b): finite batch of way-below pairs reached by one scaled FS pushforward. -/
theorem fin_batch_fs_pushforward_reach {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (L : ℕ) (σ ν : Fin L → ContValuation D)
    (hwb : ∀ i, σ i ≪ ν i) :
    ∃ (ε : ℝ) (f : D → D) (hf : IsFinitelySeparated f),
      0 < ε ∧ ε < 1 / 2 ∧
      ∀ (i : Fin L) (U : ScottOpen D),
        σ i U ≤ ENNReal.ofReal (1 - ε) *
          pushforward (f ∘ f) (ScottContinuous.comp hf.1 hf.1) (ν i) U := by
  sorry

/-- **Subgoal** (Component 7.2b): positive floor and finite ceiling for nonzero cell masses. -/
theorem finset_pos_min_and_max {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (L : ℕ) (ν : Fin L → ContValuation D) (hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤) :
    ∃ (rmin Mmax : ℝ), 0 < rmin ∧ 0 ≤ Mmax ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) = 0 ∨ ENNReal.ofReal rmin ≤ ν i (P.A S)) ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) ≤ ENNReal.ofReal Mmax) := by
  classical
  have hA_lt (i : Fin L) (S : Finset D) : ν i (P.A S) < ⊤ :=
    lt_of_le_of_lt ((ν i).mono _ _ (Set.subset_univ _)) (hfin i)
  let posPairs : Finset (Fin L × Finset D) :=
    ((Finset.univ : Finset (Fin L)).product P.R).filter fun p => ν p.1 (P.A p.2) ≠ 0
  let posVals : Finset ℝ := posPairs.image fun p => (ν p.1 (P.A p.2)).toReal
  let rmin : ℝ := if h : posVals.Nonempty then posVals.min' h else 1
  have hrmin_pos : 0 < rmin := by
    by_cases h : posVals.Nonempty
    · simp only [rmin, h, ↓reduceDIte]
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (posVals.min'_mem h)
      have hne : ν p.1 (P.A p.2) ≠ 0 := (Finset.mem_filter.mp hp).2
      rw [← heq]
      exact ENNReal.toReal_pos hne (ne_of_lt (hA_lt p.1 p.2))
    · simp only [rmin, h, ↓reduceDIte]; exact one_pos
  let Mmax : ℝ := ∑ i : Fin L, (ν i (ScottOpen.univ D)).toReal
  have hMmax_nonneg : 0 ≤ Mmax := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨rmin, Mmax, hrmin_pos, hMmax_nonneg, ?_, ?_⟩
  · intro i S hS
    by_cases h0 : ν i (P.A S) = 0
    · exact Or.inl h0
    · right
      have hp : (i, S) ∈ posPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hS⟩, h0⟩
      have hmem : (ν i (P.A S)).toReal ∈ posVals :=
        Finset.mem_image.mpr ⟨(i, S), hp, rfl⟩
      have hle : rmin ≤ (ν i (P.A S)).toReal := by
        by_cases hne : posVals.Nonempty
        · simp only [rmin, hne, ↓reduceDIte]
          exact Finset.min'_le posVals _ hmem
        · exact (hne ⟨_, hmem⟩).elim
      have hlt : ν i (P.A S) < ⊤ := hA_lt i S
      rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
      exact ENNReal.ofReal_le_ofReal hle
  · intro i S hS
    have hleA : ν i (P.A S) ≤ ν i (ScottOpen.univ D) :=
      (ν i).mono _ _ (Set.subset_univ _)
    have hle : (ν i (P.A S)).toReal ≤ (ν i (ScottOpen.univ D)).toReal :=
      ENNReal.toReal_mono (ne_of_lt (hfin i)) hleA
    have hsum : (ν i (ScottOpen.univ D)).toReal ≤ Mmax := by
      simpa [Mmax] using
        (Finset.single_le_sum (f := fun j => (ν j (ScottOpen.univ D)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i) :
          (ν i (ScottOpen.univ D)).toReal ≤ ∑ j : Fin L, (ν j (ScottOpen.univ D)).toReal)
    have hlt : ν i (P.A S) < ⊤ := hA_lt i S
    rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
    exact ENNReal.ofReal_le_ofReal (hle.trans hsum)

namespace TentParams
/-- **Subgoal** (Component 7.2): choose tent parameters placing cell masses on the plateau. -/
theorem choose {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (L : ℕ) (ν : Fin L → ContValuation D) (hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤) :
    ∃ p : TentParams,
      eta P p ≤ ε ∧
      eta P p < 1 / 2 ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) < ENNReal.ofReal p.K0) ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) = 0 ∨ ENNReal.ofReal p.a1 ≤ ν i (P.A S)) := by
  obtain ⟨rmin, Mmax, hrmin, hMmax, hlower, hupper⟩ := finset_pos_min_and_max P L ν hfin
  let b : ℝ := ε / ((P.R.card : ℝ) ^ 2 + 1)
  have hden : 0 < (P.R.card : ℝ) ^ 2 + 1 := by positivity
  have hb : 0 < b := div_pos hε0 hden
  let a : ℝ := rmin * Real.exp (-(1 / b))
  have ha : 0 < a := mul_pos hrmin (Real.exp_pos _)
  have ha1_eq : a * Real.exp (1 / b) = rmin := by
    dsimp only [a]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let K0 : ℝ := max rmin (Mmax + 1)
  have hK0 : a * Real.exp (1 / b) ≤ K0 := by rw [ha1_eq]; exact le_max_left _ _
  let p : TentParams := ⟨b, a, K0, hb, ha, hK0⟩
  have heta_le : eta P p ≤ ε := by
    unfold eta
    dsimp only [p, b]
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  have hMmax_lt_K0 : Mmax < p.K0 := by
    dsimp only [p, K0]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hK0_pos : 0 < p.K0 := lt_of_le_of_lt hMmax hMmax_lt_K0
  refine ⟨p, heta_le, lt_of_le_of_lt heta_le hεhalf, ?_, ?_⟩
  · intro i S hS
    exact lt_of_le_of_lt (hupper i S hS)
      ((ENNReal.ofReal_lt_ofReal_iff hK0_pos).mpr hMmax_lt_K0)
  · intro i S hS
    have : p.a1 = rmin := ha1_eq
    rw [this]
    exact hlower i S hS
end TentParams

/-- **Subgoal** (Component 7): finite-batch reaching via profile approxOp. -/
theorem component7_batch_reaching {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (n : ℕ)
    (u x : Fin n → ContValuation D) (hwb : ∀ i, u i ≪ x i) :
    ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
      (hEta : eta (component2_profile_anchor hf) p < 1 / 2),
      ∀ i, u i ≤ approxOp (component2_profile_anchor hf) p
        (ScottContinuous.comp hf.1 hf.1) (x i) := by
  sorry

end GoubaultLarrecq21
