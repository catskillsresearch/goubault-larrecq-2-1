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
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.diffVal
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.cellPushReal

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

private theorem profile_mass_le_atom_add {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {y : D}
    (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U) (V : Finset D) :
    μ (P.A V) ≤ μ' (P.A V) := by
  have := hadd (P.A V)
  rw [this]
  exact le_add_of_nonneg_right (by
    dsimp [dirac]
    split_ifs <;> norm_num [mul_nonneg, NNReal.coe_nonneg])

private theorem diffVal_le_atom_add {D : Type*} [Dcpo D] (μ μ' : ContValuation D)
    {A B : ScottOpen D} (hBA : B.carrier ⊆ A.carrier) (hfin : μ A < ⊤)
    {q : NNReal} {y : D} (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U)
    (U : ScottOpen D) :
    μ (ScottOpen.inter A U) - μ (ScottOpen.inter B U) ≤
      μ' (ScottOpen.inter A U) - μ' (ScottOpen.inter B U) := by
  classical
  set AI := ScottOpen.inter A U
  set BI := ScottOpen.inter B U
  have hAI := hadd AI
  have hBI := hadd BI
  have hq : 0 ≤ (q : ℝ≥0∞) := by exact_mod_cast (NNReal.coe_nonneg q)
  have hBI_le_AI : μ BI ≤ μ AI :=
    μ.mono _ _ (by rintro x ⟨hxB, hxU⟩; exact ⟨hBA hxB, hxU⟩)
  rw [hAI, hBI, tsub_le_iff_right]
  dsimp [dirac]
  rcases em (y ∈ AI.carrier) with hyA | hyA
  · rcases em (y ∈ BI.carrier) with hyB | hyB
    · simp [hyA, hyB, mul_one]
      simpa [add_comm, add_assoc, add_left_comm] using
        (add_tsub_cancel_of_le (add_le_add_right hBI_le_AI (q : ℝ≥0∞))).symm.le
    · simp [hyA, hyB, mul_one, mul_zero, add_zero]
      have hle : μ BI ≤ μ AI + (q : ℝ≥0∞) := hBI_le_AI.trans (le_add_of_nonneg_right hq)
      refine le_trans (le_add_of_nonneg_right hq) (le_of_eq ?_)
      simpa [add_comm] using (add_tsub_cancel_of_le hle).symm
  · rcases em (y ∈ BI.carrier) with hyB | hyB
    · exfalso
      exact hyA ⟨hBA hyB.1, hyB.2⟩
    · simp [hyA, hyB, mul_zero, add_zero]
      rw [add_comm (μ AI - μ BI)]
      exact (add_tsub_cancel_of_le hBI_le_AI).ge

private theorem cellVal_le_atom_add {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} (hfin' : μ' (ScottOpen.univ D) < ⊤) {q : NNReal} {y : D}
    (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U) (V : Finset D) (hfinV : μ (P.A V) < ⊤)
    (U : ScottOpen D) :
    cellVal P μ V hfinV U ≤
      cellVal P μ' V (lt_of_le_of_lt (μ'.mono (P.A V) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin') U := by
  dsimp [cellVal, diffVal]
  exact diffVal_le_atom_add μ μ' (ProfileData.B_sub_A P V) hfinV hadd U

private theorem A_lt_top_of_univ_lt {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ : ContValuation D} (hfin : μ (ScottOpen.univ D) < ⊤) (V : Finset D) :
    μ (P.A V) < ⊤ :=
  lt_of_le_of_lt (μ.mono (P.A V) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin

/-- **Subgoal** (Component 6): profile-mass and cell pushforward updates for `μ' = μ + q δ_y`. -/
theorem atom_add_updates {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {y : D} (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    (∀ V, μ (P.A V) ≤ μ' (P.A V)) ∧
      (∀ V, cellPushReal P hg μ V U ≤ cellPushReal P hg μ' V U) := by
  classical
  have hAfin : ∀ V, μ (P.A V) < ⊤ := fun V => A_lt_top_of_univ_lt P hfin V
  refine ⟨fun V => profile_mass_le_atom_add P hadd V, fun V => ?_⟩
  show cellPushReal P hg μ V U ≤ cellPushReal P hg μ' V U
  by_cases hμfinV : μ (P.A V) < ⊤
  · have hμ'fin : μ' (P.A V) < ⊤ :=
      lt_of_le_of_lt (μ'.mono (P.A V) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin'
    have hcv : ∀ W, cellVal P μ V hμfinV W ≤ cellVal P μ' V hμ'fin W :=
      fun W => cellVal_le_atom_add P hfin' hadd V hμfinV W
    have hpush_le :=
      pushforward.le_apply_of_forall_le (f ∘ f) hg hcv U
    set W := ScottOpen.preimage (f ∘ f) hg U
    have hle' := hcv W
    have hleA := cellVal.le_A P μ' V hμ'fin W
    have hne : cellVal P μ V hμfinV W ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hle'.trans hleA) hμ'fin)
    have hμ'Wne : cellVal P μ' V hμ'fin W ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (cellVal.le_A P μ' V hμ'fin W) hμ'fin)
    dsimp [cellPushReal]
    simp only [hμfinV, hμ'fin, ↓reduceIte]
    exact (ENNReal.toReal_le_toReal hne hμ'Wne).mpr hpush_le
  · dsimp [cellPushReal]
    simp only [hμfinV, ↓reduceIte, not_false_eq_true]
    exact absurd (hAfin V) hμfinV

end GoubaultLarrecq21