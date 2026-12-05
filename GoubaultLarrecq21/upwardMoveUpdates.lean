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

private theorem mem_profile_A_iff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {x y : D} (heq : P.k x = P.k y) (V : Finset D) :
    x ∈ (P.A V).carrier ↔ y ∈ (P.A V).carrier := by
  simp [P.A_def, heq]

private theorem mem_profile_B_iff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {x y : D} (heq : P.k x = P.k y) (V : Finset D) :
    x ∈ (P.B V).carrier ↔ y ∈ (P.B V).carrier := by
  simp [P.B_def, heq]

private theorem mem_AI_of_mem_AI {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {x y : D} (heq : P.k x = P.k y) {V : Finset D} {U : ScottOpen D}
    (hxy : x ≤ y) (hx : x ∈ ScottOpen.inter (P.A V) U) :
    y ∈ ScottOpen.inter (P.A V) U := by
  rcases hx with ⟨hxA, hxU⟩
  exact ⟨(mem_profile_A_iff P heq V).mp hxA, U.isUpper hxy hxU⟩

private theorem dirac_eq_on_profile_A {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {x y : D} (heq : P.k x = P.k y) (V : Finset D) :
    dirac x (P.A V) = dirac y (P.A V) := by
  classical
  simp only [dirac, SetLike.mem_coe, P.A_def, heq]

private theorem profile_mass_eq_of_k_eq {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} (_hxy : x ≤ y) (heq : P.k x = P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (V : Finset D) :
    μ' (P.A V) = μ (P.A V) := by
  have hdirac := congrArg (fun d => (q : ℝ≥0∞) * d) (dirac_eq_on_profile_A P heq V)
  have h := hmove (P.A V)
  have ht : (q : ℝ≥0∞) * dirac x (P.A V) ≠ ⊤ := by
    dsimp [dirac]; split_ifs <;> simp
  calc μ' (P.A V)
      = μ' (P.A V) + (q : ℝ≥0∞) * dirac x (P.A V) - (q : ℝ≥0∞) * dirac x (P.A V) :=
        (ENNReal.add_sub_cancel_right ht).symm
    _ = μ (P.A V) + (q : ℝ≥0∞) * dirac y (P.A V) - (q : ℝ≥0∞) * dirac x (P.A V) := by
        simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x (P.A V)) h
    _ = μ (P.A V) := by
        rw [← hdirac, ENNReal.add_sub_cancel_right ht]

private theorem diffVal_le_upward_k_eq {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} (hxy : x ≤ y) (_heq : P.k x = P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    (V : Finset D) (_hfin : μ (P.A V) < ⊤) (U : ScottOpen D) :
    μ (ScottOpen.inter (P.A V) U) - μ (ScottOpen.inter (P.B V) U) ≤
      μ' (ScottOpen.inter (P.A V) U) - μ' (ScottOpen.inter (P.B V) U) := by
  classical
  set A := P.A V
  set B := P.B V
  set AI := ScottOpen.inter A U
  set BI := ScottOpen.inter B U
  have hBA := ProfileData.B_sub_A P V
  have h₁ := hmove AI
  have h₂ := hmove BI
  have hq : 0 ≤ (q : ℝ≥0∞) := by exact_mod_cast (NNReal.coe_nonneg q)
  have hq_ne : (q : ℝ≥0∞) ≠ ⊤ := ne_of_lt ENNReal.coe_lt_top
  have cancel_q (a : ℝ≥0∞) : a + (q : ℝ≥0∞) - (q : ℝ≥0∞) = a := by
    simpa using ENNReal.add_sub_cancel_right hq_ne
  have hBI_le_AI : μ BI ≤ μ AI :=
    μ.mono _ _ (by rintro z ⟨hzB, hzU⟩; exact ⟨hBA hzB, hzU⟩)
  have hqxAI : (q : ℝ≥0∞) * dirac x AI ≠ ⊤ := by dsimp [dirac]; split_ifs <;> simp
  have hqxBI : (q : ℝ≥0∞) * dirac x BI ≠ ⊤ := by dsimp [dirac]; split_ifs <;> simp
  have hμ'AI : μ' AI = μ AI + (q : ℝ≥0∞) * dirac y AI - (q : ℝ≥0∞) * dirac x AI := by
    calc μ' AI
        = μ' AI + (q : ℝ≥0∞) * dirac x AI - (q : ℝ≥0∞) * dirac x AI :=
          (ENNReal.add_sub_cancel_right hqxAI).symm
      _ = μ AI + (q : ℝ≥0∞) * dirac y AI - (q : ℝ≥0∞) * dirac x AI := by
          simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x AI) h₁
  have hμ'BI : μ' BI = μ BI + (q : ℝ≥0∞) * dirac y BI - (q : ℝ≥0∞) * dirac x BI := by
    calc μ' BI
        = μ' BI + (q : ℝ≥0∞) * dirac x BI - (q : ℝ≥0∞) * dirac x BI :=
          (ENNReal.add_sub_cancel_right hqxBI).symm
      _ = μ BI + (q : ℝ≥0∞) * dirac y BI - (q : ℝ≥0∞) * dirac x BI := by
          simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x BI) h₂
  rw [hμ'AI, hμ'BI, tsub_le_iff_right]
  dsimp [dirac]
  rcases em (y ∈ AI.carrier) with hyA | hyA
  · rcases em (y ∈ BI.carrier) with hyB | hyB
    · rcases em (x ∈ AI.carrier) with hxA | hxA
      · rcases em (x ∈ BI.carrier) with hxB | hxB
        · simp [hyA, hyB, hxA, hxB, mul_one, cancel_q, add_assoc, add_comm, add_left_comm]
          exact (add_tsub_cancel_of_le hBI_le_AI).ge
        · obtain ⟨hyB', hyU⟩ := hyB
          obtain ⟨_, hxU⟩ := hxA
          exact absurd ⟨(mem_profile_B_iff P _heq V).mpr hyB', hxU⟩ hxB
      · rcases em (x ∈ BI.carrier) with hxB | hxB
        · exfalso
          rcases hxB with ⟨hxB', hxU⟩
          exact hxA ⟨hBA hxB', hxU⟩
        · simp [hyA, hyB, hxA, hxB, mul_one, mul_zero, cancel_q, add_zero]
          simpa [add_comm, add_assoc, add_left_comm] using
            (add_tsub_cancel_of_le (add_le_add_right hBI_le_AI (q : ℝ≥0∞))).symm.le
    · rcases em (x ∈ AI.carrier) with hxA | hxA
      · rcases em (x ∈ BI.carrier) with hxB | hxB
        · exfalso
          rcases hxA with ⟨_, _⟩
          rcases hxB with ⟨hxB', _⟩
          obtain ⟨_, hyU⟩ := hyA
          have hyBmem : y ∈ BI.carrier := ⟨(mem_profile_B_iff P _heq V).mp hxB', hyU⟩
          exact hyB hyBmem
        · simp [hyA, hyB, hxA, hxB, mul_one, mul_zero, add_zero, cancel_q]
          rw [tsub_add_cancel_of_le hBI_le_AI]
      · rcases em (x ∈ BI.carrier) with hxB | hxB
        · simp [hyA, hyB, hxA, hxB, mul_one, mul_zero, add_zero, cancel_q]
          have hle : μ BI ≤ μ AI + (q : ℝ≥0∞) := hBI_le_AI.trans (le_add_of_nonneg_right hq)
          have hcb : μ BI - (q : ℝ≥0∞) ≤ μ AI + (q : ℝ≥0∞) :=
            le_trans (tsub_le_self (a := μ BI) (b := q)) hle
          refine le_trans (le_add_of_nonneg_right hq) ?_
          calc μ AI + (q : ℝ≥0∞)
              ≤ (μ AI + (q : ℝ≥0∞) - (μ BI - (q : ℝ≥0∞))) + (μ BI - (q : ℝ≥0∞)) := by
                simpa [add_comm] using (add_tsub_cancel_of_le hcb).symm.le
            _ ≤ (μ AI + (q : ℝ≥0∞) - (μ BI - (q : ℝ≥0∞))) + μ BI := by
                simpa [add_comm] using
                  add_le_add_right (tsub_le_self (a := μ BI) (b := q))
                    (μ AI + (q : ℝ≥0∞) - (μ BI - (q : ℝ≥0∞)))
        · simp [hyA, hyB, hxA, hxB, mul_zero, add_zero, cancel_q]
          have hle : μ BI ≤ μ AI + (q : ℝ≥0∞) := hBI_le_AI.trans (le_add_of_nonneg_right hq)
          refine le_trans (le_add_of_nonneg_right hq) ?_
          simpa [add_comm] using (add_tsub_cancel_of_le hle).symm.le
  · rcases em (y ∈ BI.carrier) with hyB | hyB
    · exfalso
      rcases hyB with ⟨hyB', hyU⟩
      exact hyA ⟨hBA hyB', hyU⟩
    · rcases em (x ∈ AI.carrier) with hxA | hxA
      · exfalso
        exact hyA (mem_AI_of_mem_AI P _heq hxy hxA)
      · rcases em (x ∈ BI.carrier) with hxB | hxB
        · simp [hyA, hyB, hxA, hxB, mul_zero, cancel_q, add_zero]
          have h₁ : μ AI ≤ (μ BI - (q : ℝ≥0∞)) + (μ AI - (μ BI - (q : ℝ≥0∞))) :=
            le_add_tsub (a := μ AI) (b := μ BI - (q : ℝ≥0∞))
          have h₂ :
              (μ BI - (q : ℝ≥0∞)) + (μ AI - (μ BI - (q : ℝ≥0∞))) ≤
                μ BI + (μ AI - (μ BI - (q : ℝ≥0∞))) := by
            simpa [add_comm] using
              add_le_add_right (tsub_le_self (a := μ BI) (b := q)) (μ AI - (μ BI - (q : ℝ≥0∞)))
          simpa [add_comm] using h₁.trans h₂
        · simp [hyA, hyB, hxA, hxB, mul_zero, cancel_q, add_zero]
          simpa [add_comm] using (add_tsub_cancel_of_le hBI_le_AI).ge

private theorem cellVal_le_upward_k_eq {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} (hxy : x ≤ y) (heq : P.k x = P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    (V : Finset D) (hfin' : μ' (ScottOpen.univ D) < ⊤) (hfin : μ (P.A V) < ⊤) (U : ScottOpen D) :
    cellVal P μ V hfin U ≤
      cellVal P μ' V (lt_of_le_of_lt (μ'.mono (P.A V) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin') U := by
  dsimp [cellVal, diffVal]
  have hfinA : μ (P.A V) < ⊤ := hfin
  exact diffVal_le_upward_k_eq P hxy heq hmove V hfinA U

private theorem A_lt_top_of_univ_lt {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ : ContValuation D} (hfin : μ (ScottOpen.univ D) < ⊤) (V : Finset D) :
    μ (P.A V) < ⊤ :=
  lt_of_le_of_lt (μ.mono (P.A V) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin

/-- **Subgoal** (Component 6): profile-mass and cell updates when `k x = k y` and `μ' + q δ_x = μ + q δ_y`. -/
theorem upward_move_updates_eq {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x = P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    (∀ V, μ' (P.A V) = μ (P.A V)) ∧
      (∀ V, cellPushReal P hg μ V U ≤ cellPushReal P hg μ' V U) := by
  classical
  refine ⟨fun V => profile_mass_eq_of_k_eq P hxy hST hmove V, fun V => ?_⟩
  by_cases hμfinV : μ (P.A V) < ⊤
  · have hr_eq := profile_mass_eq_of_k_eq P hxy hST hmove V
    have hμ'finV : μ' (P.A V) < ⊤ := hr_eq ▸ hμfinV
    have hcv := fun W => cellVal_le_upward_k_eq P hxy hST hmove V hfin' hμfinV W
    have hpush_le :=
      pushforward.le_apply_of_forall_le (f ∘ f) hg hcv U
    set W := ScottOpen.preimage (f ∘ f) hg U
    have hle' := hcv W
    have hleA := cellVal.le_A P μ' V hμ'finV W
    have hne : cellVal P μ V hμfinV W ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hle'.trans hleA) hμ'finV)
    have hμ'Wne : cellVal P μ' V hμ'finV W ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (cellVal.le_A P μ' V hμ'finV W) hμ'finV)
    dsimp [cellPushReal]
    simp only [hμfinV, hμ'finV, hr_eq, ↓reduceIte]
    exact (ENNReal.toReal_le_toReal hne hμ'Wne).mpr hpush_le
  · dsimp [cellPushReal]
    simp only [hμfinV, ↓reduceIte]
    exact absurd (A_lt_top_of_univ_lt P hfin V) hμfinV

/-- **Subgoal** (Component 6): profile-mass and cell updates when `k x ⊂ k y` and `μ' + q δ_x = μ + q δ_y`. -/
theorem upward_move_updates_ssubset {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    let S := P.k x
    let T := P.k y
    (∀ V, μ (P.A V) ≤ μ' (P.A V)) ∧
      μ' (P.A S) = μ (P.A S) ∧
      (μ' (P.A T)).toReal = (μ (P.A T)).toReal + (q : ℝ) ∧
      (μ (P.A T)).toReal + (q : ℝ) ≤ (μ (P.A S)).toReal ∧
      (∀ V, V ≠ S → V ≠ T → cellPushReal P hg μ' V U = cellPushReal P hg μ V U) ∧
      cellPushReal P hg μ S U = cellPushReal P hg μ' S U + (q : ℝ) * indReal (f (f x)) U ∧
      cellPushReal P hg μ' T U = cellPushReal P hg μ T U + (q : ℝ) * indReal (f (f y)) U := sorry

end GoubaultLarrecq21