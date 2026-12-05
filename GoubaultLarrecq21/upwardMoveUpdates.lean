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
public import GoubaultLarrecq21.ennrealEqAddTsubOfAddEq
public import GoubaultLarrecq21.indReal
public import GoubaultLarrecq21.anchor
public import GoubaultLarrecq21.profileRep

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

private theorem profile_mass_move {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D}
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (V : Finset D) :
    μ' (P.A V) =
      μ (P.A V) + (q : ℝ≥0∞) * dirac y (P.A V) - (q : ℝ≥0∞) * dirac x (P.A V) := by
  have h := hmove (P.A V)
  have ht : (q : ℝ≥0∞) * dirac x (P.A V) ≠ ⊤ := by
    dsimp [dirac]; split_ifs <;> simp
  calc μ' (P.A V)
      = μ' (P.A V) + (q : ℝ≥0∞) * dirac x (P.A V) - (q : ℝ≥0∞) * dirac x (P.A V) :=
        (ENNReal.add_sub_cancel_right ht).symm
    _ = μ (P.A V) + (q : ℝ≥0∞) * dirac y (P.A V) - (q : ℝ≥0∞) * dirac x (P.A V) := by
        simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x (P.A V)) h

private theorem mem_A_x_iff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) {x : D} {S : Finset D}
    (hS : S = P.k x) (V : Finset D) : x ∈ (P.A V).carrier ↔ V ⊆ S := by
  simp [P.A_def, hS]

private theorem mem_A_y_iff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) {y : D} {T : Finset D}
    (hT : T = P.k y) (V : Finset D) : y ∈ (P.A V).carrier ↔ V ⊆ T := by
  simp [P.A_def, hT]

private theorem mem_A_y_of_mem_A_x {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {x y : D} {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T) {V : Finset D}
    (hxV : x ∈ (P.A V).carrier) : y ∈ (P.A V).carrier := by
  rw [mem_A_x_iff P hS] at hxV
  rw [mem_A_y_iff P hT]
  exact hxV.trans hST.le

private theorem dirac_x_le_dirac_y_on_A {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {q : NNReal} {x y : D} {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T)
    (V : Finset D) :
    (q : ℝ≥0∞) * dirac x (P.A V) ≤ (q : ℝ≥0∞) * dirac y (P.A V) := by
  classical
  by_cases hxV : x ∈ (P.A V).carrier <;> by_cases hyV : y ∈ (P.A V).carrier <;>
    dsimp [dirac] <;> simp [hxV, hyV, mul_one, mul_zero] <;> try exact le_rfl
  · exact (hyV (mem_A_y_of_mem_A_x P hS hT hST hxV)).elim

private theorem profile_mass_le_move {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y)
    (hST : S ⊂ T)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (V : Finset D) :
    μ (P.A V) ≤ μ' (P.A V) := by
  have hdir := dirac_x_le_dirac_y_on_A (P := P) (q := q) (x := x) (y := y) (S := S) (T := T) hS hT hST V
  have hqe : (q : ℝ≥0∞) * dirac y (P.A V) ≠ ⊤ := by
    dsimp [dirac]; split_ifs <;> simp
  have hqx : (q : ℝ≥0∞) * dirac x (P.A V) ≠ ⊤ := by
    dsimp [dirac]; split_ifs <;> simp
  have hle : μ (P.A V) + (q : ℝ≥0∞) * dirac x (P.A V) ≤
      μ' (P.A V) + (q : ℝ≥0∞) * dirac x (P.A V) := by
    calc μ (P.A V) + (q : ℝ≥0∞) * dirac x (P.A V)
        ≤ μ (P.A V) + (q : ℝ≥0∞) * dirac y (P.A V) := by
          simpa [add_comm] using add_le_add_left hdir (μ (P.A V))
      _ = μ' (P.A V) + (q : ℝ≥0∞) * dirac x (P.A V) := by
          simpa [add_comm] using (hmove (P.A V)).symm
  exact (ENNReal.add_le_add_iff_right hqx).mp hle

private theorem A_sub_A_of_subset {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {V W : Finset D} (hVW : V ⊆ W) : (P.A W).carrier ⊆ (P.A V).carrier := by
  intro z hz
  exact (P.A_def W z).mp hz |> hVW.trans |> (P.A_def V z).mpr

private theorem profile_mass_antitone {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) {V W : Finset D} (hVW : V ⊆ W) : μ (P.A W) ≤ μ (P.A V) :=
  μ.mono _ _ (A_sub_A_of_subset P hVW)

private theorem mem_B_y_iff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) {y : D} {T : Finset D}
    (hT : T = P.k y) (V : Finset D) : y ∈ (P.B V).carrier ↔ V ⊂ T := by
  simp [P.B_def, hT]

private theorem mem_B_x_iff {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) {x : D} {S : Finset D}
    (hS : S = P.k x) (V : Finset D) : x ∈ (P.B V).carrier ↔ V ⊂ S := by
  simp [P.B_def, hS]

private theorem ENNReal_add_cancel_sandwich (a b c : ℝ≥0∞) (hc : c ≠ ⊤) :
    a + c - (b + c) = a - b := by
  rw [add_comm a c, add_comm b c]
  exact ENNReal.add_sub_add_eq_sub_left hc

private theorem ENNReal_sub_cancel_sandwich (a b c : ℝ≥0∞) (hc : c ≠ ⊤) (hca : c ≤ a) (hcb : c ≤ b) :
    (a - c) - (b - c) = a - b := by
  rw [← ENNReal_add_cancel_sandwich (a - c) (b - c) c hc, tsub_add_cancel_of_le hca,
    tsub_add_cancel_of_le hcb]

private theorem ENNReal_dirac_mass_sub_cancel (a b q : ℝ≥0∞) (hq : q ≠ ⊤) (hqA : q ≤ a) (hqB : q ≤ b) :
    a - q - (b - q) = a - b :=
  ENNReal_sub_cancel_sandwich a b q hq hqA hqB

private theorem le_mass_of_move_eq {D : Type*} [Dcpo D] {μ μ' : ContValuation D} {q : NNReal} {U : ScottOpen D}
    {xq yq : ℝ≥0∞} (hmove : μ' U + xq = μ U + yq) (hxq : xq = (q : ℝ≥0∞)) (hyq : yq = 0) :
    (q : ℝ≥0∞) ≤ μ U := by
  have hμ : μ' U + (q : ℝ≥0∞) = μ U := by simpa [hxq, hyq, add_zero] using hmove
  simpa [← hμ] using le_self_add

private theorem ENNReal_add_tsub_eq_tsub_add (a b c : ℝ≥0∞) (hb : b ≠ ⊤) (hba : b ≤ a) :
    a + c - b = a - b + c :=
  (ENNReal.sub_add_eq_add_sub hba hb).symm

private theorem ENNReal_tsub_eq_tsub_add_tsub (a b c : ℝ≥0∞) (hb : b ≠ ⊤) (hle : b + c ≤ a) :
    a - b = (a - (b + c)) + c := by
  have hbd : b ≤ b + c := le_self_add
  calc a - b
      = (a - (b + c)) + ((b + c) - b) := (tsub_add_tsub_cancel hle hbd).symm
    _ = (a - (b + c)) + c := by
        congr 1
        have h := add_tsub_cancel_of_le (show b ≤ b + c from le_self_add)
        exact (ENNReal.add_right_inj hb).mp (by simpa [add_comm] using h)

private theorem ENNReal_add_le_of_le_sub {a b c : ℝ≥0∞} (hc : c ≠ ⊤) (hca : c ≤ a) (h : b ≤ a - c) :
    b + c ≤ a :=
  (ENNReal.le_sub_iff_add_le_right (a := b) (b := a) (c := c) hc hca).mp h

private theorem ENNReal_add_right_tsub (a b c : ℝ≥0∞) (hc : c ≠ ⊤) (hcb : c ≤ b) :
    a + b - c = a + (b - c) := by
  have h : a + (b - c) + c = a + b := by
    calc a + (b - c) + c = a + ((b - c) + c) := by rw [add_assoc]
      _ = a + b := by rw [tsub_add_cancel_of_le hcb]
  exact (ENNReal.eq_sub_of_add_eq hc h).symm

private theorem ENNReal_tsub_rearrange_add (a b c : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    a - (b + c) = a - c - b := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  norm_cast
  exact tsub_add_eq_tsub_tsub_swap a b c

private theorem ENNReal_tsub_cancel_add_right (a b c : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hca : c ≤ a) (h : b ≤ a - c) :
    a - b = a - c - b + c := by
  have hle : b + c ≤ a := ENNReal_add_le_of_le_sub hc hca h
  calc a - b
      = (a - (b + c)) + c := ENNReal_tsub_eq_tsub_add_tsub a b c hb hle
    _ = (a - c - b) + c := by
        congr 1
        exact ENNReal_tsub_rearrange_add a b c ha hb hc

private theorem ENNReal_tsub_unpack (a b q : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hq : q ≠ ⊤) (hqA : q ≤ a)
    (hqB : q ≤ b) (hle : b ≤ a - q) :
    a - q - (b - q) = a - q - b + q := by
  rw [← ENNReal_tsub_cancel_add_right a b q ha hb hq hqA hle]
  exact ENNReal_dirac_mass_sub_cancel a b q hq hqA hqB

private theorem mem_inter_carrier_iff {D : Type*} [Dcpo D] (A W : ScottOpen D) (z : D) :
    z ∈ (ScottOpen.inter A W).carrier ↔ z ∈ A.carrier ∧ z ∈ W.carrier := by
  simp [ScottOpen.inter, Set.mem_inter_iff]

private theorem not_mem_inter_of_not_mem_left {D : Type*} [Dcpo D] (B W : ScottOpen D) {z : D}
    (hz : z ∉ B.carrier) : z ∉ (ScottOpen.inter B W).carrier :=
  fun h => hz ((mem_inter_carrier_iff B W z).1 h).1

private theorem interBI_subset_interAI {D : Type*} [Dcpo D] (B A W : ScottOpen D)
    (hBA : B.carrier ⊆ A.carrier) :
    (ScottOpen.inter B W).carrier ⊆ (ScottOpen.inter A W).carrier :=
  Set.inter_subset_inter_left _ hBA

private theorem mem_A_neutral_dirac_balance {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {q : NNReal} {x y : D} {S T V : Finset D} (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T)
    (hVneS : V ≠ S) (hVneT : V ≠ T) (U : ScottOpen D) :
    (q : ℝ≥0∞) * dirac y (ScottOpen.inter (P.A V) U) - (q : ℝ≥0∞) * dirac x (ScottOpen.inter (P.A V) U) =
      (q : ℝ≥0∞) * dirac y (ScottOpen.inter (P.B V) U) -
        (q : ℝ≥0∞) * dirac x (ScottOpen.inter (P.B V) U) := by
  classical
  set A := P.A V
  set B := P.B V
  set AI := ScottOpen.inter A U
  set BI := ScottOpen.inter B U
  have hsubT : S ⊆ T := hST.le
  have hV_ssub_S : V ⊂ S ↔ V ⊆ S ∧ V ≠ S := Finset.ssubset_iff_subset_ne
  have hV_ssub_T : V ⊂ T ↔ V ⊆ T ∧ V ≠ T := Finset.ssubset_iff_subset_ne
  dsimp [dirac]
  rcases em (V ⊆ S) with hVleS | hVnleS
  · have hVltS : V ⊂ S := (hV_ssub_S).mpr ⟨hVleS, hVneS⟩
    have hVltT : V ⊂ T := hVltS.trans hST
    have hxA : x ∈ A.carrier := (mem_A_x_iff P hS V).mpr hVleS
    have hyA : y ∈ A.carrier := (mem_A_y_iff P hT V).mpr (hVleS.trans hsubT)
    have hxB : x ∈ B.carrier := (mem_B_x_iff P hS V).mpr hVltS
    have hyB : y ∈ B.carrier := (mem_B_y_iff P hT V).mpr hVltT
    simp [AI, BI, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
      mul_one, mul_zero, tsub_self]
  · rcases em (V ⊆ T) with hVleT | hVnleT
    · have hxA : x ∉ A.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp h)
      have hyA : y ∈ A.carrier := (mem_A_y_iff P hT V).mpr hVleT
      have hxB : x ∉ B.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp (ProfileData.B_sub_A P V h))
      have hVltT : V ⊂ T := (hV_ssub_T).mpr ⟨hVleT, hVneT⟩
      have hyB : y ∈ B.carrier := (mem_B_y_iff P hT V).mpr hVltT
      simp [AI, BI, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
        mul_one, mul_zero, tsub_self]
    · have hxA : x ∉ A.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp h)
      have hyA : y ∉ A.carrier := fun h => hVnleT ((mem_A_y_iff P hT V).mp h)
      have hxB : x ∉ B.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp (ProfileData.B_sub_A P V h))
      have hyB : y ∉ B.carrier := fun h => hVnleT ((mem_A_y_iff P hT V).mp (ProfileData.B_sub_A P V h))
      simp [AI, BI, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
        mul_zero, tsub_self]

private theorem diffVal_eq_upward_neutral {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} {S T V : Finset D}
    (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T) (hVneS : V ≠ S) (hVneT : V ≠ T)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) (U : ScottOpen D) :
    μ (ScottOpen.inter (P.A V) U) - μ (ScottOpen.inter (P.B V) U) =
      μ' (ScottOpen.inter (P.A V) U) - μ' (ScottOpen.inter (P.B V) U) := by
  classical
  set AI := ScottOpen.inter (P.A V) U
  set BI := ScottOpen.inter (P.B V) U
  have h₁ := hmove AI
  have h₂ := hmove BI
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
  have hEq : μ' AI - μ' BI = μ AI - μ BI := by
    rw [hμ'AI, hμ'BI]
    dsimp [AI, BI, dirac]
    set A := P.A V
    set B := P.B V
    have hsubT : S ⊆ T := hST.le
    have hV_ssub_S : V ⊂ S ↔ V ⊆ S ∧ V ≠ S := Finset.ssubset_iff_subset_ne
    have hV_ssub_T : V ⊂ T ↔ V ⊆ T ∧ V ≠ T := Finset.ssubset_iff_subset_ne
    have hq_coe : (q : ℝ≥0∞) ≠ ⊤ := ne_of_lt ENNReal.coe_lt_top
    rcases em (V ⊆ S) with hVleS | hVnleS
    · have hVltS : V ⊂ S := (hV_ssub_S).mpr ⟨hVleS, hVneS⟩
      have hVltT : V ⊂ T := hVltS.trans hST
      have hxA : x ∈ A.carrier := (mem_A_x_iff P hS V).mpr hVleS
      have hyA : y ∈ A.carrier := (mem_A_y_iff P hT V).mpr (hVleS.trans hsubT)
      have hxB : x ∈ B.carrier := (mem_B_x_iff P hS V).mpr hVltS
      have hyB : y ∈ B.carrier := (mem_B_y_iff P hT V).mpr hVltT
      rcases em (x ∈ U.carrier) with hxU | hxU <;> rcases em (y ∈ U.carrier) with hyU | hyU
      · simp [hxU, hyU, A, B, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
          mul_one, mul_zero, tsub_self, ENNReal.add_sub_cancel_right hq_coe,
          ENNReal.add_sub_add_eq_sub_right hq_coe]
      · have hxAI := (mem_inter_carrier_iff A U x).2 ⟨hxA, hxU⟩
        have hyAI : y ∉ AI.carrier := fun h => hyU ((mem_inter_carrier_iff A U y).1 h).2
        have hxBI := (mem_inter_carrier_iff B U x).2 ⟨hxB, hxU⟩
        have hyBI : y ∉ BI.carrier := fun h => hyU ((mem_inter_carrier_iff B U y).1 h).2
        have hxqAI : (q : ℝ≥0∞) * dirac x AI = (q : ℝ≥0∞) := by
          dsimp [dirac]; split_ifs <;> simp [mul_one, mul_zero, hxAI]
        have hyqAI : (q : ℝ≥0∞) * dirac y AI = 0 := by
          dsimp [dirac]; split_ifs <;> simp [mul_one, mul_zero, hyAI]
        have hxqBI : (q : ℝ≥0∞) * dirac x BI = (q : ℝ≥0∞) := by
          dsimp [dirac]; split_ifs <;> simp [mul_one, mul_zero, hxBI]
        have hyqBI : (q : ℝ≥0∞) * dirac y BI = 0 := by
          dsimp [dirac]; split_ifs <;> simp [mul_one, mul_zero, hyBI]
        have hqA := le_mass_of_move_eq (μ := μ) (μ' := μ') (U := AI) (hmove AI) hxqAI hyqAI
        have hqB := le_mass_of_move_eq (μ := μ) (μ' := μ') (U := BI) (hmove BI) hxqBI hyqBI
        have hcancel := ENNReal_dirac_mass_sub_cancel (μ AI) (μ BI) (q : ℝ≥0∞) hq_coe hqA hqB
        calc (μ AI + (q : ℝ≥0∞) * dirac y AI - (q : ℝ≥0∞) * dirac x AI) -
              (μ BI + (q : ℝ≥0∞) * dirac y BI - (q : ℝ≥0∞) * dirac x BI)
            = (μ AI + 0 - (q : ℝ≥0∞)) - (μ BI + 0 - (q : ℝ≥0∞)) := by
                simp [hxqAI, hyqAI, hxqBI, hyqBI, tsub_zero, add_zero, zero_add]
          _ = μ AI - (q : ℝ≥0∞) - (μ BI - (q : ℝ≥0∞)) := by simp [add_zero]
          _ = μ AI - μ BI := hcancel
      · simp [hxU, hyU, A, B, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
          mul_one, mul_zero]
        rw [ENNReal.add_sub_add_eq_sub_right hq_coe]
      · simp [hxU, hyU, A, B, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
          mul_zero, tsub_self]
    · rcases em (V ⊆ T) with hVleT | hVnleT
      · have hxA : x ∉ A.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp h)
        have hyA : y ∈ A.carrier := (mem_A_y_iff P hT V).mpr hVleT
        have hxB : x ∉ B.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp (ProfileData.B_sub_A P V h))
        have hVltT : V ⊂ T := (hV_ssub_T).mpr ⟨hVleT, hVneT⟩
        have hyB : y ∈ B.carrier := (mem_B_y_iff P hT V).mpr hVltT
        rcases em (x ∈ U.carrier) with hxU | hxU <;> rcases em (y ∈ U.carrier) with hyU | hyU
        · simp [hxU, hyU, A, B, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
            mul_one, mul_zero, tsub_self, ENNReal.add_sub_cancel_right hq_coe,
            ENNReal.add_sub_add_eq_sub_right hq_coe]
        · have hxAI : x ∉ AI.carrier := fun h => hxA ((mem_inter_carrier_iff A U x).1 h).1
          have hyAI : y ∉ AI.carrier := fun h => hyU ((mem_inter_carrier_iff A U y).1 h).2
          have hxBI : x ∉ BI.carrier := fun h => hxB ((mem_inter_carrier_iff B U x).1 h).1
          have hyBI : y ∉ BI.carrier := fun h => hyU ((mem_inter_carrier_iff B U y).1 h).2
          simp [hxAI, hyAI, hxBI, hyBI, hxU, hyU, hxA, hyA, hxB, hyB, dirac, ScottOpen.inter,
            Set.mem_inter_iff, tsub_zero, add_zero, zero_add, zero_mul, mul_zero]
        · have hyAI := (mem_inter_carrier_iff A U y).2 ⟨hyA, hyU⟩
          have hxAI : x ∉ AI.carrier := fun h => hxA ((mem_inter_carrier_iff A U x).1 h).1
          have hyBI := (mem_inter_carrier_iff B U y).2 ⟨hyB, hyU⟩
          have hxBI : x ∉ BI.carrier := fun h => hxB ((mem_inter_carrier_iff B U x).1 h).1
          simp [hxAI, hyAI, hxBI, hyBI, hxU, hyU, hyA, hyB, dirac, ScottOpen.inter, Set.mem_inter_iff,
            mul_one, mul_zero, tsub_zero, add_zero, zero_add]
          rw [ENNReal.add_sub_add_eq_sub_right hq_coe]
        · simp [hxU, hyU, A, B, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
            mul_zero, tsub_self]
      · have hxA : x ∉ A.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp h)
        have hyA : y ∉ A.carrier := fun h => hVnleT ((mem_A_y_iff P hT V).mp h)
        have hxB : x ∉ B.carrier := fun h => hVnleS ((mem_A_x_iff P hS V).mp (ProfileData.B_sub_A P V h))
        have hyB : y ∉ B.carrier := fun h => hVnleT ((mem_A_y_iff P hT V).mp (ProfileData.B_sub_A P V h))
        rcases em (x ∈ U.carrier) with hxU | hxU <;> rcases em (y ∈ U.carrier) with hyU | hyU <;>
          simp [hxU, hyU, A, B, hxA, hyA, hxB, hyB, ScottOpen.inter, Set.mem_inter_iff, SetLike.mem_coe,
            mul_zero, tsub_self]
  exact hEq.symm

private theorem cellPushReal_eq_of_diffVal_eq {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D} {V : Finset D}
    (hμfin : μ (P.A V) < ⊤) (hμ'fin : μ' (P.A V) < ⊤)
    (hdiff : ∀ W : ScottOpen D, cellVal P μ V hμfin W = cellVal P μ' V hμ'fin W)
    (U : ScottOpen D) :
    cellPushReal P hg μ V U = cellPushReal P hg μ' V U := by
  classical
  have hcv : ∀ W, cellVal P μ V hμfin W = cellVal P μ' V hμ'fin W := hdiff
  have hpush := pushforward.apply_eq_of_forall_eq (f ∘ f) hg hcv U
  dsimp [cellPushReal, cellVal, diffVal]
  simp only [hμfin, hμ'fin, ↓reduceIte]
  exact congrArg ENNReal.toReal hpush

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
    have hcv := fun W =>
      cellVal_le_upward_k_eq P hxy hST hmove V hfin' hμfinV W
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

private theorem x_not_mem_B_S {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) {x : D} {S : Finset D}
    (hS : S = P.k x) : x ∉ (P.B S).carrier := by
  intro h
  simpa [mem_B_x_iff, hS] using h

private theorem y_mem_B_S {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) {x y : D} {S T : Finset D}
    (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T) : y ∈ (P.B S).carrier :=
  (mem_B_y_iff P hT S).mpr hST

private theorem y_mem_preimage_iff {D : Type*} [Dcpo D] {f : D → D} (hg : ScottContinuous (f ∘ f))
    {y : D} (U : ScottOpen D) (W : ScottOpen D) (hW : W = ScottOpen.preimage (f ∘ f) hg U) :
    y ∈ W.carrier ↔ f (f y) ∈ U.carrier := by
  subst hW
  simp [ScottOpen.preimage, Set.mem_preimage]

private theorem hT_mem_U_of_ffy_mem_U {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {y : D} {T : Finset D} (hT : T = P.k y) (U : ScottOpen D) (hyU : f (f y) ∈ U.carrier) :
    P.h T (hT ▸ P.mem_R y) ∈ U.carrier :=
  U.isUpper (P.cell_dom T (hT ▸ P.mem_R y) y hT.symm) hyU

private theorem ffx_le_ffy {D : Type*} [Dcpo D] {f : D → D}
    (hg : ScottContinuous (f ∘ f)) {x y : D} (hxy : x ≤ y) :
    (f ∘ f) x ≤ (f ∘ f) y :=
  hg.1 hxy

/-- **Subgoal** (upward moves): `g(y) ≤ g(x)` on strict profile growth (upper-set transport). -/
private theorem ffy_le_ffx_of_ssubset {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {x y : D} {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T) :
    (f ∘ f) y ≤ (f ∘ f) x := by
  have hSR : S ∈ P.R := hS ▸ P.mem_R x
  have hTR : T ∈ P.R := hT ▸ P.mem_R y
  exact le_trans (P.cell_dom T hTR y hT.symm)
    (le_trans (P.h_ssubset S T hSR hTR hST) (P.ff_ge_h S hSR x hS.symm))

private theorem μ'_profile_lt_of_μ_lt {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D}
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) {V : Finset D}
    (hμfin : μ (P.A V) < ⊤) : μ' (P.A V) < ⊤ := by
  rcases em (y ∈ (P.A V).carrier) with hy | hy
  · rcases em (x ∈ (P.A V).carrier) with hx | hx
    · have ht : (q : ℝ≥0∞) * dirac x (P.A V) ≠ ⊤ := by dsimp [dirac]; simp [hx]
      have hEq : μ' (P.A V) = μ (P.A V) := by
        calc μ' (P.A V) = μ (P.A V) + (q : ℝ≥0∞) * dirac y (P.A V) - (q : ℝ≥0∞) * dirac x (P.A V) :=
            profile_mass_move P hmove V
          _ = μ (P.A V) := by dsimp [dirac]; simp [hy, hx, ENNReal.add_sub_cancel_right ht]
      exact hEq.symm ▸ hμfin
    · have hμ'eq : μ' (P.A V) = μ (P.A V) + (q : ℝ≥0∞) := by
        rw [profile_mass_move P hmove V]; dsimp [dirac]; simp [hy, hx]
      exact hμ'eq ▸ ENNReal.add_lt_top.mpr ⟨hμfin, ENNReal.coe_lt_top⟩
  · rcases em (x ∈ (P.A V).carrier) with hx | hx
    · rw [profile_mass_move P hmove V]
      dsimp [dirac]; simp [hy, hx]
      exact lt_of_le_of_lt tsub_le_self hμfin
    · rw [profile_mass_move P hmove V]
      dsimp [dirac]; simp [hy, hx]
      exact hμfin

private theorem diffVal_eq_upward_at_S {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} (hxy : x ≤ y)
    {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    (_hfin : μ (P.A S) < ⊤) (W : ScottOpen D) :
    μ (ScottOpen.inter (P.A S) W) - μ (ScottOpen.inter (P.B S) W) =
      μ' (ScottOpen.inter (P.A S) W) - μ' (ScottOpen.inter (P.B S) W) +
        (q : ℝ≥0∞) * dirac x W := by
  classical
  set AI := ScottOpen.inter (P.A S) W
  set BI := ScottOpen.inter (P.B S) W
  have hxA : x ∈ (P.A S).carrier := (mem_A_x_iff P hS S).mpr (Finset.Subset.refl S)
  have hyA : y ∈ (P.A S).carrier := mem_A_y_of_mem_A_x P hS hT hST hxA
  have hxB : x ∉ (P.B S).carrier := x_not_mem_B_S P hS
  have hyB : y ∈ (P.B S).carrier := y_mem_B_S P hS hT hST
  have h₁ := hmove AI
  have h₂ := hmove BI
  have hq_ne : (q : ℝ≥0∞) ≠ ⊤ := ne_of_lt ENNReal.coe_lt_top
  have hqxAI : (q : ℝ≥0∞) * dirac x AI ≠ ⊤ := by dsimp [dirac]; split_ifs <;> simp
  have hμ'AI : μ' AI = μ AI + (q : ℝ≥0∞) * dirac y AI - (q : ℝ≥0∞) * dirac x AI := by
    calc μ' AI
        = μ' AI + (q : ℝ≥0∞) * dirac x AI - (q : ℝ≥0∞) * dirac x AI :=
          (ENNReal.add_sub_cancel_right hqxAI).symm
      _ = μ AI + (q : ℝ≥0∞) * dirac y AI - (q : ℝ≥0∞) * dirac x AI := by
          simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x AI) h₁
  have hμ'BI : μ' BI = μ BI + (q : ℝ≥0∞) * dirac y BI - (q : ℝ≥0∞) * dirac x BI := by
    calc μ' BI
        = μ' BI + (q : ℝ≥0∞) * dirac x BI - (q : ℝ≥0∞) * dirac x BI :=
          (ENNReal.add_sub_cancel_right (by dsimp [dirac]; split_ifs <;> simp)).symm
      _ = μ BI + (q : ℝ≥0∞) * dirac y BI - (q : ℝ≥0∞) * dirac x BI := by
          simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x BI) h₂
  have hxBI0 : x ∉ BI.carrier := not_mem_inter_of_not_mem_left (P.B S) W hxB
  have hBI_le_AI : μ BI ≤ μ AI :=
    μ.mono _ _ (interBI_subset_interAI (P.B S) (P.A S) W (ProfileData.B_sub_A P S))
  have hAIfin : μ AI < ⊤ :=
    lt_of_le_of_lt (μ.mono AI (P.A S) Set.inter_subset_left) _hfin
  have hBtop : μ BI ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hBI_le_AI hAIfin)
  rcases em (x ∈ W.carrier) with hxW | hxW
  · have hxAI : x ∈ AI.carrier := (mem_inter_carrier_iff _ _ x).2 ⟨hxA, hxW⟩
    rcases em (y ∈ W.carrier) with hyW | hyW
    · have hyAI : y ∈ AI.carrier := (mem_inter_carrier_iff _ _ y).2 ⟨hyA, hyW⟩
      have hyBI : y ∈ BI.carrier := (mem_inter_carrier_iff _ _ y).2 ⟨hyB, hyW⟩
      have hyqA : (q : ℝ≥0∞) * dirac y AI = q := by dsimp [dirac]; simp [hyAI]
      have hxqA : (q : ℝ≥0∞) * dirac x AI = q := by dsimp [dirac]; simp [hxAI]
      have hyqB : (q : ℝ≥0∞) * dirac y BI = q := by dsimp [dirac]; simp [hyBI]
      have hxqB : (q : ℝ≥0∞) * dirac x BI = 0 := by dsimp [dirac]; simp [hxBI0]
      have hxqW : (q : ℝ≥0∞) * dirac x W = q := by dsimp [dirac]; simp [hxW]
      have hμ'eq : μ' AI - μ' BI = μ AI - (μ BI + (q : ℝ≥0∞)) := by
        calc μ' AI - μ' BI
            = (μ AI + (q : ℝ≥0∞) - (q : ℝ≥0∞)) - (μ BI + (q : ℝ≥0∞)) := by
                rw [hμ'AI, hμ'BI, hyqA, hxqA, hyqB, hxqB, tsub_zero]
          _ = μ AI - (μ BI + (q : ℝ≥0∞)) := by
                rw [ENNReal.add_sub_cancel_right hq_ne]
      have hμBI_add_q_le : μ BI + (q : ℝ≥0∞) ≤ μ AI := by
        simpa [hμ'AI, hμ'BI, hyqA, hxqA, hyqB, hxqB, tsub_zero, tsub_self] using
          μ'.mono BI AI (interBI_subset_interAI (P.B S) (P.A S) W (ProfileData.B_sub_A P S))
      calc μ AI - μ BI
          = (μ AI - (μ BI + (q : ℝ≥0∞))) + (q : ℝ≥0∞) :=
              ENNReal_tsub_eq_tsub_add_tsub (μ AI) (μ BI) (q : ℝ≥0∞) hBtop hμBI_add_q_le
        _ = (μ' AI - μ' BI) + (q : ℝ≥0∞) * dirac x W := by rw [hμ'eq, hxqW]
    · have hyBI : y ∉ BI.carrier := fun h => hyW ((mem_inter_carrier_iff _ _ y).1 h).2
      have hyAI : y ∉ AI.carrier := fun h => hyW ((mem_inter_carrier_iff _ _ y).1 h).2
      have hyqA : (q : ℝ≥0∞) * dirac y AI = 0 := by dsimp [dirac]; simp [hyAI]
      have hxqA : (q : ℝ≥0∞) * dirac x AI = q := by dsimp [dirac]; simp [hxAI]
      have hyqB : (q : ℝ≥0∞) * dirac y BI = 0 := by dsimp [dirac]; simp [hyBI]
      have hxqB : (q : ℝ≥0∞) * dirac x BI = 0 := by dsimp [dirac]; simp [hxBI0]
      have hxqW : (q : ℝ≥0∞) * dirac x W = q := by dsimp [dirac]; simp [hxW]
      have hμ'eq : μ' AI - μ' BI = μ AI - (q : ℝ≥0∞) - μ BI := by
        simp only [hμ'AI, hμ'BI, hyqA, hxqA, hyqB, hxqB, tsub_zero, add_zero, zero_add]
      have hle' : μ BI ≤ μ AI - (q : ℝ≥0∞) := by
        simpa [hμ'AI, hμ'BI, hyqA, hxqA, hyqB, hxqB, tsub_zero, add_zero, zero_add] using
          μ'.mono BI AI (interBI_subset_interAI (P.B S) (P.A S) W (ProfileData.B_sub_A P S))
      have hqA := le_mass_of_move_eq (μ := μ) (μ' := μ') (U := AI) (hmove AI) hxqA hyqA
      calc μ AI - μ BI
          = (μ AI - (q : ℝ≥0∞) - μ BI) + (q : ℝ≥0∞) :=
              ENNReal_tsub_cancel_add_right (μ AI) (μ BI) (q : ℝ≥0∞) hAIfin.ne hBtop hq_ne hqA hle'
        _ = (μ' AI - μ' BI) + (q : ℝ≥0∞) * dirac x W := by rw [hμ'eq, hxqW]
  · have hxnotAI : x ∉ AI.carrier := fun h => hxW ((mem_inter_carrier_iff _ _ x).1 h).2
    rcases em (y ∈ W.carrier) with hyW | hyW
    · have hyAI : y ∈ AI.carrier := (mem_inter_carrier_iff _ _ y).2 ⟨hyA, hyW⟩
      have hyBI : y ∈ BI.carrier := (mem_inter_carrier_iff _ _ y).2 ⟨hyB, hyW⟩
      have hxqA : (q : ℝ≥0∞) * dirac x AI = 0 := by dsimp [dirac]; simp [hxnotAI]
      have hyqA : (q : ℝ≥0∞) * dirac y AI = q := by dsimp [dirac]; simp [hyAI]
      have hyqB : (q : ℝ≥0∞) * dirac y BI = q := by dsimp [dirac]; simp [hyBI]
      have hxqB : (q : ℝ≥0∞) * dirac x BI = 0 := by dsimp [dirac]; simp [hxBI0]
      have hxqW : (q : ℝ≥0∞) * dirac x W = 0 := by dsimp [dirac]; simp [hxW]
      have hμ'eq : μ' AI - μ' BI = μ AI - μ BI := by
        simp only [hμ'AI, hμ'BI, hxqA, hyqA, hyqB, hxqB, tsub_zero, add_zero, zero_add]
        exact ENNReal_add_cancel_sandwich (μ AI) (μ BI) (q : ℝ≥0∞) hq_ne
      rw [← hμ'eq, hxqW, add_zero]
    · have hyBI : y ∉ BI.carrier := fun h => hyW ((mem_inter_carrier_iff _ _ y).1 h).2
      have hyAI : y ∉ AI.carrier := fun h => hyW ((mem_inter_carrier_iff _ _ y).1 h).2
      have hxqA : (q : ℝ≥0∞) * dirac x AI = 0 := by dsimp [dirac]; simp [hxnotAI]
      have hyqA : (q : ℝ≥0∞) * dirac y AI = 0 := by dsimp [dirac]; simp [hyAI]
      have hyqB : (q : ℝ≥0∞) * dirac y BI = 0 := by dsimp [dirac]; simp [hyBI]
      have hxqB : (q : ℝ≥0∞) * dirac x BI = 0 := by dsimp [dirac]; simp [hxBI0]
      have hxqW : (q : ℝ≥0∞) * dirac x W = 0 := by dsimp [dirac]; simp [hxW, hyW]
      have hμ'eq : μ' AI - μ' BI = μ AI - μ BI := by
        simp only [hμ'AI, hμ'BI, hxqA, hyqA, hyqB, hxqB, tsub_zero, add_zero, zero_add, zero_mul]
      rw [← hμ'eq, hxqW, add_zero]

private theorem diffVal_eq_upward_at_T {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} (hxy : x ≤ y)
    {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (hST : S ⊂ T)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    (_hfin : μ (P.A T) < ⊤) (W : ScottOpen D) :
    μ' (ScottOpen.inter (P.A T) W) - μ' (ScottOpen.inter (P.B T) W) =
      μ (ScottOpen.inter (P.A T) W) - μ (ScottOpen.inter (P.B T) W) +
        (q : ℝ≥0∞) * dirac y W := by
  classical
  set AI := ScottOpen.inter (P.A T) W
  set BI := ScottOpen.inter (P.B T) W
  have hxA : x ∉ (P.A T).carrier := by
    intro h
    have hTS : T ⊆ S := (mem_A_x_iff P hS T).mp h
    exact hST.ne (Finset.Subset.antisymm hTS hST.le).symm
  have hyA : y ∈ (P.A T).carrier := (mem_A_y_iff P hT T).mpr (Finset.Subset.refl T)
  have hxB : x ∉ (P.B T).carrier := by
    intro h
    have hTS : T ⊂ S := (mem_B_x_iff P hS T).mp h
    exact hST.ne (Finset.Subset.antisymm hTS.le hST.le).symm
  have hyB : y ∉ (P.B T).carrier := fun h =>
    (Finset.ssubset_iff_subset_ne.mp ((mem_B_y_iff P hT T).mp h)).2 rfl
  have h₁ := hmove AI
  have h₂ := hmove BI
  have hq_ne : (q : ℝ≥0∞) ≠ ⊤ := ne_of_lt ENNReal.coe_lt_top
  have hqxAI : (q : ℝ≥0∞) * dirac x AI ≠ ⊤ := by dsimp [dirac]; split_ifs <;> simp
  have hμ'AI : μ' AI = μ AI + (q : ℝ≥0∞) * dirac y AI - (q : ℝ≥0∞) * dirac x AI := by
    calc μ' AI
        = μ' AI + (q : ℝ≥0∞) * dirac x AI - (q : ℝ≥0∞) * dirac x AI :=
          (ENNReal.add_sub_cancel_right hqxAI).symm
      _ = μ AI + (q : ℝ≥0∞) * dirac y AI - (q : ℝ≥0∞) * dirac x AI := by
          simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x AI) h₁
  have hμ'BI : μ' BI = μ BI + (q : ℝ≥0∞) * dirac y BI - (q : ℝ≥0∞) * dirac x BI := by
    calc μ' BI
        = μ' BI + (q : ℝ≥0∞) * dirac x BI - (q : ℝ≥0∞) * dirac x BI :=
          (ENNReal.add_sub_cancel_right (by dsimp [dirac]; split_ifs <;> simp)).symm
      _ = μ BI + (q : ℝ≥0∞) * dirac y BI - (q : ℝ≥0∞) * dirac x BI := by
          simpa using congrArg (fun z => z - (q : ℝ≥0∞) * dirac x BI) h₂
  have hxBI0 : x ∉ BI.carrier := not_mem_inter_of_not_mem_left (P.B T) W hxB
  have hyBI0 : y ∉ BI.carrier := not_mem_inter_of_not_mem_left (P.B T) W hyB
  have hxnotAI : x ∉ AI.carrier := fun h => hxA ((mem_inter_carrier_iff (P.A T) W x).1 h).1
  have hBI_le_AI : μ BI ≤ μ AI :=
    μ.mono _ _ (interBI_subset_interAI (P.B T) (P.A T) W (ProfileData.B_sub_A P T))
  have hAIfin : μ AI < ⊤ :=
    lt_of_le_of_lt (μ.mono AI (P.A T) Set.inter_subset_left) _hfin
  have hBtop : μ BI ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hBI_le_AI hAIfin)
  rcases em (y ∈ W.carrier) with hyW | hyW
  · have hyAI : y ∈ AI.carrier := (mem_inter_carrier_iff _ _ y).2 ⟨hyA, hyW⟩
    have hxqA : (q : ℝ≥0∞) * dirac x AI = 0 := by dsimp [dirac]; simp [hxnotAI]
    have hyqA : (q : ℝ≥0∞) * dirac y AI = q := by dsimp [dirac]; simp [hyAI]
    have hxqB : (q : ℝ≥0∞) * dirac x BI = 0 := by dsimp [dirac]; simp [hxBI0]
    have hyqB : (q : ℝ≥0∞) * dirac y BI = 0 := by dsimp [dirac]; simp [hyBI0]
    have hyqW : (q : ℝ≥0∞) * dirac y W = q := by dsimp [dirac]; simp [hyW]
    have hμ'eq : μ' AI - μ' BI = μ AI + (q : ℝ≥0∞) - μ BI := by
      simp only [hμ'AI, hμ'BI, hxqA, hyqA, hxqB, hyqB, tsub_zero, add_zero, zero_add]
    calc μ' AI - μ' BI
        = μ AI + (q : ℝ≥0∞) - μ BI := hμ'eq
      _ = μ AI - μ BI + (q : ℝ≥0∞) := ENNReal_add_tsub_eq_tsub_add (μ AI) (μ BI) (q : ℝ≥0∞) hBtop hBI_le_AI
      _ = μ AI - μ BI + (q : ℝ≥0∞) * dirac y W := by rw [hyqW]
  · have hxqA : (q : ℝ≥0∞) * dirac x AI = 0 := by dsimp [dirac]; simp [hxnotAI]
    have hxqB : (q : ℝ≥0∞) * dirac x BI = 0 := by dsimp [dirac]; simp [hxBI0]
    have hyqB : (q : ℝ≥0∞) * dirac y BI = 0 := by dsimp [dirac]; simp [hyBI0]
    have hyqW : (q : ℝ≥0∞) * dirac y W = 0 := by dsimp [dirac]; simp [hyW]
    have hyAI : y ∉ AI.carrier := fun h => hyW ((mem_inter_carrier_iff _ _ y).1 h).2
    have hyqA : (q : ℝ≥0∞) * dirac y AI = 0 := by dsimp [dirac]; simp [hyAI]
    have hμ'eq : μ' AI - μ' BI = μ AI - μ BI := by
      simp only [hμ'AI, hμ'BI, hxqA, hyqA, hxqB, hyqB, tsub_zero, add_zero, zero_add, zero_mul]
    calc μ' AI - μ' BI
        = μ AI - μ BI := hμ'eq
      _ = μ AI - μ BI + (q : ℝ≥0∞) * dirac y W := by rw [hyqW, add_zero]

private theorem profile_mass_add_T {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {μ μ' : ContValuation D} {q : NNReal} {x y : D} {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y)
    (hST : S ⊂ T) (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) :
    μ' (P.A T) = μ (P.A T) + (q : ℝ≥0∞) := by
  have hxT : x ∉ (P.A T).carrier := by
    intro h
    have hTS : T ⊆ S := (mem_A_x_iff P hS T).mp h
    have hEq : T = S := hTS.antisymm hST.le
    exact False.elim (hST.ne hEq.symm)
  have hyT : y ∈ (P.A T).carrier := (mem_A_y_iff P hT T).mpr (Finset.Subset.refl T)
  calc μ' (P.A T)
      = μ (P.A T) + (q : ℝ≥0∞) * dirac y (P.A T) - (q : ℝ≥0∞) * dirac x (P.A T) := profile_mass_move P hmove T
    _ = μ (P.A T) + (q : ℝ≥0∞) := by dsimp [dirac]; simp [hxT, hyT]

private theorem upward_cellPush_neutral {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (_hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (U : ScottOpen D) :
    ∀ V, V ≠ S → V ≠ T → cellPushReal P hg μ' V U = cellPushReal P hg μ V U := by
  intro V hVS hVT
  have hSxT : S ⊂ T := by simpa [hS, hT] using hST
  by_cases hμfin : μ (P.A V) < ⊤
  · have hμ'fin : μ' (P.A V) < ⊤ := μ'_profile_lt_of_μ_lt P hmove hμfin
    exact (cellPushReal_eq_of_diffVal_eq P hg hμfin hμ'fin
      (fun W => diffVal_eq_upward_neutral P hS hT hSxT hVS hVT hmove W) U).symm
  · dsimp [cellPushReal]
    have hμtop : ¬μ (P.A V) < ⊤ := hμfin
    have hle := profile_mass_le_move P hS hT hSxT hmove V
    have hμ'top : ¬μ' (P.A V) < ⊤ := fun h =>
      hμtop (lt_of_le_of_lt hle (A_lt_top_of_univ_lt P hfin' V))
    simp [hμtop, hμ'top]

private theorem upward_cellPush_S {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (_hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (U : ScottOpen D) :
    cellPushReal P hg μ S U = cellPushReal P hg μ' S U + (q : ℝ) * indReal (f (f x)) U := by
  classical
  set Wpre := ScottOpen.preimage (f ∘ f) hg U
  have hSxT : S ⊂ T := by simpa [hS, hT] using hST
  have hμfin : μ (P.A S) < ⊤ := A_lt_top_of_univ_lt P hfin S
  have hμ'Seq : μ' (P.A S) = μ (P.A S) := by
    have hxS : x ∈ (P.A S).carrier := (mem_A_x_iff P hS S).mpr (Finset.Subset.refl S)
    have hyS : y ∈ (P.A S).carrier := mem_A_y_of_mem_A_x P hS hT hSxT hxS
    have hden : (q : ℝ≥0∞) * dirac x (P.A S) = (q : ℝ≥0∞) * dirac y (P.A S) := by
      dsimp [dirac]; simp [hxS, hyS]
    have hty : (q : ℝ≥0∞) * dirac y (P.A S) ≠ ⊤ := by dsimp [dirac]; split_ifs <;> simp
    calc μ' (P.A S)
        = μ (P.A S) + (q : ℝ≥0∞) * dirac y (P.A S) - (q : ℝ≥0∞) * dirac x (P.A S) :=
            profile_mass_move P hmove S
      _ = μ (P.A S) := by rw [hden, ENNReal.add_sub_cancel_right hty]
  have hμ'fin' : μ' (P.A S) < ⊤ := hμ'Seq ▸ hμfin
  let ν := cellVal P μ S hμfin
  let ν' := cellVal P μ' S hμ'fin'
  have hcv W :
      ν W = ν' W + (q : ℝ≥0∞) * dirac x W := by
    dsimp [ν, ν', cellVal, diffVal]
    exact diffVal_eq_upward_at_S P hxy hS hT hSxT hmove hμfin W
  have hpush :
      pushforward (f ∘ f) hg ν U =
        pushforward (f ∘ f) hg ν' U + (q : ℝ≥0∞) * dirac x Wpre := by
    dsimp [pushforward]
    exact hcv Wpre
  have hle := cellVal.le_A P μ S hμfin Wpre
  have hne : pushforward (f ∘ f) hg ν U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle hμfin)
  have hle' := cellVal.le_A P μ' S hμ'fin' Wpre
  have hne' : pushforward (f ∘ f) hg ν' U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle' hμ'fin')
  have hq_ne : (q : ℝ≥0∞) * dirac x Wpre ≠ ⊤ := by dsimp [dirac]; split_ifs <;> simp
  have hxWpre : x ∈ Wpre.carrier ↔ f (f x) ∈ U.carrier := y_mem_preimage_iff hg U Wpre rfl
  dsimp [cellPushReal, pushforward, indReal, ν, ν']
  simp only [hμfin, hμ'fin', hμ'Seq, ↓reduceIte]
  have htoReal :
      ((q : ℝ≥0∞) * dirac x Wpre).toReal = (q : ℝ) * indReal (f (f x)) U := by
    by_cases hxU : f (f x) ∈ U.carrier <;> simp [hxWpre, hxU, dirac, indReal, ENNReal.toReal_mul,
      hq_ne, ENNReal.coe_toNNReal]
  calc (pushforward (f ∘ f) hg ν U).toReal
      = (pushforward (f ∘ f) hg ν' U + (q : ℝ≥0∞) * dirac x Wpre).toReal :=
        congrArg ENNReal.toReal hpush
    _ = (pushforward (f ∘ f) hg ν' U).toReal + ((q : ℝ≥0∞) * dirac x Wpre).toReal :=
        ENNReal.toReal_add hne' hq_ne
    _ = (pushforward (f ∘ f) hg ν' U).toReal + (q : ℝ) * indReal (f (f x)) U :=
        by simpa using htoReal

private theorem upward_cellPush_T {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (_hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y) (hST : P.k x ⊂ P.k y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U)
    {S T : Finset D} (hS : S = P.k x) (hT : T = P.k y) (U : ScottOpen D) :
    cellPushReal P hg μ' T U = cellPushReal P hg μ T U + (q : ℝ) * indReal (f (f y)) U := by
  classical
  set Wpre := ScottOpen.preimage (f ∘ f) hg U
  have hSxT : S ⊂ T := by simpa [hS, hT] using hST
  have hμfin : μ (P.A T) < ⊤ := A_lt_top_of_univ_lt P hfin T
  have hμ'fin : μ' (P.A T) < ⊤ := μ'_profile_lt_of_μ_lt P hmove hμfin
  let ν := cellVal P μ T hμfin
  let ν' := cellVal P μ' T hμ'fin
  have hcv W :
      ν' W = ν W + (q : ℝ≥0∞) * dirac y W := by
    dsimp [ν, ν', cellVal, diffVal]
    exact diffVal_eq_upward_at_T P hxy hS hT hSxT hmove hμfin W
  have hpush :
      pushforward (f ∘ f) hg ν' U =
        pushforward (f ∘ f) hg ν U + (q : ℝ≥0∞) * dirac y Wpre := by
    dsimp [pushforward]
    exact hcv Wpre
  have hle := cellVal.le_A P μ T hμfin Wpre
  have hne : pushforward (f ∘ f) hg ν U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle hμfin)
  have hle' := cellVal.le_A P μ' T hμ'fin Wpre
  have hne' : pushforward (f ∘ f) hg ν' U ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hle' hμ'fin)
  have hq_ne : (q : ℝ≥0∞) * dirac y Wpre ≠ ⊤ := by dsimp [dirac]; split_ifs <;> simp
  have hyW : y ∈ Wpre.carrier ↔ f (f y) ∈ U.carrier := y_mem_preimage_iff hg U Wpre rfl
  dsimp [cellPushReal, pushforward, indReal, ν, ν']
  simp only [hμfin, hμ'fin, ↓reduceIte]
  calc (pushforward (f ∘ f) hg ν' U).toReal
      = (pushforward (f ∘ f) hg ν U + (q : ℝ≥0∞) * dirac y Wpre).toReal := congrArg ENNReal.toReal hpush
    _ = (pushforward (f ∘ f) hg ν U).toReal + ((q : ℝ≥0∞) * dirac y Wpre).toReal :=
        ENNReal.toReal_add hne hq_ne
    _ = (pushforward (f ∘ f) hg ν U).toReal + (q : ℝ) * indReal (f (f y)) U := by
        by_cases hyU : f (f y) ∈ U.carrier <;> simp [hyW, hyU, dirac, indReal, ENNReal.toReal_mul,
          hq_ne, ENNReal.coe_toNNReal]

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
      cellPushReal P hg μ' T U = cellPushReal P hg μ T U + (q : ℝ) * indReal (f (f y)) U := by
  classical
  dsimp only
  set S := P.k x with hSdef
  set T := P.k y with hTdef
  have hS : S = P.k x := hSdef.symm
  have hT : T = P.k y := hTdef.symm
  have hSxT : S ⊂ T := hST
  refine ⟨fun V => profile_mass_le_move P hS hT hSxT hmove V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hxS : x ∈ (P.A S).carrier := (mem_A_x_iff P hS S).mpr (Finset.Subset.refl S)
    have hyS : y ∈ (P.A S).carrier := mem_A_y_of_mem_A_x P hS hT hSxT hxS
    have hden : (q : ℝ≥0∞) * dirac x (P.A S) = (q : ℝ≥0∞) * dirac y (P.A S) := by
      dsimp [dirac]; simp [hxS, hyS]
    have hty : (q : ℝ≥0∞) * dirac y (P.A S) ≠ ⊤ := by
      dsimp [dirac]; split_ifs <;> simp
    calc μ' (P.A S)
        = μ (P.A S) + (q : ℝ≥0∞) * dirac y (P.A S) - (q : ℝ≥0∞) * dirac x (P.A S) :=
            profile_mass_move P hmove S
      _ = μ (P.A S) := by rw [hden, ENNReal.add_sub_cancel_right hty]
  · have hμ'T := profile_mass_add_T P hS hT hSxT hmove
    have hAneT : μ (P.A T) ≠ ⊤ := ne_of_lt (A_lt_top_of_univ_lt P hfin T)
    rw [hμ'T, ENNReal.toReal_add hAneT (ne_of_lt ENNReal.coe_lt_top)]
    simp [ENNReal.coe_toNNReal]
  · have hμ'T := profile_mass_add_T P hS hT hSxT hmove
    have hμ'Seq : μ' (P.A S) = μ (P.A S) := by
      have hxS : x ∈ (P.A S).carrier := (mem_A_x_iff P hS S).mpr (Finset.Subset.refl S)
      have hyS : y ∈ (P.A S).carrier := mem_A_y_of_mem_A_x P hS hT hSxT hxS
      have hden : (q : ℝ≥0∞) * dirac x (P.A S) = (q : ℝ≥0∞) * dirac y (P.A S) := by
        dsimp [dirac]; simp [hxS, hyS]
      have hty : (q : ℝ≥0∞) * dirac y (P.A S) ≠ ⊤ := by
        dsimp [dirac]; split_ifs <;> simp
      calc μ' (P.A S)
          = μ (P.A S) + (q : ℝ≥0∞) * dirac y (P.A S) - (q : ℝ≥0∞) * dirac x (P.A S) :=
              profile_mass_move P hmove S
        _ = μ (P.A S) := by rw [hden, ENNReal.add_sub_cancel_right hty]
    have hle' : μ' (P.A T) ≤ μ' (P.A S) := profile_mass_antitone P μ' hSxT.le
    have hAneS : μ (P.A S) ≠ ⊤ := ne_of_lt (A_lt_top_of_univ_lt P hfin S)
    have hAneT : μ (P.A T) ≠ ⊤ := ne_of_lt (A_lt_top_of_univ_lt P hfin T)
    have hqne : (q : ℝ≥0∞) ≠ ⊤ := ne_of_lt ENNReal.coe_lt_top
    have hsum : μ (P.A T) + (q : ℝ≥0∞) ≤ μ (P.A S) := by
      simpa [hμ'T, hμ'Seq] using hle'
    calc (μ (P.A T)).toReal + (q : ℝ)
        = (μ (P.A T) + (q : ℝ≥0∞)).toReal := by
            rw [ENNReal.toReal_add hAneT hqne]
            simp [ENNReal.coe_toNNReal]
      _ ≤ (μ (P.A S)).toReal := ENNReal.toReal_mono hAneS hsum
  · exact upward_cellPush_neutral P hg hfin hfin' hxy hST hmove hS hT U
  · exact upward_cellPush_S P hg hfin hfin' hxy hST hmove hS hT U
  · exact upward_cellPush_T P hg hfin hfin' hxy hST hmove hS hT U

end GoubaultLarrecq21