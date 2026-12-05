/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.ScottOpen

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

structure ContValuation.{u} (D : Type u) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, U.carrier = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, U.carrier ⊆ V.carrier → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    UcupV.carrier = U.carrier ∪ V.carrier →
    UcapV.carrier = U.carrier ∩ V.carrier →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  -- Index universe fixed to `u` so `ContValuation D` does not carry a free universe metavar.
  scott : ∀ (ι : Type u) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι →
    Directed (· ⊆ ·) (fun i => (U i).carrier) →
    Utop.carrier = ⋃ i, (U i).carrier →
    toFun Utop = ⨆ i, toFun (U i)

instance {D : Type*} [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) where
  coe := ContValuation.toFun

/-- Reflexivity of the pointwise order (named to avoid Comparator `._proof_N`). -/
theorem ContValuation.le_refl_pt {D : Type*} [Dcpo D] (μ : ContValuation D) :
    ∀ U, μ U ≤ μ U := fun _ => le_rfl

theorem ContValuation.le_trans_pt {D : Type*} [Dcpo D] (μ ν ρ : ContValuation D)
    (h1 : ∀ U, μ U ≤ ν U) (h2 : ∀ U, ν U ≤ ρ U) : ∀ U, μ U ≤ ρ U :=
  fun U => (h1 U).trans (h2 U)

theorem ContValuation.le_antisymm_pt {D : Type*} [Dcpo D] (μ ν : ContValuation D)
    (h1 : ∀ U, μ U ≤ ν U) (h2 : ∀ U, ν U ≤ μ U) : μ = ν := by
  cases μ; cases ν; congr; funext U; exact le_antisymm (α := ℝ≥0∞) (h1 U) (h2 U)

instance instPartialOrderContValuation {D : Type*} [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl := ContValuation.le_refl_pt
  le_trans := ContValuation.le_trans_pt
  le_antisymm := ContValuation.le_antisymm_pt

namespace ContValuation

variable {D : Type*} [Dcpo D]

noncomputable def zero : ContValuation D where
  toFun := fun _ => 0
  strict := by intros; rfl
  mono := by intros; exact bot_le
  modular := by intros; simp
  scott := by intros; simp

/-- Scalar multiplication of a continuous valuation. -/
noncomputable def smul (c : ℝ≥0∞) (μ : ContValuation D) : ContValuation D where
  toFun := fun U => c * μ U
  strict := by
    intro U hU
    simp [μ.strict U hU]
  mono := by
    intro U V h
    exact mul_le_mul' le_rfl (μ.mono U V h)
  modular := by
    intro U V Ucup Ucap hcup hcap
    simp [← mul_add, μ.modular U V Ucup Ucap hcup hcap]
  scott := by
    intro ι U Utop hι hdir hUnion
    rw [μ.scott ι U Utop hι hdir hUnion]
    exact ENNReal.mul_iSup c fun i => μ.toFun (U i)

/-- Pointwise sum of continuous valuations. -/
noncomputable def add (μ ν : ContValuation D) : ContValuation D where
  toFun := fun U => μ U + ν U
  strict := by
    intro U hU
    simp [μ.strict U hU, ν.strict U hU]
  mono := by
    intro U V h
    exact add_le_add (μ.mono U V h) (ν.mono U V h)
  modular := by
    intro U V Ucup Ucap hcup hcap
    have hμ := μ.modular U V Ucup Ucap hcup hcap
    have hν := ν.modular U V Ucup Ucap hcup hcap
    calc
      μ U + ν U + (μ V + ν V)
          = μ U + μ V + (ν U + ν V) := by
              rw [add_add_add_comm]
      _ = μ Ucup + μ Ucap + (ν U + ν V) := by rw [hμ]
      _ = μ Ucup + μ Ucap + (ν Ucup + ν Ucap) := by rw [hν]
      _ = μ Ucup + ν Ucup + (μ Ucap + ν Ucap) := by
              rw [add_add_add_comm]
  scott := by
    intro ι U Utop hι hdir hUnion
    have hμ := μ.scott ι U Utop hι hdir hUnion
    have hν := ν.scott ι U Utop hι hdir hUnion
    rw [hμ, hν]
    exact ENNReal.iSup_add_iSup fun i j => by
      obtain ⟨k, hik, hjk⟩ := hdir i j
      exact ⟨k, add_le_add (μ.mono _ _ hik) (ν.mono _ _ hjk)⟩

theorem finsetSum_exists {ι : Type*} (s : Finset ι) (v : ι → ContValuation D) :
    ∃ μ : ContValuation D, ∀ U, μ U = ∑ i ∈ s, (v i) U := by
  classical
  refine ⟨{
    toFun := fun U => ∑ i ∈ s, (v i) U
    strict := by
      intro U hU
      simp [fun i => (v i).strict U hU]
    mono := by
      intro U V h
      exact Finset.sum_le_sum fun i _ => (v i).mono U V h
    modular := by
      intro U V Ucup Ucap hcup hcap
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (v i).modular U V Ucup Ucap hcup hcap
    scott := by
      intro κ U Utop hκ hdir hUnion
      trans ⨆ j, ∑ i ∈ s, (v i) (U j)
      · -- ∑_i v_i(Utop) = ∑_i ⨆_j v_i(U_j) = ⨆_j ∑_i v_i(U_j)
        have hv : ∑ i ∈ s, (v i) Utop = ∑ i ∈ s, ⨆ j, (v i) (U j) :=
          Finset.sum_congr rfl fun i _ => (v i).scott κ U Utop hκ hdir hUnion
        refine hv.trans ?_
        clear hv Utop hκ hUnion
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert (f := fun i => ⨆ j, (v i) (U j)) ha, ih]
          have hrhs :
              (⨆ j, ∑ i ∈ insert a s, (v i) (U j)) =
                ⨆ j, (v a) (U j) + ∑ i ∈ s, (v i) (U j) :=
            iSup_congr fun j => Finset.sum_insert ha
          rw [hrhs]
          exact ENNReal.iSup_add_iSup fun i j => by
            obtain ⟨k, hik, hjk⟩ := hdir i j
            exact ⟨k, add_le_add ((v a).mono _ _ hik)
              (Finset.sum_le_sum fun x _ => (v x).mono _ _ hjk)⟩
      · rfl
  }, fun U => rfl⟩

noncomputable def finsetSum {ι : Type*} (s : Finset ι) (v : ι → ContValuation D) :
    ContValuation D :=
  Classical.choose (finsetSum_exists s v)

theorem finsetSum_apply {ι : Type*} (s : Finset ι) (v : ι → ContValuation D)
    (U : ScottOpen D) :
    finsetSum s v U = ∑ i ∈ s, (v i) U :=
  Classical.choose_spec (finsetSum_exists s v) U

theorem congr_carrier (μ : ContValuation D) {U V : ScottOpen D}
    (h : U.carrier = V.carrier) : μ U = μ V :=
  le_antisymm (α := ℝ≥0∞) (μ.mono U V h.le) (μ.mono V U h.symm.le)

end ContValuation

/-- Directed supremum of continuous valuations is the pointwise ENNReal supremum. -/
noncomputable def ContValuation.dSupVal {D : Type*} [Dcpo D]
    (S : Set (ContValuation D)) (_hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    ContValuation D where
  toFun := fun U => ⨆ μ : S, (μ : ContValuation D) U
  strict := by
    intro U hU
    simp [fun μ : S => (μ : ContValuation D).strict U hU]
  mono := by
    intro U V h
    exact iSup_mono fun μ : S => (μ : ContValuation D).mono U V h
  modular := by
    intro U V Ucup Ucap hcup hcap
    have hdirUV : ∀ (μ ν : S),
        ∃ κ : S,
          (μ : ContValuation D) U + (ν : ContValuation D) V ≤
            (κ : ContValuation D) U + (κ : ContValuation D) V := by
      intro μ ν
      obtain ⟨κ, hκS, hμκ, hνκ⟩ := hdir μ.1 μ.2 ν.1 ν.2
      exact ⟨⟨κ, hκS⟩, add_le_add (hμκ U) (hνκ V)⟩
    have hmod : ∀ μ : S,
        (μ : ContValuation D) U + (μ : ContValuation D) V =
          (μ : ContValuation D) Ucup + (μ : ContValuation D) Ucap :=
      fun μ => (μ : ContValuation D).modular U V Ucup Ucap hcup hcap
    calc
      (⨆ μ : S, (μ : ContValuation D) U) + (⨆ μ : S, (μ : ContValuation D) V)
          = ⨆ μ : S, (μ : ContValuation D) U + (μ : ContValuation D) V :=
            ENNReal.iSup_add_iSup fun μ ν => hdirUV μ ν
      _ = ⨆ μ : S, (μ : ContValuation D) Ucup + (μ : ContValuation D) Ucap := by
            simp_rw [hmod]
      _ = (⨆ μ : S, (μ : ContValuation D) Ucup) +
            (⨆ μ : S, (μ : ContValuation D) Ucap) := by
            refine (ENNReal.iSup_add_iSup ?_).symm
            intro μ ν
            obtain ⟨κ, hκS, hμκ, hνκ⟩ := hdir μ.1 μ.2 ν.1 ν.2
            exact ⟨⟨κ, hκS⟩, add_le_add (hμκ Ucup) (hνκ Ucap)⟩
  scott := by
    intro ι U Utop hι hdirU hUnion
    calc
      ⨆ μ : S, (μ : ContValuation D) Utop
          = ⨆ μ : S, ⨆ i, (μ : ContValuation D) (U i) :=
            iSup_congr fun μ =>
              (μ : ContValuation D).scott ι U Utop hι hdirU hUnion
      _ = ⨆ i, ⨆ μ : S, (μ : ContValuation D) (U i) := iSup_comm

theorem ContValuation.isLUB_dSupVal {D : Type*} [Dcpo D]
    (S : Set (ContValuation D)) (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    IsLUB S (ContValuation.dSupVal S hne hdir) := by
  constructor
  · intro μ hμ U
    exact le_iSup (fun ν : S => (ν : ContValuation D) U) ⟨μ, hμ⟩
  · intro ν hν U
    exact iSup_le fun μ : S => (hν μ.2) U

noncomputable instance instDcpoContValuation (D : Type*) [Dcpo D] : Dcpo (ContValuation D) where
  dSup := ContValuation.dSupVal
  isLUB_dSup := ContValuation.isLUB_dSupVal

end GoubaultLarrecq21
