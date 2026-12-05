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
public import GoubaultLarrecq21.Component7

/-!
# Main theorems for Goubault-Larrecq Problem 2.1

Pointed `V_≤1` / `V_1` were settled informally by Xi–Shen–Zhao
(`arXiv:2610.25051`, Oct 2026; local `sources/xi-shen-zhao-2026.pdf`).
This development formalizes that case as the `K₀ = 1` / retraction
specialization of a single extended construction, and adds:

* the unbounded functor `V` (values in `[0, ∞]`: two-sided log tent + `ψ`);
* unpointed FS-domains (`V` / `V_≤1` yes; `V_1` no on `{0,1}`);
* a machine-checked Lean 4 proof.

See `passs1.md` § “Relation to Xi–Shen–Zhao (2026): intersection vs. extensions”.
-/

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21
/-- **Subgoal** (Main Theorem A): `V(D)` is an FS-domain. -/
theorem V_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (ContValuation D) := by
  classical
  letI : ContinuousDcpo D := IsFSDomain.implies_continuous hFS
  letI : ContinuousDcpo (ContValuation D) :=
    IsSimpleValuation.instContinuousDcpoContValuation D
  let H : Set (ContValuation D → ContValuation D) :=
    { Q | ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
            (_hEta : eta (component2_profile_anchor hf) p < 1 / 2),
            Q = approxOp (component2_profile_anchor hf) p
              (ScottContinuous.comp hf.1 hf.1) }
  have hH_nonempty : H.Nonempty := by
    obtain ⟨f, hf, p, hEta, _⟩ :=
      component7_batch_reaching hFS 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
    exact ⟨_, f, hf, p, hEta, rfl⟩
  have hH_fs : ∀ Q ∈ H, IsFinitelySeparated Q := by
    rintro _ ⟨f, hf, p, hEta, rfl⟩
    exact ⟨component6_scott_continuous _ p hEta (ScottContinuous.comp hf.1 hf.1),
           component5_finite_separation _ p hEta (ScottContinuous.comp hf.1 hf.1)⟩
  have hH_batch : ∀ (n : ℕ) (u x : Fin n → ContValuation D),
      (∀ i, u i ≪ x i) → ∃ Q ∈ H, ∀ i, u i ≤ Q (x i) := by
    intro n u x hwb
    obtain ⟨f, hf, p, hEta, hreach⟩ := component7_batch_reaching hFS n u x hwb
    exact ⟨_, ⟨f, hf, p, hEta, rfl⟩, hreach⟩
  exact component1_square_saturation H hH_nonempty hH_fs hH_batch

/-- **Subgoal** (Main Theorem B): `V_≤1(D)` is an FS-domain. -/
theorem V_le_one_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (SubprobValuation D) := by
  classical
  simpa [SubprobValuation.eq_subtype] using
    IsFSDomain.subdcpo_of_isLowerSet (V_isFS hFS) (SubprobSet D)
      (SubprobSet.isLowerSet D) (SubprobSet.closed_dSup D)
/-- **Subgoal** (prob_retract_of_subprob): directed suprema of continuous valuations are pointwise. -/
lemma cont_dSup_apply {D : Type*} [Dcpo D] (S : Set (ContValuation D))
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) (U : ScottOpen D) :
    Dcpo.dSup S hne hdir U = ⨆ μ : S, (μ : ContValuation D) U :=
  rfl

/-- **Subgoal** (prob_retract_of_subprob): push a supremum along an image. -/
lemma iSup_image_eq {α β : Type*} (g : α → β) (s : Set α) (f : β → ℝ≥0∞) :
    (⨆ x : ↑(g '' s), f (x : β)) = ⨆ y : ↑s, f (g y.1) := by
  apply le_antisymm
  · refine iSup_le fun x => ?_
    obtain ⟨y, hy, hxy⟩ := x.2
    rw [← hxy]
    exact le_iSup (fun z : ↑s => f (g z.1)) ⟨y, hy⟩
  · refine iSup_le fun y => ?_
    exact le_iSup (fun x : ↑(g '' s) => f (x : β)) ⟨g y.1, ⟨y.1, y.2, rfl⟩⟩

/-- **Subgoal** (prob_retract_of_subprob): coercion of a subprobability directed supremum
is the ambient directed supremum. -/
lemma subprob_coe_dSup {D : Type*} [Dcpo D]
    (s : Set (SubprobValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ∃ hdirX : DirectedOn (· ≤ ·) (Subtype.val '' s),
      (Dcpo.dSup s hne hdir).1 =
        Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX := by
  have hdirX : DirectedOn (· ≤ ·) (Subtype.val '' s) := fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
    exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
  let amb : SubprobValuation D :=
    ⟨Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX,
      SubprobSet.closed_dSup D _ (hne.image Subtype.val) hdirX
        (by rintro _ ⟨μ, _, rfl⟩; exact μ.2)⟩
  refine ⟨hdirX, le_antisymm ?_ ?_⟩
  · have hsub : Dcpo.dSup s hne hdir ≤ amb :=
      Dcpo.dSup_le s hne hdir fun a ha =>
        Subtype.coe_le_coe.mp <|
          Dcpo.le_dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX ⟨a, ha, rfl⟩
    exact Subtype.coe_le_coe.mpr hsub
  · exact Dcpo.dSup_le (Subtype.val '' s) (hne.image Subtype.val) hdirX fun ν hν => by
      obtain ⟨a, ha, rfl⟩ := hν
      exact Subtype.coe_le_coe.mpr (Dcpo.le_dSup s hne hdir ha)

/-- **Subgoal** (prob_retract_of_subprob): coercion of a probability directed supremum
is the ambient directed supremum. -/
lemma prob_coe_dSup {D : Type*} [Dcpo D]
    (s : Set (ProbValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ∃ hdirX : DirectedOn (· ≤ ·) (Subtype.val '' s),
      (Dcpo.dSup s hne hdir).1 =
        Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX := by
  have hdirX : DirectedOn (· ≤ ·) (Subtype.val '' s) := fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
    exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
  have hmass : ∀ U : ScottOpen D, U.carrier = Set.univ →
      Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX U = 1 := by
    intro U hU
    rw [cont_dSup_apply]
    have hpt : ∀ μ : ↑(Subtype.val '' s), (μ : ContValuation D) U = 1 := by
      intro μ
      obtain ⟨ν, hν, hνμ⟩ := μ.2
      rw [← hνμ]
      exact ν.2 U hU
    haveI : Nonempty (↑(Subtype.val '' s)) := (hne.image Subtype.val).to_subtype
    rw [iSup_congr hpt]
    exact iSup_const
  let amb : ProbValuation D :=
    ⟨Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX, hmass⟩
  refine ⟨hdirX, le_antisymm ?_ ?_⟩
  · have hsub : Dcpo.dSup s hne hdir ≤ amb :=
      Dcpo.dSup_le s hne hdir fun a ha =>
        Subtype.coe_le_coe.mp <|
          Dcpo.le_dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX ⟨a, ha, rfl⟩
    exact Subtype.coe_le_coe.mpr hsub
  · exact Dcpo.dSup_le (Subtype.val '' s) (hne.image Subtype.val) hdirX fun ν hν => by
      obtain ⟨a, ha, rfl⟩ := hν
      exact Subtype.coe_le_coe.mpr (Dcpo.le_dSup s hne hdir ha)

/-- **Subgoal** (prob_retract_of_subprob): inclusion of `V_1` into `V_≤1`. -/
noncomputable def probIncl {D : Type*} [Dcpo D] (μ : ProbValuation D) : SubprobValuation D :=
  ⟨μ.1, fun U =>
    (μ.1.mono U (ScottOpen.univ D) (Set.subset_univ _)).trans
      (le_of_eq (μ.2 (ScottOpen.univ D) rfl))⟩

/-- **Subgoal** (prob_retract_of_subprob): underlying valuation of the inclusion. -/
lemma probIncl_coe {D : Type*} [Dcpo D] (μ : ProbValuation D) : (probIncl μ).1 = μ.1 := rfl

/-- **Subgoal** (prob_retract_of_subprob): a Scott-open contains `⊥` iff it is the whole space. -/
lemma bot_mem_scottOpen_iff_univ {D : Type*} [Dcpo D] [OrderBot D] (U : ScottOpen D) :
    (⊥ : D) ∈ U.carrier ↔ U.carrier = Set.univ := by
  constructor
  · intro h
    ext x
    simp only [Set.mem_univ, iff_true]
    exact U.isUpper (bot_le (a := x)) h
  · intro h
    rw [h]
    exact Set.mem_univ _

/-- **Subgoal** (prob_retract_of_subprob): `N(μ) = μ + (1 - μ(D)) δ_⊥` as a continuous valuation. -/
noncomputable def subprobRetractVal {D : Type*} [Dcpo D] [OrderBot D]
    (μ : ContValuation D) : ContValuation D :=
  ContValuation.add μ (ContValuation.smul (1 - μ (ScottOpen.univ D)) (dirac ⊥))

/-- **Subgoal** (prob_retract_of_subprob): evaluation of the normalization valuation. -/
lemma subprobRetractVal_apply {D : Type*} [Dcpo D] [OrderBot D]
    (μ : ContValuation D) (U : ScottOpen D) :
    subprobRetractVal μ U = μ U + (1 - μ (ScottOpen.univ D)) * dirac (⊥ : D) U :=
  rfl

/-- **Subgoal** (prob_retract_of_subprob): `δ_⊥` is `1` on the whole space. -/
lemma dirac_bot_univ {D : Type*} [Dcpo D] [OrderBot D]
    (U : ScottOpen D) (hU : U.carrier = Set.univ) :
    dirac (⊥ : D) U = 1 :=
  (dirac.apply ⊥ U).1 ((bot_mem_scottOpen_iff_univ U).2 hU)

/-- **Subgoal** (prob_retract_of_subprob): `δ_⊥` vanishes on every proper Scott-open. -/
lemma dirac_bot_not_univ {D : Type*} [Dcpo D] [OrderBot D]
    (U : ScottOpen D) (hU : U.carrier ≠ Set.univ) :
    dirac (⊥ : D) U = 0 :=
  (dirac.apply ⊥ U).2 fun hb => hU ((bot_mem_scottOpen_iff_univ U).1 hb)

/-- **Subgoal** (prob_retract_of_subprob): normalization sends the whole space to `1`. -/
lemma subprobRetractVal_of_univ {D : Type*} [Dcpo D] [OrderBot D]
    (μ : SubprobValuation D) (U : ScottOpen D) (hU : U.carrier = Set.univ) :
    subprobRetractVal μ.1 U = 1 := by
  rw [subprobRetractVal_apply, dirac_bot_univ U hU, mul_one]
  have hμ : μ.1 U = μ.1 (ScottOpen.univ D) := ContValuation.congr_carrier μ.1 hU
  rw [hμ]
  exact add_tsub_cancel_of_le (μ.2 (ScottOpen.univ D))

/-- **Subgoal** (prob_retract_of_subprob): normalization does not change proper Scott-opens. -/
lemma subprobRetractVal_of_not_univ {D : Type*} [Dcpo D] [OrderBot D]
    (μ : SubprobValuation D) (U : ScottOpen D) (hU : U.carrier ≠ Set.univ) :
    subprobRetractVal μ.1 U = μ.1 U := by
  rw [subprobRetractVal_apply, dirac_bot_not_univ U hU, mul_zero, add_zero]

/-- **Subgoal** (prob_retract_of_subprob): normalization `N : V_≤1 → V_1`. -/
noncomputable def subprobRetract {D : Type*} [Dcpo D] [OrderBot D]
    (μ : SubprobValuation D) : ProbValuation D :=
  ⟨subprobRetractVal μ.1, fun U hU => subprobRetractVal_of_univ μ U hU⟩

/-- **Subgoal** (prob_retract_of_subprob): evaluation of `N`. -/
lemma subprobRetract_apply {D : Type*} [Dcpo D] [OrderBot D]
    (μ : SubprobValuation D) (U : ScottOpen D) :
    (subprobRetract μ).1 U = subprobRetractVal μ.1 U :=
  rfl

/-- **Subgoal** (prob_retract_of_subprob): inclusion `V_1 ↪ V_≤1` is Scott-continuous. -/
lemma probIncl_scott {D : Type*} [Dcpo D] :
    ScottContinuous (probIncl : ProbValuation D → SubprobValuation D) := by
  refine ⟨fun μ ν h => h, fun s hne hdir => ?_⟩
  obtain ⟨hdirX, hcoe⟩ := prob_coe_dSup s hne hdir
  have hdirI : DirectedOn (· ≤ ·) (probIncl '' s) := fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
    exact ⟨probIncl c, ⟨c, hc, rfl⟩, hac, hbc⟩
  obtain ⟨hdirY, hcoeY⟩ :=
    subprob_coe_dSup (probIncl '' s) (hne.image probIncl) hdirI
  have hset : Subtype.val '' (probIncl '' s) = Subtype.val '' s := by
    ext ν
    constructor
    · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
      exact ⟨μ, hμ, rfl⟩
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨probIncl μ, ⟨μ, hμ, rfl⟩, rfl⟩
  have heq_amb :
      Dcpo.dSup (Subtype.val '' (probIncl '' s))
          ((hne.image probIncl).image Subtype.val) hdirY =
        Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX := by
    have hL1 := Dcpo.isLUB_dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX
    have hL2 := Dcpo.isLUB_dSup (Subtype.val '' (probIncl '' s))
      ((hne.image probIncl).image Subtype.val) hdirY
    have hL2' : IsLUB (Subtype.val '' s)
        (Dcpo.dSup (Subtype.val '' (probIncl '' s))
          ((hne.image probIncl).image Subtype.val) hdirY) := by
      rw [← hset]
      exact hL2
    exact IsLUB.unique hL2' hL1
  have heq : probIncl (Dcpo.dSup s hne hdir) =
      Dcpo.dSup (probIncl '' s) (hne.image probIncl) hdirI := by
    refine Subtype.ext ?_
    calc
      (probIncl (Dcpo.dSup s hne hdir)).1
          = (Dcpo.dSup s hne hdir).1 := rfl
      _ = Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX := hcoe
      _ = Dcpo.dSup (Subtype.val '' (probIncl '' s))
            ((hne.image probIncl).image Subtype.val) hdirY := heq_amb.symm
      _ = (Dcpo.dSup (probIncl '' s) (hne.image probIncl) hdirI).1 := hcoeY.symm
  have hLUB := Dcpo.isLUB_dSup (probIncl '' s) (hne.image probIncl) hdirI
  rw [← heq] at hLUB
  exact hLUB

/-- **Subgoal** (prob_retract_of_subprob): normalization `N` is Scott-continuous. -/
lemma subprobRetract_scott {D : Type*} [Dcpo D] [OrderBot D] :
    ScottContinuous (subprobRetract : SubprobValuation D → ProbValuation D) := by
  have hmono : Monotone (subprobRetract : SubprobValuation D → ProbValuation D) := by
    intro μ ν h U
    by_cases hU : U.carrier = Set.univ
    · rw [subprobRetract_apply, subprobRetract_apply,
        subprobRetractVal_of_univ μ U hU, subprobRetractVal_of_univ ν U hU]
    · rw [subprobRetract_apply, subprobRetract_apply,
        subprobRetractVal_of_not_univ μ U hU, subprobRetractVal_of_not_univ ν U hU]
      exact h U
  refine ⟨hmono, fun s hne hdir => ?_⟩
  have hdirR : DirectedOn (· ≤ ·) (subprobRetract '' s) := fun a ha b hb => by
    obtain ⟨μ, hμ, rfl⟩ := ha
    obtain ⟨ν, hν, rfl⟩ := hb
    obtain ⟨ρ, hρ, hμρ, hνρ⟩ := hdir μ hμ ν hν
    exact ⟨subprobRetract ρ, ⟨ρ, hρ, rfl⟩, hmono hμρ, hmono hνρ⟩
  obtain ⟨hdirX, hcoe⟩ := subprob_coe_dSup s hne hdir
  obtain ⟨hdirY, hcoeY⟩ :=
    prob_coe_dSup (subprobRetract '' s) (hne.image subprobRetract) hdirR
  have hpoint : ∀ U, (subprobRetract (Dcpo.dSup s hne hdir)).1 U =
      (Dcpo.dSup (subprobRetract '' s) (hne.image subprobRetract) hdirR).1 U := by
    intro U
    by_cases hU : U.carrier = Set.univ
    · rw [(subprobRetract (Dcpo.dSup s hne hdir)).2 U hU,
        (Dcpo.dSup (subprobRetract '' s) (hne.image subprobRetract) hdirR).2 U hU]
    · have htransport :
          (⨆ ρ : ↑(subprobRetract '' s), (ρ.1).1 U) = ⨆ μ : ↑s, (μ.1).1 U := by
        apply le_antisymm
        · refine iSup_le fun ρ => ?_
          obtain ⟨μ, hμ, hμρ⟩ := ρ.2
          rw [← hμρ, subprobRetract_apply, subprobRetractVal_of_not_univ μ U hU]
          exact le_iSup (fun σ : ↑s => (σ.1).1 U) ⟨μ, hμ⟩
        · refine iSup_le fun μ => ?_
          have hval : (subprobRetract μ.1).1 U = (μ.1).1 U := by
            rw [subprobRetract_apply, subprobRetractVal_of_not_univ μ.1 U hU]
          rw [← hval]
          exact le_iSup (fun ρ : ↑(subprobRetract '' s) => (ρ.1).1 U)
            ⟨subprobRetract μ.1, ⟨μ.1, μ.2, rfl⟩⟩
      have hL : (subprobRetract (Dcpo.dSup s hne hdir)).1 U = ⨆ μ : ↑s, (μ.1).1 U := by
        rw [subprobRetract_apply, subprobRetractVal_of_not_univ _ _ hU]
        have hcoeU :
            (Dcpo.dSup s hne hdir).1 U =
              Dcpo.dSup (Subtype.val '' s) (hne.image Subtype.val) hdirX U :=
          congrArg (fun ν : ContValuation D => ν U) hcoe
        rw [hcoeU, cont_dSup_apply]
        exact iSup_image_eq Subtype.val s (fun ν => ν U)
      have hR : (Dcpo.dSup (subprobRetract '' s) (hne.image subprobRetract) hdirR).1 U =
          ⨆ ρ : ↑(subprobRetract '' s), (ρ.1).1 U :=
        Eq.trans (congrArg (fun ν : ContValuation D => ν U) hcoeY) <|
          Eq.trans (cont_dSup_apply _ _ hdirY U)
            (iSup_image_eq Subtype.val (subprobRetract '' s) (fun ν => ν U))
      rw [hL, hR, htransport]
  have heq : subprobRetract (Dcpo.dSup s hne hdir) =
      Dcpo.dSup (subprobRetract '' s) (hne.image subprobRetract) hdirR := by
    refine Subtype.ext ?_
    exact le_antisymm (fun U => (hpoint U).le) (fun U => (hpoint U).ge)
  have hLUB := Dcpo.isLUB_dSup (subprobRetract '' s) (hne.image subprobRetract) hdirR
  rw [← heq] at hLUB
  exact hLUB

/-- **Subgoal** (prob_retract_of_subprob): normalization is a retraction of the inclusion. -/
lemma subprobRetract_probIncl {D : Type*} [Dcpo D] [OrderBot D] (μ : ProbValuation D) :
    subprobRetract (probIncl μ) = μ := by
  refine Subtype.ext ?_
  refine le_antisymm ?_ ?_
  · intro U
    by_cases hU : U.carrier = Set.univ
    · rw [(subprobRetract (probIncl μ)).2 U hU, μ.2 U hU]
    · rw [subprobRetract_apply, subprobRetractVal_of_not_univ (probIncl μ) U hU, probIncl_coe]
  · intro U
    by_cases hU : U.carrier = Set.univ
    · rw [(subprobRetract (probIncl μ)).2 U hU, μ.2 U hU]
    · rw [subprobRetract_apply, subprobRetractVal_of_not_univ (probIncl μ) U hU, probIncl_coe]

/-- **Subgoal** (prob_retract_of_subprob): for pointed `D`, `V_1(D)` is a Scott retract of
`V_≤1(D)` via inclusion and `N(μ) = μ + (1 - μ(D)) δ_⊥`. -/
lemma prob_retract_of_subprob {D : Type*} [Dcpo D] [OrderBot D] :
    ∃ (i : ProbValuation D → SubprobValuation D) (r : SubprobValuation D → ProbValuation D),
      ScottContinuous i ∧ ScottContinuous r ∧ ∀ μ, r (i μ) = μ :=
  ⟨probIncl, subprobRetract, probIncl_scott, subprobRetract_scott, subprobRetract_probIncl⟩

/-- **Subgoal** (V_one_isFS_of_pointed): `V_1(D)` is an FS-domain for every pointed FS-domain `D`. -/
theorem V_one_isFS_of_pointed {D : Type*} [Dcpo D] [OrderBot D] (hFS : IsFSDomain D) :
    IsFSDomain (ProbValuation D) := by
  obtain ⟨i, r, hi, hr, hri⟩ := prob_retract_of_subprob (D := D)
  exact IsFSDomain.closed_under_retract (V_le_one_isFS hFS) i r hi hr hri

/-- Discrete two-point dcpo: a copy of `Bool` with the equality order.
The canonical order on `Bool` is the chain `false < true`, which is pointed, so the
unpointed obstruction lives on this antichain. -/
inductive DiscreteBool
  | zero
  | one
  deriving DecidableEq

namespace DiscreteBool

instance : PartialOrder DiscreteBool where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

noncomputable instance : Dcpo DiscreteBool where
  dSup s hne _hdir := Classical.choose hne
  isLUB_dSup s hne hdir := by
    constructor
    · intro a ha
      obtain ⟨c, hc, hac, hbc⟩ :=
        hdir a ha (Classical.choose hne) (Classical.choose_spec hne)
      exact hac.trans hbc.symm
    · intro u hu
      exact hu (Classical.choose_spec hne)

/-- **Subgoal** (Unpointed obstruction): every subset of an antichain is Scott-open. -/
def scott (s : Set DiscreteBool) : ScottOpen DiscreteBool where
  carrier := s
  isUpper := by
    intro a b hab ha
    subst hab
    exact ha
  scott := by
    intro t hne hdir ht
    have hmem : Dcpo.dSup t hne hdir ∈ t := by
      have hle : Classical.choose hne ≤ Dcpo.dSup t hne hdir :=
        Dcpo.le_dSup t hne hdir (Classical.choose_spec hne)
      simpa [hle.symm] using Classical.choose_spec hne
    exact ⟨Dcpo.dSup t hne hdir, hmem, ht⟩

/-- **Subgoal** (Unpointed obstruction): Bernoulli valuation `t δ_0 + (1-t) δ_1`. -/
noncomputable def bernoulli (t : ℝ≥0∞) (ht : t ≤ 1) : ProbValuation DiscreteBool :=
  ⟨ContValuation.add (ContValuation.smul t (dirac zero))
      (ContValuation.smul (1 - t) (dirac one)),
    fun U hU => by
      have hzero : zero ∈ U.carrier := by rw [hU]; exact Set.mem_univ _
      have hone : one ∈ U.carrier := by rw [hU]; exact Set.mem_univ _
      have hz : dirac zero U = 1 := (dirac.apply zero U).1 hzero
      have ho : dirac one U = 1 := (dirac.apply one U).1 hone
      have happ :
          (ContValuation.add (ContValuation.smul t (dirac zero))
            (ContValuation.smul (1 - t) (dirac one))) U =
            t * dirac zero U + (1 - t) * dirac one U := rfl
      rw [happ, hz, ho, mul_one, mul_one]
      exact add_tsub_cancel_of_le ht⟩

/-- **Subgoal** (Unpointed obstruction): `bernoulli t` evaluates to `t` on `{0}`. -/
lemma bernoulli_zero (t : ℝ≥0∞) (ht : t ≤ 1) :
    (bernoulli t ht).1 (scott {zero}) = t := by
  have hdir :
      (bernoulli t ht).1 (scott {zero}) =
        t * dirac zero (scott {zero}) + (1 - t) * dirac one (scott {zero}) := rfl
  have h1 : dirac zero (scott {zero}) = 1 :=
    (dirac.apply zero _).1 (Set.mem_singleton_iff.mpr rfl)
  have h0 : dirac one (scott {zero}) = 0 :=
    (dirac.apply one _).2 (by
      intro h
      have : one = zero := Set.mem_singleton_iff.mp h
      cases this)
  rw [hdir, h1, h0, mul_one, mul_zero, add_zero]

end DiscreteBool

/-- **Subgoal** (Unpointed obstruction): an infinite antichain dcpo is not an FS-domain. -/
lemma not_isFSDomain_of_infinite_antichain {X : Type*} [Dcpo X]
    (hanti : ∀ {a b : X}, a ≤ b → a = b) (hinf : Infinite X) :
    ¬ IsFSDomain X := by
  intro hFS
  obtain ⟨F, hFne, _, hFfs, _⟩ := hFS
  obtain ⟨f, hf⟩ := hFne
  obtain ⟨M, hM⟩ := (hFfs f hf).2
  have hmem : ∀ x : X, x ∈ M := by
    intro x
    obtain ⟨m, hm, _, hmx⟩ := hM x
    have hm_eq : m = x := hanti hmx
    rwa [hm_eq] at hm
  exact Set.infinite_univ ((Finset.finite_toSet M).subset fun x _ => Finset.mem_coe.mpr (hmem x))

/-- **Subgoal** (Unpointed obstruction): `V_1` on the discrete two-point dcpo is not an FS-domain. -/
theorem V_one_twoPoint_not_FS : ¬ IsFSDomain (ProbValuation DiscreteBool) := by
  classical
  let A : ScottOpen DiscreteBool := DiscreteBool.scott {DiscreteBool.zero}
  let B : ScottOpen DiscreteBool := DiscreteBool.scott {DiscreteBool.one}
  have hcup : (ScottOpen.union A B).carrier = Set.univ := by
    ext x
    constructor
    · intro _; exact Set.mem_univ _
    · intro _
      cases x with
      | zero => exact Or.inl (Set.mem_singleton_iff.mpr rfl)
      | one => exact Or.inr (Set.mem_singleton_iff.mpr rfl)
  have hcap : (ScottOpen.inter A B).carrier = ∅ := by
    ext x
    constructor
    · intro hx
      cases x with
      | zero =>
        have : DiscreteBool.zero = DiscreteBool.one := Set.mem_singleton_iff.mp hx.2
        cases this
      | one =>
        have : DiscreteBool.one = DiscreteBool.zero := Set.mem_singleton_iff.mp hx.1
        cases this
    · intro hx
      cases hx
  have hmod (μ : ProbValuation DiscreteBool) : μ.1 A + μ.1 B = 1 := by
    have h := μ.1.modular A B (ScottOpen.union A B) (ScottOpen.inter A B) rfl rfl
    rw [h, μ.2 (ScottOpen.union A B) hcup, μ.1.strict (ScottOpen.inter A B) hcap, add_zero]
  have hanti : ∀ {μ ν : ProbValuation DiscreteBool}, μ ≤ ν → μ = ν := by
    intro μ ν h
    have hA : μ.1 A ≤ ν.1 A := h A
    have hB : μ.1 B ≤ ν.1 B := h B
    have hsumμ := hmod μ
    have hsumν := hmod ν
    have hAle1 : ν.1 A ≤ 1 :=
      (ν.1.mono A (ScottOpen.univ DiscreteBool) (Set.subset_univ _)).trans_eq
        (ν.2 (ScottOpen.univ DiscreteBool) rfl)
    have hBle1 : μ.1 B ≤ 1 :=
      (μ.1.mono B (ScottOpen.univ DiscreteBool) (Set.subset_univ _)).trans_eq
        (μ.2 (ScottOpen.univ DiscreteBool) rfl)
    have hc : ν.1 A ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hAle1
    have hb : μ.1 B ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hBle1
    have hcd : ν.1 A + μ.1 B = ν.1 A + ν.1 B := by
      apply le_antisymm
      · exact add_le_add_right hB (ν.1 A)
      · calc
          ν.1 A + ν.1 B = 1 := hsumν
          _ = μ.1 A + μ.1 B := hsumμ.symm
          _ ≤ ν.1 A + μ.1 B := add_le_add_left hA (μ.1 B)
    have hBeq : μ.1 B = ν.1 B := (ENNReal.add_right_inj hc).mp hcd
    have hAeq : μ.1 A = ν.1 A := by
      have hsum : μ.1 A + μ.1 B = ν.1 A + μ.1 B :=
        (hsumμ.trans hsumν.symm).trans (congrArg (fun z => ν.1 A + z) hBeq.symm)
      exact (ENNReal.add_left_inj hb).mp hsum
    have agree : ∀ U, μ.1 U = ν.1 U := by
      intro U
      by_cases hzero : DiscreteBool.zero ∈ U.carrier <;>
        by_cases hone : DiscreteBool.one ∈ U.carrier
      · have hU : U.carrier = Set.univ := by
          ext x
          cases x with
          | zero =>
            constructor
            · intro _; exact Set.mem_univ _
            · intro _; exact hzero
          | one =>
            constructor
            · intro _; exact Set.mem_univ _
            · intro _; exact hone
        rw [μ.2 U hU, ν.2 U hU]
      · have hU : U.carrier = A.carrier := by
          ext x
          cases x with
          | zero =>
            constructor
            · intro _; exact Set.mem_singleton_iff.mpr rfl
            · intro _; exact hzero
          | one =>
            constructor
            · intro hx; exact (hone hx).elim
            · intro hx
              have : DiscreteBool.one = DiscreteBool.zero := Set.mem_singleton_iff.mp hx
              cases this
        rw [ContValuation.congr_carrier μ.1 hU, ContValuation.congr_carrier ν.1 hU, hAeq]
      · have hU : U.carrier = B.carrier := by
          ext x
          cases x with
          | zero =>
            constructor
            · intro hx; exact (hzero hx).elim
            · intro hx
              have : DiscreteBool.zero = DiscreteBool.one := Set.mem_singleton_iff.mp hx
              cases this
          | one =>
            constructor
            · intro _; exact Set.mem_singleton_iff.mpr rfl
            · intro _; exact hone
        rw [ContValuation.congr_carrier μ.1 hU, ContValuation.congr_carrier ν.1 hU, hBeq]
      · have hU : U.carrier = ∅ := by
          ext x
          cases x with
          | zero =>
            constructor
            · intro hx; exact (hzero hx).elim
            · intro hx; cases hx
          | one =>
            constructor
            · intro hx; exact (hone hx).elim
            · intro hx; cases hx
        rw [μ.1.strict U hU, ν.1.strict U hU]
    refine Subtype.ext ?_
    exact le_antisymm (fun U => (agree U).le) (fun U => (agree U).ge)
  let f : ℕ → ProbValuation DiscreteBool := fun n =>
    DiscreteBool.bernoulli (ENNReal.ofReal (1 / ((n : ℝ) + 1))) <| by
      rw [ENNReal.ofReal_le_one]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_one hpos]
      linarith
  have hinj : Function.Injective f := by
    intro n m hnm
    have hval (k : ℕ) :
        (f k).1 (DiscreteBool.scott {DiscreteBool.zero}) =
          ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      DiscreteBool.bernoulli_zero _ _
    have heqR : ENNReal.ofReal (1 / ((n : ℝ) + 1)) =
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      rw [← hval n, ← hval m, hnm]
    have heqr : (1 : ℝ) / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) :=
      (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 heqR
    rw [one_div, one_div] at heqr
    have hsum : (n : ℝ) + 1 = (m : ℝ) + 1 := by
      simpa [inv_inv] using congrArg Inv.inv heqr
    have hcast : (n : ℝ) = (m : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hantiD : ∀ {a b : ProbValuation DiscreteBool}, a ≤ b → a = b := hanti
  exact not_isFSDomain_of_infinite_antichain hantiD (Infinite.of_injective f hinj)

end GoubaultLarrecq21
