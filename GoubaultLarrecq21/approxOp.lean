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
public import GoubaultLarrecq21.anchorBound
public import GoubaultLarrecq21.approxOpReal
public import GoubaultLarrecq21.component3PushforwardSum

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Approximating operator `Q(μ)` (passs1 Layer 5.2). -/
noncomputable def approxOp {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    (rawTerm P p hg μ S.1).add
      (ContValuation.smul (ENNReal.ofReal (kappa P p μ S.1)) (dirac (P.h S.1 S.2)))

namespace approxOp

/-- **Subgoal** (approxOp): Dirac evaluation is nonnegative. -/
lemma dirac_apply_nonneg {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    0 ≤ dirac x U := by
  dsimp [dirac]
  split_ifs <;> norm_num

/-- **Subgoal** (approxOp): evaluation formula (passs1 `approxOp_apply`). -/
theorem apply {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) :
    approxOp P p hg μ U =
      ∑ S ∈ P.R.attach,
        (rawTerm P p hg μ S.1 U + ENNReal.ofReal (kappa P p μ S.1) * dirac (P.h S.1 S.2) U) := by
  unfold approxOp
  exact ContValuation.finsetSum_apply _ _ U

/-- **Subgoal** (approxOp): raw terms sum below `Q` (passs1 `approxOp_ge_sum_rawTerm`). -/
theorem ge_sum_rawTerm {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) :
    ∑ S ∈ P.R, rawTerm P p hg μ S U ≤ approxOp P p hg μ U := by
  calc ∑ S ∈ P.R, rawTerm P p hg μ S U
      = ∑ S ∈ P.R.attach, rawTerm P p hg μ S.1 U :=
        (Finset.sum_attach P.R fun S => rawTerm P p hg μ S U).symm
    _ ≤ ∑ S ∈ P.R.attach,
          (rawTerm P p hg μ S.1 U + ENNReal.ofReal (kappa P p μ S.1) * dirac (P.h S.1 S.2) U) := by
        refine Finset.sum_le_sum fun S _ => le_add_of_nonneg_right ?_
        exact mul_nonneg zero_le (dirac_apply_nonneg (P.h S.1 S.2) U)
    _ = approxOp P p hg μ U := (apply P p hg μ U).symm

/-- **Subgoal** (approxOp): `Q(μ) ≤ τ(μ)` (passs1 `approxOp_le_anchorBound`). -/
theorem le_anchorBound {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) :
    approxOp P p hg μ ≤ anchorBound P p μ := by
  intro U
  simp only [approxOp, anchorBound, ContValuation.finsetSum_apply]
  refine Finset.sum_le_sum fun S _ => ?_
  change rawTerm P p hg μ S.1 U + ENNReal.ofReal (kappa P p μ S.1) * dirac (P.h S.1 S.2) U ≤
    ENNReal.ofReal (rawCoeff P p μ S.1 + kappa P p μ S.1) * dirac (P.h S.1 S.2) U
  rw [ENNReal.ofReal_add (rawCoeff.nonneg P p hEta μ S.1) (kappa.nonneg P p hEta μ S.1), add_mul]
  exact add_le_add_left (rawTerm.le_anchor P p hEta hg μ S.1 S.2 U) _

/-- **Subgoal** (approxOp): capacity bound (passs1 `approxOp_le_capacity`). -/
theorem le_capacity {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D)
    (U : ScottOpen D) :
    approxOp P p hg μ U ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U :=
  (le_anchorBound P p hEta hg μ U).trans (anchorBound.le_capacity P p hEta μ U)

/-- **Subgoal** (approxOp): finite-real formula (passs1 `approxOp_eq_ofReal_of_finite`). -/
theorem eq_ofReal_of_finite {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ : ContValuation D} (hfin : μ (ScottOpen.univ D) < ⊤) (U : ScottOpen D) :
    approxOp P p hg μ U = ENNReal.ofReal ((1 - eta P p) * approxOpReal P p hg μ U) := sorry

/-- **Subgoal** (approxOp): plateau lower bound (passs1 `approxOp_ge_on_plateau`). -/
theorem ge_on_plateau {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hg : ScottContinuous (f ∘ f))
    (ν : ContValuation D) (hfinD : ν (ScottOpen.univ D) < ⊤)
    (hupper : ∀ S ∈ P.R, ν (P.A S) < ENNReal.ofReal p.K0)
    (hlower : ∀ S ∈ P.R, ν (P.A S) = 0 ∨ ENNReal.ofReal p.a1 ≤ ν (P.A S))
    (U : ScottOpen D) :
    ENNReal.ofReal (1 - eta P p) * pushforward (f ∘ f) hg ν U ≤
      approxOp P p hg ν U := by
  classical
  rw [← component3_pushforward_sum P ν hfinD hg U, Finset.mul_sum]
  refine (Finset.sum_le_sum fun S hS => ?_).trans (ge_sum_rawTerm P p hg ν U)
  have hcell_fin : ν (P.A S) < ⊤ :=
    lt_of_le_of_lt (ν.mono (P.A S) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfinD
  have hfinK : ν (P.A S) < ENNReal.ofReal p.K :=
    lt_trans (hupper S hS) ((ENNReal.ofReal_lt_ofReal_iff p.K_pos).mpr p.K0_lt_K)
  rw [rawTerm.apply_of_lt_K P p hg ν S hfinK U]
  rcases hlower S hS with hzero | hge_a1
  · have hcell0 :
        pushforward (f ∘ f) hg (cellVal P ν S hcell_fin) U = 0 := by
      dsimp [pushforward]
      apply nonpos_iff_eq_zero.mp
      dsimp [cellVal, diffVal]
      rw [← hzero]
      exact cellVal.le_A P ν S hcell_fin (ScottOpen.preimage (f ∘ f) hg U)
    rw [hcell0, mul_zero]
    exact bot_le
  · have hw1 : wTent p (ν (P.A S)) = 1 :=
      wTent.eq_one_on_plateau p hge_a1 (le_of_lt (hupper S hS))
    rw [hw1, mul_one]

theorem mono {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    Monotone (approxOp P p hg) := sorry

theorem mono_simple {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ ν : ContValuation D} (hμ : IsSimpleValuation μ) (hν : IsSimpleValuation ν)
    (hle : μ ≤ ν) :
    approxOp P p hg μ ≤ approxOp P p hg ν := sorry

theorem mono_atom_add {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {y : D} (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U) :
    approxOp P p hg μ ≤ approxOp P p hg μ' := sorry

theorem mono_upward_move {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) :
    approxOp P p hg μ ≤ approxOp P p hg μ' := sorry

theorem mono_of_simple_wayBelow {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) {σ μ : ContValuation D}
    (hσ : IsSimpleValuation σ) (hwb : σ ≪ μ) :
    approxOp P p hg σ ≤ approxOp P p hg μ := sorry

theorem tendsto_along_directed {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => approxOp P p hg ν.1 U) Filter.atTop
      (nhds (approxOp P p hg (Dcpo.dSup s hne hdir) U)) := sorry

end approxOp

end GoubaultLarrecq21