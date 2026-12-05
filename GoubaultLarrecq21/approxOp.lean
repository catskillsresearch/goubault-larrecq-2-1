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
public import GoubaultLarrecq21.atomAddUpdates
public import GoubaultLarrecq21.upwardMoveUpdates
public import GoubaultLarrecq21.cellSelfTaperLe
public import GoubaultLarrecq21.component6ElementaryTransport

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

private theorem finset_sum_ofReal {ι} (t : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ t, 0 ≤ f i) :
    ∑ i ∈ t, ENNReal.ofReal (f i) = ENNReal.ofReal (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp [ENNReal.ofReal_zero]
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hsumm : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf'
    rw [Finset.sum_insert ha, ih hf', ← ENNReal.ofReal_add hfa hsumm, Finset.sum_insert ha]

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
    approxOp P p hg μ U = ENNReal.ofReal ((1 - eta P p) * approxOpReal P p hg μ U) := by
  classical
  set τ := 1 - eta P p
  have hτpos : 0 < τ := eta.one_sub_pos P p hEta
  have hτ₀ : 0 ≤ τ := le_of_lt hτpos
  rw [apply]
  dsimp [approxOpReal]
  have hcell :
      ∀ (V : { x // x ∈ P.R }),
        rawTerm P p hg μ V.1 U + ENNReal.ofReal (kappa P p μ V.1) * dirac (P.h V.1 V.2) U =
          ENNReal.ofReal (τ * (wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
            psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U +
            (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
              indReal (P.h V.1 V.2) U)) := by
    intro V
    set r := μ (P.A V.1)
    have hAfin : r < ⊤ :=
      lt_of_le_of_lt (μ.mono (P.A V.1) (ScottOpen.univ D) fun _ _ => Set.mem_univ _) hfin
    set w := wTent p r
    set ψ := psiBuf p r
    set Fsum := ∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p r (μ (P.A W))
    set m := cellPushReal P hg μ V.1 U
    set d := indReal (P.h V.1 V.2) U
    set realV := w * m + ψ * d + Fsum * d
    have hw₀ : 0 ≤ w := wTent.nonneg p r
    have hm₀ : 0 ≤ m := cellPushReal.nonneg P hg hfin V.1 U
    have hψ₀ : 0 ≤ ψ := (psiBuf.bound p r).1
    have hF₀ : 0 ≤ Fsum := Finset.sum_nonneg fun W _ => (FPlus.bound p _ _).1
    have hd₀ : 0 ≤ d := indReal.nonneg _ _
    have hbuf₀ : 0 ≤ ψ + Fsum := add_nonneg hψ₀ hF₀
    have hreal₀ : 0 ≤ realV := by
      dsimp [realV]
      nlinarith [mul_nonneg hw₀ hm₀, mul_nonneg hbuf₀ hd₀]
    by_cases hK : r < ENNReal.ofReal p.K
    · have hτw : 0 ≤ τ * w := mul_nonneg hτ₀ hw₀
      have hτbuf : 0 ≤ τ * (ψ + Fsum) := mul_nonneg hτ₀ hbuf₀
      have hwm : 0 ≤ τ * w * m := mul_nonneg hτw hm₀
      have hbd : 0 ≤ τ * (ψ + Fsum) * d := mul_nonneg hτbuf hd₀
      rw [rawTerm.apply_of_lt_K P p hg μ V.1 hK U, kappa]
      rw [cellPushReal.pushforward_eq_ofReal P hg μ V.1 hAfin U, indReal.dirac_apply_eq]
      rw [← ENNReal.ofReal_mul hτw, ← ENNReal.ofReal_mul hτbuf, ← ENNReal.ofReal_add hwm hbd]
      congr 1
      dsimp [realV]
      ring
    · have hKle : ENNReal.ofReal p.K ≤ r := le_of_not_gt hK
      have hw : w = 0 := wTent.eq_zero_of_ofReal_K_le p hKle
      have hτbuf : 0 ≤ τ * (ψ + Fsum) := mul_nonneg hτ₀ hbuf₀
      have hbd : 0 ≤ τ * (ψ + Fsum) * d := mul_nonneg hτbuf hd₀
      have hK' : ¬ μ (P.A V.1) < ENNReal.ofReal p.K := hK
      dsimp [rawTerm]
      simp only [hK', ↓reduceIte, ContValuation.zero, zero_add]
      dsimp [kappa, eta]
      have hp : 0 ≤ (1 - ↑(P.R.card) ^ 2 * p.b) * (ψ + Fsum) := by simpa [eta, τ] using hτbuf
      rw [indReal.dirac_apply_eq, zero_add]
      calc ENNReal.ofReal ((1 - ↑(P.R.card) ^ 2 * p.b) * (ψ + Fsum)) * ENNReal.ofReal d
          _ = ENNReal.ofReal (((1 - ↑(P.R.card) ^ 2 * p.b) * (ψ + Fsum)) * d) :=
            (ENNReal.ofReal_mul hp).symm
          _ = ENNReal.ofReal (τ * realV) :=
            congrArg ENNReal.ofReal (by
              have hτeq : (1 - ↑(P.R.card) ^ 2 * p.b) = τ := by dsimp [τ, eta]
              have hrv : realV = (ψ + Fsum) * d := by
                dsimp [realV, m]
                nlinarith [hw]
              calc ((1 - ↑(P.R.card) ^ 2 * p.b) * (ψ + Fsum)) * d
                  _ = τ * (ψ + Fsum) * d := by rw [hτeq]
                  _ = τ * realV := by rw [hrv, mul_assoc])
  have hterm₀ :
      ∀ (V : { x // x ∈ P.R }),
        0 ≤ τ * (wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
          psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U +
          (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
            indReal (P.h V.1 V.2) U) := by
    intro V
    have hw₀ : 0 ≤ wTent p (μ (P.A V.1)) := wTent.nonneg p _
    have hm₀ : 0 ≤ cellPushReal P hg μ V.1 U := cellPushReal.nonneg P hg hfin V.1 U
    have hψ₀ : 0 ≤ psiBuf p (μ (P.A V.1)) := (psiBuf.bound p _).1
    have hF₀ : 0 ≤ ∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W)) :=
      Finset.sum_nonneg fun W _ => (FPlus.bound p _ _).1
    have hd₀ : 0 ≤ indReal (P.h V.1 V.2) U := indReal.nonneg _ _
    nlinarith [mul_nonneg hw₀ hm₀, mul_nonneg (add_nonneg hψ₀ hF₀) hd₀]
  calc ∑ _V ∈ P.R.attach,
          (rawTerm P p hg μ _V.1 U + ENNReal.ofReal (kappa P p μ _V.1) * dirac (P.h _V.1 _V.2) U)
      = ∑ _V ∈ P.R.attach,
          ENNReal.ofReal (τ * (wTent p (μ (P.A _V.1)) * cellPushReal P hg μ _V.1 U +
            psiBuf p (μ (P.A _V.1)) * indReal (P.h _V.1 _V.2) U +
            (∑ W ∈ P.R.filter (fun W => _V.1 ⊂ W), FPlus p (μ (P.A _V.1)) (μ (P.A W))) *
              indReal (P.h _V.1 _V.2) U)) :=
        Finset.sum_congr rfl fun V _ => hcell V
    _ = ENNReal.ofReal
          (∑ _V ∈ P.R.attach,
            τ * (wTent p (μ (P.A _V.1)) * cellPushReal P hg μ _V.1 U +
              psiBuf p (μ (P.A _V.1)) * indReal (P.h _V.1 _V.2) U +
              (∑ W ∈ P.R.filter (fun W => _V.1 ⊂ W), FPlus p (μ (P.A _V.1)) (μ (P.A W))) *
                indReal (P.h _V.1 _V.2) U)) := by
      refine finset_sum_ofReal P.R.attach _ fun V _ => hterm₀ V
    _ = ENNReal.ofReal (τ * ∑ _V ∈ P.R.attach,
            (wTent p (μ (P.A _V.1)) * cellPushReal P hg μ _V.1 U +
              psiBuf p (μ (P.A _V.1)) * indReal (P.h _V.1 _V.2) U +
              (∑ W ∈ P.R.filter (fun W => _V.1 ⊂ W), FPlus p (μ (P.A _V.1)) (μ (P.A W))) *
                indReal (P.h _V.1 _V.2) U)) := by
      rw [← Finset.mul_sum]
    _ = ENNReal.ofReal ((1 - eta P p) * approxOpReal P p hg μ U) := by simp [τ, approxOpReal]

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
/-- **Subgoal** (mono): open tip — body contains `sorry`. -/

theorem mono {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    Monotone (approxOp P p hg) := sorry

/-- **Subgoal** (approxOp): monotonicity of `Q` under atom addition `μ' = μ + q δ_y`. -/
theorem mono_atom_add {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {y : D} (hadd : ∀ U, μ' U = μ U + (q : ℝ≥0∞) * dirac y U) :
    approxOp P p hg μ ≤ approxOp P p hg μ' := by
  classical
  intro U
  rw [eq_ofReal_of_finite P p hEta hg hfin U, eq_ofReal_of_finite P p hEta hg hfin' U]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (eta.one_sub_pos P p hEta))
  obtain ⟨hr_le, hcell_le⟩ := atom_add_updates P hg hfin hfin' hadd U
  dsimp [approxOpReal]
  refine Finset.sum_le_sum fun V _ => ?_
  set S : Finset D := V.1
  have hS : S ∈ P.R := V.2
  have hr_fin : μ (P.A S) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (μ.mono _ _ fun _ _ => Set.mem_univ _) hfin)
  have hr'_fin : μ' (P.A S) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (μ'.mono _ _ fun _ _ => Set.mem_univ _) hfin')
  have h1 :
      wTent p (μ (P.A S)) * cellPushReal P hg μ S U +
          psiBuf p (μ (P.A S)) * indReal (P.h S hS) U ≤
        wTent p (μ' (P.A S)) * cellPushReal P hg μ' S U +
          psiBuf p (μ' (P.A S)) * indReal (P.h S hS) U := by
    have hst :=
      cell_self_taper_le p (ENNReal.toReal_nonneg : 0 ≤ (μ (P.A S)).toReal)
        (ENNReal.toReal_mono hr'_fin (hr_le S))
        (cellPushReal.bounds P hg (μ := μ) (hfin := hfin) (V := S) (hV := hS) U).1
        (indReal.nonneg (P.h S hS) U)
        (cellPushReal.bounds P hg (μ := μ) (hfin := hfin) (V := S) (hV := hS) U).2
    have hst' :
        wTent p (μ (P.A S)) * cellPushReal P hg μ S U +
            psiBuf p (μ (P.A S)) * indReal (P.h S hS) U ≤
          wTent p (μ' (P.A S)) * cellPushReal P hg μ S U +
            psiBuf p (μ' (P.A S)) * indReal (P.h S hS) U := by
      simpa [ENNReal.ofReal_toReal hr_fin, ENNReal.ofReal_toReal hr'_fin] using hst
    have hnew :
        wTent p (μ' (P.A S)) * cellPushReal P hg μ S U ≤
          wTent p (μ' (P.A S)) * cellPushReal P hg μ' S U :=
      mul_le_mul_of_nonneg_left (hcell_le S) (wTent.nonneg p _)
    linarith
  have h2 :
      (∑ W ∈ P.R.filter (fun W => S ⊂ W), FPlus p (μ (P.A S)) (μ (P.A W))) *
          indReal (P.h S hS) U ≤
        (∑ W ∈ P.R.filter (fun W => S ⊂ W), FPlus p (μ' (P.A S)) (μ' (P.A W))) *
          indReal (P.h S hS) U := by
    refine mul_le_mul_of_nonneg_right ?_ (indReal.nonneg (P.h S hS) U)
    exact Finset.sum_le_sum fun W _ => FPlus.mono p (hr_le S) (hr_le W)
  linarith

theorem mono_upward_move {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ μ' : ContValuation D}
    (hfin : μ (ScottOpen.univ D) < ⊤) (hfin' : μ' (ScottOpen.univ D) < ⊤)
    {q : NNReal} {x y : D} (hxy : x ≤ y)
    (hmove : ∀ U, μ' U + (q : ℝ≥0∞) * dirac x U = μ U + (q : ℝ≥0∞) * dirac y U) :
    approxOp P p hg μ ≤ approxOp P p hg μ' := by
  classical
  intro U
  rw [eq_ofReal_of_finite P p hEta hg hfin U, eq_ofReal_of_finite P p hEta hg hfin' U]
  refine ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (eta.one_sub_pos P p hEta))
  have hsub : P.k x ⊆ P.k y := P.k_mono hxy
  rcases eq_or_lt_of_le hsub with heq | hlt
  · obtain ⟨hr_eq, hcell_le⟩ := upward_move_updates_eq P hg hfin hfin' hxy heq hmove U
    dsimp [approxOpReal]
    refine Finset.sum_le_sum fun V _ => ?_
    rw [hr_eq V.1]
    have h1 : wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U ≤
        wTent p (μ (P.A V.1)) * cellPushReal P hg μ' V.1 U :=
      mul_le_mul_of_nonneg_left (hcell_le V.1) (wTent.nonneg p _)
    have h2 : ∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W)) =
        ∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ' (P.A W)) :=
      Finset.sum_congr rfl fun W _ => by rw [hr_eq W]
    have hψ : psiBuf p (μ (P.A V.1)) = psiBuf p (μ' (P.A V.1)) := by rw [hr_eq V.1]
    rw [hψ, h2]
    linarith
  · exact approxOpReal.mono_upward_ssubset P p hg hfin hfin' hxy hlt hmove U

/-- **Subgoal** (approxOp): monotonicity of `Q` on finite simple valuations (passs1 Layer 6.2). -/
theorem mono_simple {D : Type*} [ContinuousDcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hEta : eta P p < 1 / 2) (hg : ScottContinuous (f ∘ f))
    {μ ν : ContValuation D} (hμ : IsSimpleValuation μ) (hν : IsSimpleValuation ν)
    (hle : μ ≤ ν) :
    approxOp P p hg μ ≤ approxOp P p hg ν := by
  obtain ⟨N, seq, h0, hN, hsimp, hstep⟩ := component6_elementary_transport hμ hν hle
  suffices ∀ k : ℕ, (hk : k ≤ N) → approxOp P p hg (seq 0) ≤ approxOp P p hg (seq ⟨k, Nat.lt_succ_of_le hk⟩) by
    rw [← h0, ← hN]
    exact this N le_rfl
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    have hprev := ih hk'
    have hfin1 := IsSimpleValuation.total_lt_top (hsimp ⟨k, Nat.lt_succ_of_le hk'⟩)
    have hfin2 := IsSimpleValuation.total_lt_top (hsimp ⟨k + 1, Nat.lt_succ_of_le hk⟩)
    have hnext :
        approxOp P p hg (seq ⟨k, Nat.lt_succ_of_le hk'⟩) ≤
          approxOp P p hg (seq ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
      rcases hstep ⟨k, Nat.lt_of_succ_le hk⟩ with ⟨q, y, hadd⟩ | ⟨q, x, y, hxy, hmove⟩
      · exact mono_atom_add P p hEta hg hfin1 hfin2 hadd
      · exact mono_upward_move P p hEta hg hfin1 hfin2 hxy hmove
    exact hprev.trans hnext
/-- **Subgoal** (tendsto_along_directed): open tip — body contains `sorry`. -/

theorem tendsto_along_directed {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => approxOp P p hg ν.1 U) Filter.atTop
      (nhds (approxOp P p hg (Dcpo.dSup s hne hdir) U)) := sorry

/-- **Subgoal** (approxOp): `σ` simple and `σ ≪ μ` implies `Q(σ) ≤ Q(μ)` (passs1 Layer 6.4 Stage 1). -/
theorem mono_of_simple_wayBelow {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) {σ μ : ContValuation D}
    (hσ : IsSimpleValuation σ) (hwb : σ ≪ μ) :
    approxOp P p hg σ ≤ approxOp P p hg μ := by
  obtain ⟨s, hne, hsmem, hdir, hlub⟩ := IsSimpleValuation.wayBelow_basis μ
  have hsup : Dcpo.dSup s hne hdir = μ :=
    IsLUB.unique (Dcpo.isLUB_dSup s hne hdir) hlub
  haveI : Nonempty s := hne.to_subtype
  haveI : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  haveI := directed_subtype_atTop_neBot hne hdir
  obtain ⟨τ₀, hτ₀s, hστ₀⟩ := hwb s hne hdir (le_of_eq hsup.symm)
  intro U
  have htend : Filter.Tendsto (fun τ : s => approxOp P p hg τ.1 U) Filter.atTop
      (nhds (approxOp P p hg μ U)) := by
    simpa [hsup] using tendsto_along_directed P p hg hne hdir U
  have hev : ∀ᶠ τ : s in Filter.atTop, approxOp P p hg σ U ≤ approxOp P p hg τ.1 U := by
    rw [Filter.eventually_atTop]
    refine ⟨⟨τ₀, hτ₀s⟩, fun τ hτ => ?_⟩
    exact mono_simple P p hEta hg hσ (hsmem τ.1 τ.2).1 (hστ₀.trans hτ) U
  exact ge_of_tendsto htend hev

end approxOp

end GoubaultLarrecq21