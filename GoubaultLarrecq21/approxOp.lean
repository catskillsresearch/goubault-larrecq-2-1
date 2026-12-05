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

-- Directed-limit proofs are kernel-heavy; the default budget times out while checking them.
set_option maxHeartbeats 4000000

namespace GoubaultLarrecq21

/-- Approximating operator `Q(μ)` (passs1 Layer 5.2). -/
noncomputable def approxOp {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    (rawTerm P p hg μ S.1).add
      (ContValuation.smul (ENNReal.ofReal (kappa P p μ S.1)) (dirac (P.h S.1 S.2)))

namespace approxOp

/-- **Subgoal** (approxOp): finite sums of nonnegative `ofReal` values. -/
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

/-- **Subgoal** (approxOp): monotonicity of `Q` under an upward move. -/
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
/-- **Subgoal** (tendsto_along_directed): finite sums preserve filter limits. -/
theorem tendsto_on_finset_sum {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {t : Finset ι} {f : ι → α → β} {g : ι → β} {l : Filter α}
    (h : ∀ i ∈ t, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x => ∑ i ∈ t, f i x) l (nhds (∑ i ∈ t, g i)) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Subgoal** (tendsto_along_directed): evaluation converges to the directed supremum. -/
theorem eval_tendsto {D : Type*} [Dcpo D] {s : Set (ContValuation D)}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => (ν : ContValuation D) U) Filter.atTop
      (nhds (Dcpo.dSup s hne hdir U)) := by
  have hsup : Dcpo.dSup s hne hdir U = ⨆ ν : s, (ν : ContValuation D) U := rfl
  have hmono : Monotone fun ν : s => (ν : ContValuation D) U :=
    fun a b hab => hab U
  rw [hsup]
  simpa using tendsto_atTop_isLUB hmono
    (isLUB_iSup (f := fun ν : s => (ν : ContValuation D) U))

/-- **Subgoal** (tendsto_along_directed): `rawTerm` as a continuous function of cell masses. -/
theorem rawTerm_apply_eq {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D)
    (S : Finset D) (U : ScottOpen D) :
    rawTerm P p hg μ S U =
      ENNReal.ofReal ((1 - eta P p) * wTent p (μ (P.A S))) *
        (μ (ScottOpen.inter (P.A S) (ScottOpen.preimage (f ∘ f) hg U)) -
          μ (ScottOpen.inter (P.B S) (ScottOpen.preimage (f ∘ f) hg U))) := by
  classical
  by_cases hfin : μ (P.A S) < ENNReal.ofReal p.K
  · rw [rawTerm.apply_of_lt_K P p hg μ S hfin U]
    congr 1
  · have hw : wTent p (μ (P.A S)) = 0 :=
      wTent.eq_zero_of_ofReal_K_le p (le_of_not_gt hfin)
    rw [hw, mul_zero, ENNReal.ofReal_zero, zero_mul]
    dsimp only [rawTerm]
    rw [dite_eq_right hfin]
    simp [ContValuation.zero]

/-- **Subgoal** (tendsto_along_directed): `rawTerm` converges along a directed net. -/
theorem rawTerm_tendsto {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (S : Finset D) (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => rawTerm P p hg ν.1 S U) Filter.atTop
      (nhds (rawTerm P p hg (Dcpo.dSup s hne hdir) S U)) := by
  classical
  set μsup := Dcpo.dSup s hne hdir
  refine (Filter.tendsto_congr (fun ν : s => rawTerm_apply_eq P p hg ν.1 S U)).mpr ?_
  rw [rawTerm_apply_eq P p hg μsup S U]
  set pre := ScottOpen.preimage (f ∘ f) hg U
  by_cases htop : μsup (P.A S) = ⊤
  · have hwSup : wTent p (μsup (P.A S)) = 0 :=
      wTent.eq_zero_of_ofReal_K_le p (htop.symm ▸ le_top)
    rw [hwSup, mul_zero, ENNReal.ofReal_zero, zero_mul]
    have hr : Filter.Tendsto (fun ν : s => ν.1 (P.A S)) Filter.atTop (nhds ⊤) := by
      simpa [μsup, htop] using eval_tendsto hne hdir (P.A S)
    have hev : ∀ᶠ ν : s in Filter.atTop, ↑(Real.toNNReal p.K) < ν.1 (P.A S) :=
      (ENNReal.tendsto_nhds_top_iff_nnreal.mp hr) (Real.toNNReal p.K)
    refine (Filter.tendsto_congr' ?_).mpr tendsto_const_nhds
    filter_upwards [hev] with ν hν
    have hw : wTent p (ν.1 (P.A S)) = 0 :=
      wTent.eq_zero_of_ofReal_K_le p (le_of_lt (by
        simpa [ENNReal.ofNNReal_toNNReal] using hν))
    simp [hw]
  · have hr : Filter.Tendsto (fun ν : s => ν.1 (P.A S)) Filter.atTop
        (nhds (μsup (P.A S))) := eval_tendsto hne hdir (P.A S)
    have hα : Filter.Tendsto (fun ν : s => ν.1 (ScottOpen.inter (P.A S) pre)) Filter.atTop
        (nhds (μsup (ScottOpen.inter (P.A S) pre))) :=
      eval_tendsto hne hdir (ScottOpen.inter (P.A S) pre)
    have hβ : Filter.Tendsto (fun ν : s => ν.1 (ScottOpen.inter (P.B S) pre)) Filter.atTop
        (nhds (μsup (ScottOpen.inter (P.B S) pre))) :=
      eval_tendsto hne hdir (ScottOpen.inter (P.B S) pre)
    have hαfin : μsup (ScottOpen.inter (P.A S) pre) ≠ ⊤ :=
      ne_top_of_le_ne_top htop (μsup.mono _ _ Set.inter_subset_left)
    have hsub : Filter.Tendsto
        (fun ν : s =>
          ν.1 (ScottOpen.inter (P.A S) pre) - ν.1 (ScottOpen.inter (P.B S) pre))
        Filter.atTop
        (nhds (μsup (ScottOpen.inter (P.A S) pre) -
          μsup (ScottOpen.inter (P.B S) pre))) :=
      ENNReal.Tendsto.sub hα hβ (Or.inl hαfin)
    have hw : Filter.Tendsto (fun ν : s => wTent p (ν.1 (P.A S))) Filter.atTop
        (nhds (wTent p (μsup (P.A S)))) :=
      ((wTent.continuous p).tendsto (μsup (P.A S))).comp hr
    have hcoeff : Filter.Tendsto
        (fun ν : s => ENNReal.ofReal ((1 - eta P p) * wTent p (ν.1 (P.A S))))
        Filter.atTop
        (nhds (ENNReal.ofReal ((1 - eta P p) * wTent p (μsup (P.A S))))) :=
      ENNReal.tendsto_ofReal (Filter.Tendsto.const_mul (1 - eta P p) hw)
    change Filter.Tendsto
      (fun ν : s => ENNReal.ofReal ((1 - eta P p) * wTent p (ν.1 (P.A S))) *
        (ν.1 (ScottOpen.inter (P.A S) pre) - ν.1 (ScottOpen.inter (P.B S) pre)))
      Filter.atTop
      (nhds (ENNReal.ofReal ((1 - eta P p) * wTent p (μsup (P.A S))) *
        (μsup (ScottOpen.inter (P.A S) pre) - μsup (ScottOpen.inter (P.B S) pre))))
    exact ENNReal.Tendsto.mul hcoeff
      (Or.inr (ne_top_of_le_ne_top hαfin tsub_le_self)) hsub (Or.inr ENNReal.ofReal_ne_top)

/-- **Subgoal** (tendsto_along_directed): buffer term converges along a directed net. -/
theorem kappa_term_tendsto {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) {s : Set (ContValuation D)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) (S : Finset D) (hS : S ∈ P.R) (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => ENNReal.ofReal (kappa P p ν.1 S) * dirac (P.h S hS) U)
      Filter.atTop
      (nhds (ENNReal.ofReal (kappa P p (Dcpo.dSup s hne hdir) S) * dirac (P.h S hS) U)) := by
  classical
  set μsup := Dcpo.dSup s hne hdir
  have hκ (ν : ContValuation D) :
      kappa P p ν S =
        (1 - eta P p) * (psiBuf p (ν (P.A S)) +
          ∑ T ∈ P.R.filter (fun T => S ⊂ T), FPlus p (ν (P.A S)) (ν (P.A T))) := by
    unfold kappa
    rfl
  rw [hκ μsup]
  have hpoint (ν : s) :
      ENNReal.ofReal (kappa P p ν.1 S) * dirac (P.h S hS) U =
        ENNReal.ofReal ((1 - eta P p) * (psiBuf p (ν.1 (P.A S)) +
          ∑ T ∈ P.R.filter (fun T => S ⊂ T),
            FPlus p (ν.1 (P.A S)) (ν.1 (P.A T)))) * dirac (P.h S hS) U := by
    rw [hκ ν.1]
  refine (Filter.tendsto_congr hpoint).mpr ?_
  set J := P.R.filter (fun T => S ⊂ T)
  have hmass (T : Finset D) :
      Filter.Tendsto (fun ν : s => ν.1 (P.A T)) Filter.atTop (nhds (μsup (P.A T))) :=
    eval_tendsto hne hdir (P.A T)
  have hψ : Filter.Tendsto (fun ν : s => psiBuf p (ν.1 (P.A S))) Filter.atTop
      (nhds (psiBuf p (μsup (P.A S)))) :=
    ((psiBuf.continuous p).tendsto (μsup (P.A S))).comp (hmass S)
  have hsum : Filter.Tendsto
      (fun ν : s => ∑ T ∈ J, FPlus p (ν.1 (P.A S)) (ν.1 (P.A T))) Filter.atTop
      (nhds (∑ T ∈ J, FPlus p (μsup (P.A S)) (μsup (P.A T)))) :=
    tendsto_on_finset_sum fun T _ =>
      ((FPlus.continuous p).tendsto (μsup (P.A S), μsup (P.A T))).comp
        ((hmass S).prodMk_nhds (hmass T))
  have hscale : Filter.Tendsto
      (fun ν : s => (1 - eta P p) *
        (psiBuf p (ν.1 (P.A S)) + ∑ T ∈ J, FPlus p (ν.1 (P.A S)) (ν.1 (P.A T))))
      Filter.atTop
      (nhds ((1 - eta P p) *
        (psiBuf p (μsup (P.A S)) + ∑ T ∈ J, FPlus p (μsup (P.A S)) (μsup (P.A T))))) :=
    Filter.Tendsto.const_mul (1 - eta P p) (hψ.add hsum)
  have hdirac : dirac (P.h S hS) U ≠ ⊤ := by
    rw [dirac.apply_eq]
    split_ifs <;> simp
  change Filter.Tendsto
      (fun ν : s => ENNReal.ofReal ((1 - eta P p) *
          (psiBuf p (ν.1 (P.A S)) + ∑ T ∈ J, FPlus p (ν.1 (P.A S)) (ν.1 (P.A T)))) *
        dirac (P.h S hS) U)
      Filter.atTop
      (nhds (ENNReal.ofReal ((1 - eta P p) *
          (psiBuf p (μsup (P.A S)) + ∑ T ∈ J, FPlus p (μsup (P.A S)) (μsup (P.A T)))) *
        dirac (P.h S hS) U))
  exact ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hscale) (Or.inr hdirac)

/-- **Subgoal** (tendsto_along_directed): `Q` converges along every directed net in `V(D)`. -/
theorem tendsto_along_directed {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f))
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => approxOp P p hg ν.1 U) Filter.atTop
      (nhds (approxOp P p hg (Dcpo.dSup s hne hdir) U)) := by
  classical
  simp_rw [apply]
  exact tendsto_on_finset_sum fun S _ =>
    (rawTerm_tendsto P p hg hne hdir S.1 U).add (kappa_term_tendsto P p hne hdir S.1 S.2 U)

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

/-- **Subgoal** (mono): `Q` is monotone on all of `V(D)` (passs1 Layer 6.4 Stage 2). -/
theorem mono {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    Monotone (approxOp P p hg) := by
  intro μ ν hμν
  obtain ⟨s, hne, hsmem, hdir, hlub⟩ := IsSimpleValuation.wayBelow_basis μ
  have hsup : Dcpo.dSup s hne hdir = μ :=
    IsLUB.unique (Dcpo.isLUB_dSup s hne hdir) hlub
  haveI : Nonempty s := hne.to_subtype
  haveI : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  haveI : Filter.NeBot (Filter.atTop : Filter s) := directed_subtype_atTop_neBot hne hdir
  intro U
  have htend : Filter.Tendsto (fun σ : s => approxOp P p hg σ.1 U) Filter.atTop
      (nhds (approxOp P p hg μ U)) := by
    simpa [hsup] using tendsto_along_directed P p hg hne hdir U
  have hev : ∀ᶠ σ : s in Filter.atTop, approxOp P p hg σ.1 U ≤ approxOp P p hg ν U :=
    Filter.Eventually.of_forall fun σ => by
      exact mono_of_simple_wayBelow P p hEta hg (hsmem σ.1 σ.2).1
        (WayBelow.trans_le (hsmem σ.1 σ.2).2 hμν) U
  exact le_of_tendsto htend hev

end approxOp

end GoubaultLarrecq21