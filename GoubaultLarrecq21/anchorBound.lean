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
public import GoubaultLarrecq21.anchorCoeff
public import GoubaultLarrecq21.coeffMax
public import GoubaultLarrecq21.activeProfiles
public import GoubaultLarrecq21.component3Telescoping

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Anchor upper bound `τ(μ) = ∑_{S ∈ R} c_S(μ) δ_{h_S}` (passs1 Layer 5.2). -/
noncomputable def anchorBound {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) : ContValuation D :=
  ContValuation.finsetSum P.R.attach fun S =>
    ContValuation.smul (ENNReal.ofReal (anchorCoeff P p μ S.1)) (dirac (P.h S.1 S.2))

namespace anchorBound

/-- **Subgoal** (anchorBound): evaluation formula (passs1 finset-sum specialization). -/
theorem apply {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (U : ScottOpen D) :
    anchorBound P p μ U =
      ∑ S ∈ P.R.attach,
        ENNReal.ofReal (anchorCoeff P p μ S.1) * dirac (P.h S.1 S.2) U := by
  dsimp [anchorBound]
  exact ContValuation.finsetSum_apply _ _ U

/-- **Subgoal** (anchorBound): sum over active profiles (passs1 `anchorBound_apply_eq_sum_active`). -/
theorem apply_eq_sum_active {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (μ : ContValuation D) (U : ScottOpen D) :
    anchorBound P p μ U =
      ∑ S ∈ activeProfiles P U, ENNReal.ofReal (anchorCoeff P p μ S) := by
  classical
  haveI : DecidablePred (fun S : { x // x ∈ P.R } => P.h S.1 S.2 ∈ U.carrier) := fun S =>
    Classical.dec _
  set s := P.R.attach.filter (fun S => P.h S.1 S.2 ∈ U.carrier)
  have hterm :
      ∀ S : { x // x ∈ P.R },
        ENNReal.ofReal (anchorCoeff P p μ S.1) * dirac (P.h S.1 S.2) U =
          if P.h S.1 S.2 ∈ U.carrier then ENNReal.ofReal (anchorCoeff P p μ S.1) else 0 := by
    intro S
    by_cases h : P.h S.1 S.2 ∈ U.carrier <;> simp [dirac.apply_eq, h]
  have hinj : Set.InjOn Subtype.val (↑s : Set { x // x ∈ P.R }) := by
    intro a _ b _ h; exact Subtype.ext h
  have hJ : activeProfiles P U = s.image Subtype.val := by
    ext T; simp [activeProfiles, s, Finset.mem_image, Finset.mem_filter, Finset.mem_attach]
  rw [apply, Finset.sum_congr rfl fun S _ => hterm S, ← Finset.sum_filter, hJ,
    Finset.sum_image hinj]

/-- **Subgoal** (anchorBound): capacity bound (passs1 `anchorBound_le_capacity`). -/
theorem le_capacity {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hEta : eta P p < 1 / 2) (μ : ContValuation D) (U : ScottOpen D) :
    anchorBound P p μ U ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U := by
  obtain ⟨W, UW, hJW, hWR, hWup, hUW_eq, hUW_sub, hA_sub⟩ :=
    activeProfiles.upperClosure_props P U
  set J := activeProfiles P U
  have hμUW_le_U : μ UW ≤ μ U := μ.mono _ _ hUW_sub
  by_cases htop : μ UW = ⊤
  · have hU_top : μ U = ⊤ := top_unique (htop ▸ hμUW_le_U)
    have hpos : ENNReal.ofReal (1 - (eta P p) ^ 2) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (eta.one_sub_sq_pos P p hEta))
    rw [hU_top, ENNReal.mul_top hpos]
    exact le_top
  · have hfin : μ UW < ⊤ := lt_top_iff_ne_top.mpr htop
    rw [apply_eq_sum_active P p μ U]
    have hsplit : ∑ S ∈ J, ENNReal.ofReal (anchorCoeff P p μ S) =
        (∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S)) +
        (∑ S ∈ J, ENNReal.ofReal (kappa P p μ S)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      exact ENNReal.ofReal_add (rawCoeff.nonneg P p hEta μ S) (kappa.nonneg P p hEta μ S)
    rw [hsplit]
    have hraw : ∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S) ≤
        ENNReal.ofReal (1 - eta P p) * μ UW := by
      calc ∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S)
          ≤ ∑ S ∈ J, ENNReal.ofReal (1 - eta P p) * (μ (P.A S) - μ (P.B S)) :=
            Finset.sum_le_sum fun S _ => rawCoeff.le_beta P p hEta μ S
        _ = ENNReal.ofReal (1 - eta P p) * ∑ S ∈ J, (μ (P.A S) - μ (P.B S)) := by
            rw [← Finset.mul_sum]
        _ ≤ ENNReal.ofReal (1 - eta P p) * ∑ S ∈ W, (μ (P.A S) - μ (P.B S)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset hJW)
              (le_of_lt (ENNReal.ofReal_pos.mpr (eta.one_sub_pos P p hEta)))
        _ = ENNReal.ofReal (1 - eta P p) * μ UW := by
            rw [component3_telescoping P μ W hWR hWup UW hUW_eq hfin]
    have hkap : ∑ S ∈ J, ENNReal.ofReal (kappa P p μ S) ≤
        ENNReal.ofReal ((1 - eta P p) * eta P p) * μ UW := by
      have hJcard : (J.card : ℝ) ≤ (P.R.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (hJW.trans hWR))
      have h1 : ∑ S ∈ J, ENNReal.ofReal (kappa P p μ S) ≤
          ∑ _S ∈ J, ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) * μ UW := by
        refine Finset.sum_le_sum fun S hSJ => ?_
        exact (kappa.le_linear P p hEta μ (hWR (hJW hSJ))).trans
          (mul_le_mul_of_nonneg_left (μ.mono _ _ (hA_sub S hSJ)) (by positivity))
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
      have hcoeff : (J.card : ℝ≥0∞) * ENNReal.ofReal ((1 - eta P p) * (P.R.card : ℝ) * p.b) ≤
          ENNReal.ofReal ((1 - eta P p) * eta P p) := by
        rw [← ENNReal.ofReal_natCast J.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg J.card)]
        apply ENNReal.ofReal_le_ofReal
        have hnn : 0 ≤ (1 - eta P p) * (P.R.card : ℝ) * p.b :=
          mul_nonneg (mul_nonneg (le_of_lt (eta.one_sub_pos P p hEta)) (Nat.cast_nonneg _))
            (le_of_lt p.hb)
        calc (J.card : ℝ) * ((1 - eta P p) * (P.R.card : ℝ) * p.b)
            ≤ (P.R.card : ℝ) * ((1 - eta P p) * (P.R.card : ℝ) * p.b) :=
              mul_le_mul_of_nonneg_right hJcard hnn
          _ = (1 - eta P p) * eta P p := by unfold eta; ring
      exact h1.trans (mul_le_mul_of_nonneg_right hcoeff zero_le)
    calc (∑ S ∈ J, ENNReal.ofReal (rawCoeff P p μ S)) +
         (∑ S ∈ J, ENNReal.ofReal (kappa P p μ S))
        ≤ ENNReal.ofReal (1 - eta P p) * μ UW +
          ENNReal.ofReal ((1 - eta P p) * eta P p) * μ UW := add_le_add hraw hkap
      _ = (ENNReal.ofReal (1 - eta P p) + ENNReal.ofReal ((1 - eta P p) * eta P p)) * μ UW :=
          (add_mul _ _ _).symm
      _ = ENNReal.ofReal (1 - (eta P p) ^ 2) * μ UW := by
          rw [← ENNReal.ofReal_add (le_of_lt (eta.one_sub_pos P p hEta))
                (mul_nonneg (le_of_lt (eta.one_sub_pos P p hEta)) (eta.nonneg P p))]
          congr 2; ring
      _ ≤ ENNReal.ofReal (1 - (eta P p) ^ 2) * μ U :=
          mul_le_mul_of_nonneg_left hμUW_le_U
            (le_of_lt (ENNReal.ofReal_pos.mpr (eta.one_sub_sq_pos P p hEta)))

end anchorBound

end GoubaultLarrecq21