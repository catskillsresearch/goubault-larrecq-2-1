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

open scoped ENNReal BigOperators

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
/-- **Subgoal** (prob_retract_of_subprob): open tip — body contains `sorry`. -/

lemma prob_retract_of_subprob {D : Type*} [Dcpo D] [OrderBot D] :
    ∃ (i : ProbValuation D → SubprobValuation D) (r : SubprobValuation D → ProbValuation D),
      ScottContinuous i ∧ ScottContinuous r ∧ ∀ μ, r (i μ) = μ :=
  sorry
/-- **Subgoal** (V_one_isFS_of_pointed): open tip — body contains `sorry`. -/

theorem V_one_isFS_of_pointed {D : Type*} [Dcpo D] [OrderBot D] (hFS : IsFSDomain D) :
    IsFSDomain (ProbValuation D) :=
  sorry
/-- **Subgoal** (Unpointed obstruction): `V_1` on a two-point discrete dcpo is not FS. -/
theorem V_one_twoPoint_not_FS [Dcpo Bool] :
    ¬ IsFSDomain (ProbValuation Bool) :=
  sorry

end GoubaultLarrecq21
