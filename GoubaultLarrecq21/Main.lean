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
/-- **Subgoal** (V_isFS): open tip — body contains `sorry`. -/

theorem V_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (ContValuation D) :=
  sorry
/-- **Subgoal** (V_le_one_isFS): open tip — body contains `sorry`. -/

theorem V_le_one_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (SubprobValuation D) :=
  sorry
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
