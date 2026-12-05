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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21
/-- **Subgoal** (component7_batch_reaching): open tip — body contains `sorry`. -/

theorem component7_batch_reaching {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (n : ℕ)
    (u x : Fin n → ContValuation D) (hwb : ∀ i, u i ≪ x i) :
    ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
      (hEta : eta (component2_profile_anchor hf) p < 1 / 2),
      ∀ i, u i ≤ approxOp (component2_profile_anchor hf) p
        (ScottContinuous.comp hf.1 hf.1) (x i) :=
  sorry
/-- **Subgoal** (single_fs_pushforward_reach): open tip — body contains `sorry`. -/

theorem single_fs_pushforward_reach {D : Type*} [ContinuousDcpo D] : True := sorry
/-- **Subgoal** (fin_batch_fs_pushforward_reach): open tip — body contains `sorry`. -/
theorem fin_batch_fs_pushforward_reach {D : Type*} [ContinuousDcpo D] : True := sorry
/-- **Subgoal** (finset_pos_min_and_max): open tip — body contains `sorry`. -/
theorem finset_pos_min_and_max {D : Type*} [Dcpo D] : True := sorry

namespace TentParams
/-- **Subgoal** (choose): open tip — body contains `sorry`. -/
theorem choose {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) : True := sorry
end TentParams

end GoubaultLarrecq21
