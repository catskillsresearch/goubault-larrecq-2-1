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
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.component3Telescoping
public import GoubaultLarrecq21.component3PushforwardSum

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): anchor domination (passs1 Theorem 3.3). -/
theorem component3_anchor_dom {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hS : S ∈ P.R) (hfin : μ (P.A S) < ⊤)
    (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :
    pushforward (f ∘ f) hg (cellVal P μ S hfin) U ≤
      (μ (P.A S) - μ (P.B S)) * dirac (P.h S hS) U :=
  anchor_dom P μ S hS hfin hg U
theorem component3_pushforward_sum {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (hfinD : μ (ScottOpen.univ D) < ⊤)
    (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :=
  GoubaultLarrecq21.component3_pushforward_sum P μ hfinD hg U
theorem finset_exists_minimal_subset {D : Type*} : True := sorry
theorem upper_erase_minimal_props {D : Type*} [Dcpo D] : True := sorry
theorem ennreal_eq_add_tsub_of_add_eq : True := sorry

namespace ScottOpen
theorem upper_preimage {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) :
    True := sorry
end ScottOpen

end GoubaultLarrecq21
