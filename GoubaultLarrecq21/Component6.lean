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
public import GoubaultLarrecq21.cellSelfTaperLe
public import GoubaultLarrecq21.atomAddUpdates
public import GoubaultLarrecq21.upwardMoveUpdates
public import GoubaultLarrecq21.splittingLemmaSimple
public import GoubaultLarrecq21.component6ElementaryTransport

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21
/-- **Subgoal** (Component 6): `approxOp` is Scott-continuous (Stage 3). -/
theorem component6_scott_continuous {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ScottContinuous (approxOp P p hg) := by
  have hmono := approxOp.mono P p hEta hg
  refine ⟨hmono, fun s hne hdir => ?_⟩
  haveI : Filter.NeBot (Filter.atTop : Filter s) := directed_subtype_atTop_neBot hne hdir
  constructor
  · rintro _ ⟨ν, hνs, rfl⟩
    exact hmono ((Dcpo.isLUB_dSup s hne hdir).1 hνs)
  · intro lam hlam U
    have htend := approxOp.tendsto_along_directed P p hg hne hdir U
    have hev : ∀ᶠ ν : s in Filter.atTop, approxOp P p hg ν.1 U ≤ lam U :=
      Filter.Eventually.of_forall fun ν => hlam ⟨ν.1, ν.2, rfl⟩ U
    exact le_of_tendsto htend hev

theorem eval_tendsto_of_dSup {D : Type*} [Dcpo D]
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => ν.1 U) Filter.atTop (nhds (Dcpo.dSup s hne hdir U)) := by
  have hsup : Dcpo.dSup s hne hdir U = ⨆ ν : s, (ν : ContValuation D) U := rfl
  have hmono : Monotone fun ν : s => (ν : ContValuation D) U :=
    fun a b hab => hab U
  rw [hsup]
  simpa using tendsto_atTop_isLUB hmono
    (isLUB_iSup (f := fun ν : s => (ν : ContValuation D) U))

end GoubaultLarrecq21
