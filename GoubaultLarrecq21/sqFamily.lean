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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def sqFamily {X : Type*} (H : Set (X → X)) : Set (X → X) :=
  (fun h : X → X => h ∘ h) '' H

namespace sqFamily

theorem nonempty {X : Type*} {H : Set (X → X)} (hH : H.Nonempty) :
    (sqFamily H).Nonempty := hH.image _
/-- **Subgoal** (fs): open tip — body contains `sorry`. -/

theorem fs {X : Type*} [Dcpo X] {H : Set (X → X)}
    (hH : ∀ h ∈ H, IsFinitelySeparated h) :
    ∀ q ∈ sqFamily H, IsFinitelySeparated q := sorry
/-- **Subgoal** (dominated_pair): open tip — body contains `sorry`. -/

theorem dominated_pair {X : Type*} [ContinuousDcpo X] : True := sorry
/-- **Subgoal** (directed): open tip — body contains `sorry`. -/

theorem directed {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    DirectedOn (· ≤ ·) (sqFamily H) := sorry
/-- **Subgoal** (isLUB): open tip — body contains `sorry`. -/

theorem isLUB {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    ∀ x : X, IsLUB ((fun q : X → X => q x) '' sqFamily H) x := sorry

end sqFamily

end GoubaultLarrecq21
