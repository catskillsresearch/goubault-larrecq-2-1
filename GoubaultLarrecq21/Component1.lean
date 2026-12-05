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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 1.3a): repackage `Fin n` batch reaching for `List (X × X)`. -/
theorem batch_reaching_list {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i))
    (L : List (X × X)) (hL : ∀ pair ∈ L, pair.1 ≪ pair.2) :
    ∃ h ∈ H, ∀ pair ∈ L, pair.1 ≤ h pair.2 := by
  classical
  let n := L.length
  let u : Fin n → X := fun i => (L.get i).1
  let x : Fin n → X := fun i => (L.get i).2
  have hwb : ∀ i, u i ≪ x i := fun i => hL (L.get i) (List.get_mem L i)
  obtain ⟨h, hhH, hh⟩ := hH_batch n u x hwb
  refine ⟨h, hhH, ?_⟩
  intro pair hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  exact hh i

theorem component1_square_saturation {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_nonempty : H.Nonempty)
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    IsFSDomain X :=
  ⟨sqFamily H,
   sqFamily.nonempty hH_nonempty,
   sqFamily.directed H hH_fs hH_batch,
   sqFamily.fs hH_fs,
   sqFamily.isLUB H hH_fs hH_batch⟩

end GoubaultLarrecq21
