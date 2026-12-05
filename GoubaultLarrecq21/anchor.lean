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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

private theorem cell_dom_aux {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    {x xS : D} (heq : profile M f x = profile M f xS) :
    f (f x) ≤ f xS := by
  obtain ⟨m, hmM, hfxSm, hmxS⟩ := hSep xS
  have hm_not_xS : m ∉ profile M f xS := (profile.not_mem_iff M f hmM xS).mpr hfxSm
  have hm_not_x : m ∉ profile M f x := heq ▸ hm_not_xS
  have hfxm : f x ≤ m := (profile.not_mem_iff M f hmM x).mp hm_not_x
  exact hmono (hfxm.trans hmxS)

private theorem upper_dom_aux {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    {xS y : D} (hsub : profile M f xS ⊆ profile M f y) :
    f xS ≤ y := by
  obtain ⟨m, hmM, hfym, hmy⟩ := hSep y
  have hm_not_y : m ∉ profile M f y := (profile.not_mem_iff M f hmM y).mpr hfym
  have hm_not_xS : m ∉ profile M f xS := fun h => hm_not_y (hsub h)
  have hfxSm : f xS ≤ m := (profile.not_mem_iff M f hmM xS).mp hm_not_xS
  exact hfxSm.trans hmy

/-- Anchor `h_S := f(x_S)` for each `S ∈ R`. -/
noncomputable def anchor {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (S : Finset D) (hS : S ∈ profileRange M f) : D :=
  f (profileRep M f S hS)

namespace anchor

/-- **Subgoal** (anchor): cell domination at the anchor. -/
theorem cell_dom {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) {x : D}
    (hx : profile M f x = S) : f (f x) ≤ anchor M f S hS :=
  cell_dom_aux M f hmono hSep (hx.trans (profileRep.spec M f S hS).symm)

/-- **Subgoal** (anchor): upper domination at the anchor. -/
theorem upper_dom {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) {y : D}
    (hy : S ⊆ profile M f y) : anchor M f S hS ≤ y :=
  upper_dom_aux M f hSep ((profileRep.spec M f S hS).symm ▸ hy)

/-- **Subgoal** (anchor): Scott-open interface `h_S ∈ U → A_S ⊆ U`. -/
theorem mem_scottOpen_imp_A_sub {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) (U : ScottOpen D)
    (hmem : anchor M f S hS ∈ U) :
    (openA M f hf S : Set D) ⊆ (U : Set D) := by
  intro y hy
  change y ∈ (openA M f hf S).carrier at hy
  have hsub : S ⊆ profile M f y := by
    simpa [openA, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage] using hy
  exact U.isUpper (upper_dom M f hSep S hS hsub) hmem

/-- **Subgoal** (anchor): strict profile growth lowers anchors (`S ⊂ T ↦ h_T ≤ h_S`). -/
theorem h_le_of_ssubset {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (_hf : ScottContinuous f) (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    {S T : Finset D} (hS : S ∈ profileRange M f) (_hT : T ∈ profileRange M f) (hST : S ⊂ T) :
    anchor M f T _hT ≤ anchor M f S hS := by
  sorry

/-- **Subgoal** (anchor): if `h_S ∉ U` then `f (f x) ∉ U` on the cell `C_S`. -/
theorem not_mem_scottOpen_imp_C_disjoint {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (S : Finset D) (hS : S ∈ profileRange M f) (U : ScottOpen D)
    (hnot : anchor M f S hS ∉ U) {x : D} (hx : profile M f x = S) :
    f (f x) ∉ U := by
  intro hffx
  exact hnot (U.isUpper (cell_dom M f hmono hSep S hS hx) hffx)

end anchor

end GoubaultLarrecq21