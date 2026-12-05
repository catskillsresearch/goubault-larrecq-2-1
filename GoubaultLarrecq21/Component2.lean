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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Main constructor of Component 2 (wired from Layers 2.1–2.3). -/
noncomputable def component2_profile_anchor {D : Type*} [Dcpo D]
    {f : D → D} (hf : IsFinitelySeparated f) : ProfileData f :=
  let M := Classical.choose hf.2
  have hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x := Classical.choose_spec hf.2
  { M := M
    hCont := hf.1
    hSep := hSep
    k := profile M f
    k_def := fun x m => profile.mem_iff M f x m
    k_mono := profile.mono M f hf.1.1
    R := profileRange M f
    R_def := profileRange.mem_iff M f
    A := openA M f hf.1
    B := openB M f hf.1
    A_def := fun S x => by
      change x ∈ (openA M f hf.1 S).carrier ↔ S ⊆ profile M f x
      simp [openA, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage]
    B_def := fun S x => by
      change x ∈ (openB M f hf.1 S).carrier ↔ S ⊂ profile M f x
      simp [openB, preimageUpperScottOpen, ScottOpen.carrier, Set.mem_preimage]
    h := fun S hS => anchor M f S hS
    cell_dom := fun S hS x hx => anchor.cell_dom M f hf.1.1 hSep S hS hx
    upper_dom := fun S hS y hy => anchor.upper_dom M f hSep S hS hy
    h_ssubset := fun S T hS hT hST =>
      anchor.h_le_of_ssubset M f hf.1 hf.1.1 hSep S hS T hT hST
    ff_ge_h := fun S hS x hx => by
      sorry }

/-- **Subgoal** (Component 2): cell domination from equal profiles. -/
theorem cell_dom_aux {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hmono : Monotone f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    {x xS : D} (heq : profile M f x = profile M f xS) :
    f (f x) ≤ f xS := by
  obtain ⟨m, hmM, hfxSm, hmxS⟩ := hSep xS
  have hm_not_xS : m ∉ profile M f xS := (profile.not_mem_iff M f hmM xS).mpr hfxSm
  have hm_not_x : m ∉ profile M f x := heq ▸ hm_not_xS
  have hfxm : f x ≤ m := (profile.not_mem_iff M f hmM x).mp hm_not_x
  exact hmono (hfxm.trans hmxS)

/-- **Subgoal** (Component 2): upper domination from profile inclusion. -/
theorem upper_dom_aux {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    {xS y : D} (hsub : profile M f xS ⊆ profile M f y) :
    f xS ≤ y := by
  obtain ⟨m, hmM, hfym, hmy⟩ := hSep y
  have hm_not_y : m ∉ profile M f y := (profile.not_mem_iff M f hmM y).mpr hfym
  have hm_not_xS : m ∉ profile M f xS := fun h => hm_not_y (hsub h)
  have hfxSm : f xS ≤ m := (profile.not_mem_iff M f hmM xS).mp hm_not_xS
  exact hfxSm.trans hmy

/-- **Subgoal** (Component 2): capacity interface — anchors in `U` force `⋃ A_S ⊆ U`. -/
theorem upper_union_A_subset_of_anchors_mem {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x)
    (J : Finset (Finset D)) (hJ : J ⊆ profileRange M f) (U : ScottOpen D)
    (hmem : ∀ (S : Finset D) (hS : S ∈ J), anchor M f S (hJ hS) ∈ U) :
    (⋃ S ∈ J, (openA M f hf S : Set D)) ⊆ (U : Set D) := by
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, SetLike.mem_coe] at hy
  obtain ⟨S, hSJ, hyS⟩ := hy
  exact anchor.mem_scottOpen_imp_A_sub M f hf hSep S (hJ hSJ) U (hmem S hSJ) hyS

end GoubaultLarrecq21
