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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

structure ProfileData {D : Type*} [Dcpo D] (f : D → D) where
  M : Finset D
  hCont : ScottContinuous f
  hSep : ∀ x : D, ∃ m ∈ M, f x ≤ m ∧ m ≤ x
  k : D → Finset D
  k_def : ∀ x m, m ∈ k x ↔ m ∈ M ∧ ¬ f x ≤ m
  k_mono : Monotone k
  R : Finset (Finset D)
  R_def : ∀ S, S ∈ R ↔ ∃ x, k x = S
  A : Finset D → ScottOpen D
  B : Finset D → ScottOpen D
  A_def : ∀ S x, x ∈ (A S).carrier ↔ S ⊆ k x
  B_def : ∀ S x, x ∈ (B S).carrier ↔ S ⊂ k x
  h : ∀ S, S ∈ R → D
  cell_dom : ∀ S (hS : S ∈ R) (x : D), k x = S → f (f x) ≤ h S hS
  upper_dom : ∀ S (hS : S ∈ R) (y : D), S ⊆ k y → h S hS ≤ y

namespace ProfileData

theorem B_sub_A {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (S : Finset D) :
    (P.B S).carrier ⊆ (P.A S).carrier := by
  intro x hx
  have hlt : S ⊂ P.k x := (P.B_def S x).mp hx
  exact (P.A_def S x).mpr (le_of_lt hlt)

theorem k_eq_profile {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (x : D) :
    P.k x = profile P.M f x := by
  classical
  ext m; simp [k_def, profile.mem_iff]

theorem mem_R {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (x : D) : P.k x ∈ P.R :=
  (P.R_def (P.k x)).mpr ⟨x, rfl⟩

end ProfileData

end GoubaultLarrecq21
