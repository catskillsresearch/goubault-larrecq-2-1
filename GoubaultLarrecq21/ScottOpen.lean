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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance {α : Type*} [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

namespace ScottOpen

def empty (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := ∅
  isUpper := isUpperSet_empty
  scott := fun _ _ _ h => h.elim

def univ (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := Set.univ
  isUpper := isUpperSet_univ
  scott := fun _ ⟨x, hx⟩ _ _ => ⟨x, hx, trivial⟩

/-- Subproblem 3.1a: Binary union, intersection, and Scott-continuous preimage of `ScottOpen`. -/
theorem union_scott {D : Type*} [Dcpo D] (U V : ScottOpen D) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ (U.carrier ∪ V.carrier) →
      ∃ x ∈ s, x ∈ (U.carrier ∪ V.carrier) := sorry

theorem inter_scott {D : Type*} [Dcpo D] (U V : ScottOpen D) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ (U.carrier ∩ V.carrier) →
      ∃ x ∈ s, x ∈ (U.carrier ∩ V.carrier) := sorry

theorem preimage_scott {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (U : ScottOpen E) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ (g ⁻¹' U.carrier) →
      ∃ x ∈ s, x ∈ (g ⁻¹' U.carrier) := sorry

def union {D : Type*} [Dcpo D] (U V : ScottOpen D) : ScottOpen D where
  carrier := U.carrier ∪ V.carrier
  isUpper := U.isUpper.union V.isUpper
  scott := union_scott U V

def inter {D : Type*} [Dcpo D] (U V : ScottOpen D) : ScottOpen D where
  carrier := U.carrier ∩ V.carrier
  isUpper := U.isUpper.inter V.isUpper
  scott := inter_scott U V

def preimage {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (U : ScottOpen E) : ScottOpen D where
  carrier := g ⁻¹' U.carrier
  isUpper := fun _ _ hxy hx => U.isUpper (hg.1 hxy) hx
  scott := preimage_scott g hg U

theorem compl_finset_Iic {D : Type*} [Dcpo D] {m : ℕ} (y : Fin m → D) (J : Finset (Fin m)) :
    ∃ U : ScottOpen D, U.carrier = {x : D | ∀ j ∈ J, ¬ x ≤ y j} := sorry

end ScottOpen

end GoubaultLarrecq21
