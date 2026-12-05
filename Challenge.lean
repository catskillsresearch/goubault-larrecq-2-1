/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson.
-/
module

public import Mathlib

/-!
# Goubault-Larrecq Problem 2.1 (Palomar statement of record)

Compared theorems (`comparator.json`): `V_isFS`, `V_le_one_isFS`,
`V_one_isFS_of_pointed`, `V_one_twoPoint_not_FS`.

This file imports Mathlib only. Definitions below are the type-forming surface
copied from `GoubaultLarrecq21/` so Comparator can match Solution types.
Proofs are in `GoubaultLarrecq21/Main.lean` via `Solution.lean`.

Pointed `V_≤1` / `V_1` informal prior: Xi–Shen–Zhao, arXiv:2610.25051, Theorem 1.1.
-/

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- Directed-complete partial order (unpointed). -/
class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

/-- Way-below relation. -/
def WayBelow {α : Type*} [Dcpo α] (u x : α) : Prop :=
  ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    x ≤ Dcpo.dSup s hne hdir → ∃ a ∈ s, u ≤ a

infix:50 " ≪ " => WayBelow

/-- Continuous dcpo. -/
class ContinuousDcpo (α : Type*) extends Dcpo α where
  wayBelow_nonempty : ∀ x : α, {u : α | u ≪ x}.Nonempty
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) {u : α | u ≪ x}
  wayBelow_dSup : ∀ x : α,
    Dcpo.dSup {u : α | u ≪ x} (wayBelow_nonempty x) (wayBelow_directed x) = x

/-- Scott continuity. -/
def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

/-- Finitely separated Scott-continuous self-map. -/
def IsFinitelySeparated {α : Type*} [Dcpo α] (q : α → α) : Prop :=
  ScottContinuous q ∧ ∃ M : Finset α, ∀ x : α, ∃ m ∈ M, q x ≤ m ∧ m ≤ x

/-- FS-domain. -/
def IsFSDomain (α : Type*) [Dcpo α] : Prop :=
  ∃ (F : Set (α → α)),
    F.Nonempty ∧
    DirectedOn (· ≤ ·) F ∧
    (∀ f ∈ F, IsFinitelySeparated f) ∧
    ∀ x : α, IsLUB ((fun f : α → α => f x) '' F) x

/-- Scott-open set. -/
structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance {α : Type*} [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

/-- Continuous valuation. -/
structure ContValuation.{u} (D : Type u) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, U.carrier = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, U.carrier ⊆ V.carrier → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    UcupV.carrier = U.carrier ∪ V.carrier →
    UcapV.carrier = U.carrier ∩ V.carrier →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  scott : ∀ (ι : Type u) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι →
    Directed (· ⊆ ·) (fun i => (U i).carrier) →
    Utop.carrier = ⋃ i, (U i).carrier →
    toFun Utop = ⨆ i, toFun (U i)

instance {D : Type*} [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) where
  coe := ContValuation.toFun

instance {D : Type*} [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 U := (h1 U).trans (h2 U)
  le_antisymm μ ν h1 h2 := by
    cases μ; cases ν; congr; funext U; exact le_antisymm (h1 U) (h2 U)

/-- Directed supremum of continuous valuations (matches library `instDcpoContValuation`). -/
noncomputable instance instDcpoContValuation (D : Type*) [Dcpo D] : Dcpo (ContValuation D) where
  dSup S hne hdir :=
    { toFun := fun U => ⨆ μ : S, (μ : ContValuation D) U
      strict := by
        intro U hU
        simp [fun μ : S => (μ : ContValuation D).strict U hU]
      mono := by
        intro U V h
        exact iSup_mono fun μ : S => (μ : ContValuation D).mono U V h
      modular := by
        intro U V Ucup Ucap hcup hcap
        have hdirUV : ∀ (μ ν : S),
            ∃ κ : S,
              (μ : ContValuation D) U + (ν : ContValuation D) V ≤
                (κ : ContValuation D) U + (κ : ContValuation D) V := by
          intro μ ν
          obtain ⟨κ, hκS, hμκ, hνκ⟩ := hdir μ.1 μ.2 ν.1 ν.2
          exact ⟨⟨κ, hκS⟩, add_le_add (hμκ U) (hνκ V)⟩
        have hmod : ∀ μ : S,
            (μ : ContValuation D) U + (μ : ContValuation D) V =
              (μ : ContValuation D) Ucup + (μ : ContValuation D) Ucap :=
          fun μ => (μ : ContValuation D).modular U V Ucup Ucap hcup hcap
        calc
          (⨆ μ : S, (μ : ContValuation D) U) + (⨆ μ : S, (μ : ContValuation D) V)
              = ⨆ μ : S, (μ : ContValuation D) U + (μ : ContValuation D) V :=
                ENNReal.iSup_add_iSup fun μ ν => hdirUV μ ν
          _ = ⨆ μ : S, (μ : ContValuation D) Ucup + (μ : ContValuation D) Ucap := by
                simp_rw [hmod]
          _ = (⨆ μ : S, (μ : ContValuation D) Ucup) +
                (⨆ μ : S, (μ : ContValuation D) Ucap) := by
                refine (ENNReal.iSup_add_iSup ?_).symm
                intro μ ν
                obtain ⟨κ, hκS, hμκ, hνκ⟩ := hdir μ.1 μ.2 ν.1 ν.2
                exact ⟨⟨κ, hκS⟩, add_le_add (hμκ Ucup) (hνκ Ucap)⟩
      scott := by
        intro ι U Utop hι hdirU hUnion
        calc
          ⨆ μ : S, (μ : ContValuation D) Utop
              = ⨆ μ : S, ⨆ i, (μ : ContValuation D) (U i) :=
                iSup_congr fun μ =>
                  (μ : ContValuation D).scott ι U Utop hι hdirU hUnion
          _ = ⨆ i, ⨆ μ : S, (μ : ContValuation D) (U i) := iSup_comm }
  isLUB_dSup S hne hdir := by
    constructor
    · intro μ hμ U
      exact le_iSup (fun ν : S => (ν : ContValuation D) U) ⟨μ, hμ⟩
    · intro ν hν U
      exact iSup_le fun μ : S => (hν μ.2) U

/-- Subprobability continuous valuations. -/
def SubprobValuation (D : Type*) [Dcpo D] :=
  { μ : ContValuation D // ∀ U : ScottOpen D, μ U ≤ 1 }

/--
Dcpo structure on subprobability valuations.

Challenge statement surface only: the directed-supremum construction is proved in
`GoubaultLarrecq21/SubprobValuation.lean`.
-/
noncomputable instance instDcpoSubprob (D : Type*) [Dcpo D] : Dcpo (SubprobValuation D) where
  toPartialOrder := Subtype.partialOrder _
  dSup := fun _ _ _ => sorry
  isLUB_dSup := fun _ _ _ => sorry

/-- Probability continuous valuations. -/
def ProbValuation (D : Type*) [Dcpo D] : Type _ :=
  { μ : ContValuation D // ∀ U : ScottOpen D, U.carrier = Set.univ → μ U = 1 }

/--
Dcpo structure on probability valuations.

Challenge statement surface only: the directed-supremum construction is proved in
`GoubaultLarrecq21/ProbValuation.lean`.
-/
noncomputable instance instDcpoProb (D : Type*) [Dcpo D] : Dcpo (ProbValuation D) where
  toPartialOrder := Subtype.partialOrder _
  dSup := fun _ _ _ => sorry
  isLUB_dSup := fun _ _ _ => sorry

/-- Discrete two-point antichain (unpointed obstruction). -/
inductive DiscreteBool
  | zero
  | one
  deriving DecidableEq

namespace DiscreteBool

instance : PartialOrder DiscreteBool where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

noncomputable instance : Dcpo DiscreteBool where
  dSup s hne _hdir := Classical.choose hne
  isLUB_dSup s hne hdir := by
    constructor
    · intro a ha
      obtain ⟨c, hc, hac, hbc⟩ :=
        hdir a ha (Classical.choose hne) (Classical.choose_spec hne)
      exact hac.trans hbc.symm
    · intro u hu
      exact hu (Classical.choose_spec hne)

end DiscreteBool

/-- Continuous valuations on an FS-domain form an FS-domain. -/
theorem V_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (ContValuation D) := by
  sorry

/-- Subprobability valuations on an FS-domain form an FS-domain. -/
theorem V_le_one_isFS {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    IsFSDomain (SubprobValuation D) := by
  sorry

/-- Probability valuations on a pointed FS-domain form an FS-domain. -/
theorem V_one_isFS_of_pointed {D : Type*} [Dcpo D] [OrderBot D] (hFS : IsFSDomain D) :
    IsFSDomain (ProbValuation D) := by
  sorry

/-- Probability valuations on the discrete two-point antichain are not an FS-domain. -/
theorem V_one_twoPoint_not_FS : ¬ IsFSDomain (ProbValuation DiscreteBool) := by
  sorry

end GoubaultLarrecq21
