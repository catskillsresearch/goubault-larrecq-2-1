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
copied from `GoubaultLarrecq21/` so Comparator can match Solution types and
supporting constant values (Palomar compares the full declaration closure,
including instance fields; see PalomarPolicy `CONTRIBUTING.md` §2.2–2.3).
Proofs of the four Main theorems are in `GoubaultLarrecq21/Main.lean` via
`Solution.lean`.

Pointed `V_≤1` / `V_1` informal prior: Xi–Shen–Zhao, arXiv:2610.25051,
Theorem 1.1 (adapted / recovered; see `formalization.yaml`).
-/

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- Directed-complete partial order (unpointed). -/
class Dcpo (α : Type*) extends PartialOrder α where
  dSup : ∀ (s : Set α), s.Nonempty → DirectedOn (· ≤ ·) s → α
  isLUB_dSup : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    IsLUB s (dSup s hne hdir)

namespace Dcpo

theorem le_dSup {α : Type*} [Dcpo α] (s : Set α) (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {a : α} (ha : a ∈ s) : a ≤ dSup s hne hdir :=
  (isLUB_dSup s hne hdir).1 ha

theorem dSup_le {α : Type*} [Dcpo α] (s : Set α) (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {u : α} (hu : ∀ a ∈ s, a ≤ u) :
    dSup s hne hdir ≤ u :=
  (isLUB_dSup s hne hdir).2 hu

end Dcpo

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

theorem ScottOpen.coe_injective' {α : Type*} [Dcpo α] :
    Function.Injective (ScottOpen.carrier (α := α)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

instance instSetLikeScottOpen {α : Type*} [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective := ScottOpen.coe_injective'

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

theorem ContValuation.le_refl_pt {D : Type*} [Dcpo D] (μ : ContValuation D) :
    ∀ U, μ U ≤ μ U := fun _ => le_rfl

theorem ContValuation.le_trans_pt {D : Type*} [Dcpo D] (μ ν ρ : ContValuation D)
    (h1 : ∀ U, μ U ≤ ν U) (h2 : ∀ U, ν U ≤ ρ U) : ∀ U, μ U ≤ ρ U :=
  fun U => (h1 U).trans (h2 U)

theorem ContValuation.le_antisymm_pt {D : Type*} [Dcpo D] (μ ν : ContValuation D)
    (h1 : ∀ U, μ U ≤ ν U) (h2 : ∀ U, ν U ≤ μ U) : μ = ν := by
  cases μ; cases ν; congr; funext U; exact le_antisymm (α := ℝ≥0∞) (h1 U) (h2 U)

instance instPartialOrderContValuation {D : Type*} [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl := ContValuation.le_refl_pt
  le_trans := ContValuation.le_trans_pt
  le_antisymm := ContValuation.le_antisymm_pt

noncomputable def ContValuation.dSupVal {D : Type*} [Dcpo D]
    (S : Set (ContValuation D)) (_hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    ContValuation D where
  toFun := fun U => ⨆ μ : S, (μ : ContValuation D) U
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
      _ = ⨆ i, ⨆ μ : S, (μ : ContValuation D) (U i) := iSup_comm

theorem ContValuation.isLUB_dSupVal {D : Type*} [Dcpo D]
    (S : Set (ContValuation D)) (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    IsLUB S (ContValuation.dSupVal S hne hdir) := by
  constructor
  · intro μ hμ U
    exact le_iSup (fun ν : S => (ν : ContValuation D) U) ⟨μ, hμ⟩
  · intro ν hν U
    exact iSup_le fun μ : S => (hν μ.2) U

noncomputable instance instDcpoContValuation (D : Type*) [Dcpo D] : Dcpo (ContValuation D) where
  dSup := ContValuation.dSupVal
  isLUB_dSup := ContValuation.isLUB_dSupVal

/-- Subprobability continuous valuations. -/
def SubprobValuation (D : Type*) [Dcpo D] :=
  { μ : ContValuation D // ∀ U : ScottOpen D, μ U ≤ 1 }

def SubprobSet (D : Type*) [Dcpo D] : Set (ContValuation D) :=
  { μ | ∀ U : ScottOpen D, μ U ≤ 1 }

namespace SubprobSet

theorem isLowerSet (D : Type*) [Dcpo D] : IsLowerSet (SubprobSet D) := by
  intro μ ν hle hν U
  exact (hle U).trans (hν U)

theorem closed_dSup (D : Type*) [Dcpo D]
    (s : Set (ContValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (hs : s ⊆ SubprobSet D) :
    Dcpo.dSup s hne hdir ∈ SubprobSet D := by
  intro U
  have : Dcpo.dSup s hne hdir U = ⨆ μ : s, (μ : ContValuation D) U := rfl
  rw [this]
  exact iSup_le fun μ => hs μ.2 U

end SubprobSet

namespace IsFSDomain

/-- Directed-complete order on a subset closed under ambient directed suprema. -/
noncomputable def dcpo_of_isLowerSet {X : Type*} [Dcpo X] (Y : Set X)
    (hClosed : ∀ (s : Set X) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      s ⊆ Y → Dcpo.dSup s hne hdir ∈ Y) :
    Dcpo {x // x ∈ Y} where
  toPartialOrder := Subtype.partialOrder _
  dSup s hne hdir :=
    ⟨Dcpo.dSup (Subtype.val '' s) (hne.image _)
      (fun a ha b hb => by
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
        exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩),
      hClosed _ (hne.image _) _
        (by rintro _ ⟨z, _, rfl⟩; exact z.2)⟩
  isLUB_dSup s hne hdir := by
    let sX := Subtype.val '' s
    have hneX : sX.Nonempty := hne.image _
    have hdirX : DirectedOn (· ≤ ·) sX := fun a ha b hb => by
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
      exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
    constructor
    · intro a ha
      exact Dcpo.le_dSup sX hneX hdirX ⟨a, ha, rfl⟩
    · intro u hu
      exact Dcpo.dSup_le sX hneX hdirX fun a ha => by
        obtain ⟨a', ha', rfl⟩ := ha
        exact hu ha'

end IsFSDomain

noncomputable instance instDcpoSubprob (D : Type*) [Dcpo D] : Dcpo (SubprobValuation D) :=
  IsFSDomain.dcpo_of_isLowerSet (SubprobSet D) (SubprobSet.closed_dSup D)

/-- Probability continuous valuations. -/
def ProbValuation (D : Type*) [Dcpo D] : Type _ :=
  { μ : ContValuation D // ∀ U : ScottOpen D, U.carrier = Set.univ → μ U = 1 }

instance instPartialOrderProb (D : Type*) [Dcpo D] : PartialOrder (ProbValuation D) :=
  Subtype.partialOrder _

def ProbValuation.valImage {D : Type*} [Dcpo D] (s : Set (ProbValuation D)) :
    Set (ContValuation D) :=
  Subtype.val '' s

theorem ProbValuation.valImage_nonempty {D : Type*} [Dcpo D]
    {s : Set (ProbValuation D)} (hne : s.Nonempty) :
    (ProbValuation.valImage s).Nonempty :=
  hne.image _

theorem ProbValuation.valImage_directed {D : Type*} [Dcpo D]
    {s : Set (ProbValuation D)} (hdir : DirectedOn (· ≤ ·) s) :
    DirectedOn (· ≤ ·) (ProbValuation.valImage s) := fun a ha b hb => by
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
  exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩

noncomputable def ProbValuation.dSupVal {D : Type*} [Dcpo D]
    (s : Set (ProbValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ProbValuation D :=
  ⟨Dcpo.dSup (ProbValuation.valImage s) (ProbValuation.valImage_nonempty hne)
      (ProbValuation.valImage_directed hdir),
    by
      intro U hU
      change Dcpo.dSup (ProbValuation.valImage s) (ProbValuation.valImage_nonempty hne)
          (ProbValuation.valImage_directed hdir) U = 1
      set sX := ProbValuation.valImage s
      set hneX := ProbValuation.valImage_nonempty hne
      set hdirX := ProbValuation.valImage_directed hdir
      have hpoint : ∀ a : sX, (a : ContValuation D) U = 1 := by
        intro a
        obtain ⟨μ, hμ, heq⟩ := a.2
        simpa [← heq] using μ.2 U hU
      have hdsup_eq : Dcpo.dSup sX hneX hdirX U = ⨆ a : sX, (a : ContValuation D) U := rfl
      haveI : Nonempty sX := hneX.to_subtype
      rw [hdsup_eq, iSup_congr hpoint, ciSup_const]⟩

theorem ProbValuation.isLUB_dSupVal {D : Type*} [Dcpo D]
    (s : Set (ProbValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    IsLUB s (ProbValuation.dSupVal s hne hdir) := by
  set sX := ProbValuation.valImage s
  set hneX := ProbValuation.valImage_nonempty hne
  set hdirX := ProbValuation.valImage_directed hdir
  constructor
  · intro a ha
    exact Dcpo.le_dSup sX hneX hdirX ⟨a, ha, rfl⟩
  · intro u hu
    exact Dcpo.dSup_le sX hneX hdirX fun a ha => by
      obtain ⟨a', ha', rfl⟩ := ha
      exact hu ha'

noncomputable instance instDcpoProb (D : Type*) [Dcpo D] : Dcpo (ProbValuation D) where
  toPartialOrder := instPartialOrderProb D
  dSup := ProbValuation.dSupVal
  isLUB_dSup := ProbValuation.isLUB_dSupVal

/-- Discrete two-point antichain (unpointed obstruction). -/
inductive DiscreteBool
  | zero
  | one
  deriving DecidableEq

namespace DiscreteBool

def le (a b : DiscreteBool) : Prop := a = b

theorem le_refl (a : DiscreteBool) : le a a := rfl

theorem le_trans (a b c : DiscreteBool) (hab : le a b) (hbc : le b c) : le a c :=
  Eq.trans hab hbc

theorem le_antisymm (a b : DiscreteBool) (hab : le a b) (_hba : le b a) : a = b := hab

instance instPartialOrder : PartialOrder DiscreteBool where
  le := DiscreteBool.le
  le_refl := DiscreteBool.le_refl
  le_trans := DiscreteBool.le_trans
  le_antisymm := DiscreteBool.le_antisymm

noncomputable def dSupVal (s : Set DiscreteBool) (hne : s.Nonempty)
    (_hdir : DirectedOn (· ≤ ·) s) : DiscreteBool :=
  Classical.choose hne

theorem isLUB_dSupVal (s : Set DiscreteBool) (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) : IsLUB s (dSupVal s hne hdir) := by
  constructor
  · intro a ha
    obtain ⟨c, hc, hac, hbc⟩ :=
      hdir a ha (Classical.choose hne) (Classical.choose_spec hne)
    exact hac.trans hbc.symm
  · intro u hu
    exact hu (Classical.choose_spec hne)

noncomputable instance instDcpo : Dcpo DiscreteBool where
  dSup := DiscreteBool.dSupVal
  isLUB_dSup := DiscreteBool.isLUB_dSupVal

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
