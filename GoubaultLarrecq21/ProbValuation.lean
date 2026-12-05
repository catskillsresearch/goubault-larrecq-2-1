/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.ContValuation

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def ProbValuation (D : Type*) [Dcpo D] : Type _ :=
  { μ : ContValuation D // ∀ U : ScottOpen D, U.carrier = Set.univ → μ U = 1 }

instance instPartialOrderProb (D : Type*) [Dcpo D] : PartialOrder (ProbValuation D) :=
  Subtype.partialOrder _

/-- Image of a directed set of probability valuations under `Subtype.val`. -/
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

/-- Directed supremum of probability valuations (ambient `ContValuation` dSup). -/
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

end GoubaultLarrecq21
