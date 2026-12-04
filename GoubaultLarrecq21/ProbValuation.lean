/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def ProbValuation (D : Type*) [Dcpo D] : Type _ :=
  { μ : ContValuation D // ∀ U : ScottOpen D, U.carrier = Set.univ → μ U = 1 }

/-- Directed supremum of probability valuations is a probability valuation. -/
noncomputable instance instDcpoProb (D : Type*) [Dcpo D] : Dcpo (ProbValuation D) where
  toPartialOrder := Subtype.partialOrder _
  dSup s hne hdir := by
    let sX := Subtype.val '' s
    have hneX : sX.Nonempty := hne.image _
    have hdirX : DirectedOn (· ≤ ·) sX := fun a ha b hb => by
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
      exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
    refine ⟨Dcpo.dSup sX hneX hdirX, ?_⟩
    intro U hU
    change Dcpo.dSup sX hneX hdirX U = 1
    have hpoint : ∀ a : sX, (a : ContValuation D) U = 1 := by
      intro a
      obtain ⟨μ, hμ, heq⟩ := a.2
      simpa [← heq] using μ.2 U hU
    have hdsup_eq : Dcpo.dSup sX hneX hdirX U = ⨆ a : sX, (a : ContValuation D) U := rfl
    haveI : Nonempty sX := hneX.to_subtype
    rw [hdsup_eq, iSup_congr hpoint, ciSup_const]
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

end GoubaultLarrecq21
