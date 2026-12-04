/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.IsFSDomain
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.SubprobSet
public import GoubaultLarrecq21.IsSimpleValuation

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Subprobability continuous valuations: `μ(U) ≤ 1` for every Scott-open `U`. -/
def SubprobValuation (D : Type*) [Dcpo D] :=
  { μ : ContValuation D // ∀ U : ScottOpen D, μ U ≤ 1 }

theorem SubprobValuation.eq_subtype (D : Type*) [Dcpo D] :
    SubprobValuation D = { μ : ContValuation D // μ ∈ SubprobSet D } :=
  rfl

/-- Directed suprema of subprobability valuations remain subprobability. -/
theorem SubprobSet.closed_dSup (D : Type*) [Dcpo D]
    (s : Set (ContValuation D)) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (hs : s ⊆ SubprobSet D) :
    Dcpo.dSup s hne hdir ∈ SubprobSet D := by
  intro U
  have : Dcpo.dSup s hne hdir U = ⨆ μ : s, (μ : ContValuation D) U := rfl
  rw [this]
  exact iSup_le fun μ => hs μ.2 U

noncomputable instance instDcpoSubprob (D : Type*) [Dcpo D] : Dcpo (SubprobValuation D) :=
  IsFSDomain.dcpo_of_isLowerSet (SubprobSet D) (SubprobSet.closed_dSup D)

/-- Continuity of `V_≤1(D)` follows from continuity of `V(D)` (Jones) once the
simple way-below basis is available; deferred with that dependency. -/
noncomputable instance instContinuousDcpoSubprob (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (SubprobValuation D) :=
  sorry

end GoubaultLarrecq21
