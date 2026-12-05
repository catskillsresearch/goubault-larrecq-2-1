/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.approxOp

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21
/-- **Subgoal** (Component 6): `approxOp` is Scott-continuous (Stage 3). -/
theorem component6_scott_continuous {D : Type*} [ContinuousDcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) (hEta : eta P p < 1 / 2)
    (hg : ScottContinuous (f ∘ f)) :
    ScottContinuous (approxOp P p hg) := by
  have hmono := approxOp.mono P p hEta hg
  refine ⟨hmono, fun s hne hdir => ?_⟩
  haveI : Filter.NeBot (Filter.atTop : Filter s) := directed_subtype_atTop_neBot hne hdir
  constructor
  · rintro _ ⟨ν, hνs, rfl⟩
    exact hmono ((Dcpo.isLUB_dSup s hne hdir).1 hνs)
  · intro lam hlam U
    have htend := approxOp.tendsto_along_directed P p hg hne hdir U
    have hev : ∀ᶠ ν : s in Filter.atTop, approxOp P p hg ν.1 U ≤ lam U :=
      Filter.Eventually.of_forall fun ν => hlam ⟨ν.1, ν.2, rfl⟩ U
    exact le_of_tendsto htend hev

theorem eval_tendsto_of_dSup {D : Type*} [Dcpo D]
    {s : Set (ContValuation D)} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    (U : ScottOpen D) :
    Filter.Tendsto (fun ν : s => ν.1 U) Filter.atTop (nhds (Dcpo.dSup s hne hdir U)) := by
  have hsup : Dcpo.dSup s hne hdir U = ⨆ ν : s, (ν : ContValuation D) U := rfl
  have hmono : Monotone fun ν : s => (ν : ContValuation D) U :=
    fun a b hab => hab U
  rw [hsup]
  simpa using tendsto_atTop_isLUB hmono
    (isLUB_iSup (f := fun ν : s => (ν : ContValuation D) U))

end GoubaultLarrecq21
