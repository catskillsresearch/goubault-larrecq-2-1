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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- A Scott-continuous self-map finitely separated from `id`. -/
def IsFinitelySeparated {α : Type*} [Dcpo α] (q : α → α) : Prop :=
  ScottContinuous q ∧ ∃ M : Finset α, ∀ x : α, ∃ m ∈ M, q x ≤ m ∧ m ≤ x


namespace IsFinitelySeparated

theorem le_id {X : Type*} [Dcpo X] {q : X → X}
    (hq : IsFinitelySeparated q) (x : X) :
    q x ≤ x := by
  obtain ⟨M, hM⟩ := hq.2
  obtain ⟨m, _, hqm, hmx⟩ := hM x
  exact hqm.trans hmx

/-- The square `q ∘ q` of a finitely separated map is finitely separated (with the same separator). -/

theorem comp_self {X : Type*} [Dcpo X] {q : X → X}
    (hq : IsFinitelySeparated q) :
    IsFinitelySeparated (q ∘ q) := by
  refine ⟨ScottContinuous.comp hq.1 hq.1, ?_⟩
  obtain ⟨M, hM⟩ := hq.2
  refine ⟨M, fun x => ?_⟩
  obtain ⟨m, hm, hqm, hmx⟩ := hM x
  exact ⟨m, hm, (IsFinitelySeparated.le_id hq (q x)).trans hqm, hmx⟩

/-- Key structural lemma: every finitely separated map satisfies `q x ≪ x`.
    (Proved directly from `directed_finset_cover_cofinal`.) -/

theorem wayBelow {X : Type*} [Dcpo X] {q : X → X}
    (hq : IsFinitelySeparated q) (x : X) :
    q x ≪ x := by
  intro s hne hdir hx
  obtain ⟨M, hM⟩ := hq.2
  obtain ⟨m, _, hcof⟩ :=
    directed_finset_cover_cofinal hne hdir M (fun d m => q d ≤ m ∧ m ≤ d) (fun d _ => hM d)
  -- Pick one element `d₁ ∈ s` above `m` using cofinality from any `d₀ ∈ s`.
  -- (`have`, not `obtain`, so `hne` stays available for `Dcpo.dSup`.)
  have ⟨d₀, hd₀⟩ := hne
  obtain ⟨d₁, hd₁s, _, _, hmd₁⟩ := hcof d₀ hd₀
  -- Show `m` is an upper bound of `q '' s` by monotonicity + cofinality.
  have hm_ub : m ∈ upperBounds (q '' s) := by
    rintro _ ⟨d, hds, rfl⟩
    obtain ⟨d', _, hdd', hqd'm, _⟩ := hcof d hds
    exact (hq.1.1 hdd').trans hqd'm
  -- Scott continuity of `q` gives `q (dSup s) ≤ m`.
  have hqsup_le_m : q (Dcpo.dSup s hne hdir) ≤ m :=
    (hq.1.2 s hne hdir).2 hm_ub
  exact ⟨d₁, hd₁s, (hq.1.1 hx).trans (hqsup_le_m.trans hmd₁)⟩


end IsFinitelySeparated

end GoubaultLarrecq21
