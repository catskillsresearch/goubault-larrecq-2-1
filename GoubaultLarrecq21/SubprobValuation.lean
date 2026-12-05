/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.WayBelow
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

namespace SubprobValuation

/-- Ambient way-below into the subtype: if `ν ≪ μ` in `V(D)` and both are
subprobability, then the subtype pair is way-below. -/
theorem wayBelow_of_ambient {D : Type*} [ContinuousDcpo D]
    {ν μ : SubprobValuation D} (h : ν.1 ≪ μ.1) : ν ≪ μ := by
  intro s hsne hdir hle
  let sX : Set (ContValuation D) := Subtype.val '' s
  have hsneX : sX.Nonempty := hsne.image _
  have hdirX : DirectedOn (· ≤ ·) sX := fun a ha b hb => by
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
    exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
  have hpack : (Dcpo.dSup s hsne hdir).1 = Dcpo.dSup sX hsneX hdirX := rfl
  have hμ_le : μ.1 ≤ Dcpo.dSup sX hsneX hdirX := by
    simpa [hpack] using (show μ.1 ≤ (Dcpo.dSup s hsne hdir).1 from hle)
  obtain ⟨ξ, hξ, hνξ⟩ := h sX hsneX hdirX hμ_le
  obtain ⟨c, hc, rfl⟩ := hξ
  exact ⟨c, hc, hνξ⟩

/-- Jones basis for `V_≤1`: restrict the simple way-below basis of `V` (mass ≤ 1
is automatic from `ν ≪ μ`). -/
theorem wayBelow_basis {D : Type*} [ContinuousDcpo D] (μ : SubprobValuation D) :
    ∃ s : Set (SubprobValuation D),
      s.Nonempty ∧
      (∀ ν ∈ s, IsSimpleValuation ν.1 ∧ ν ≪ μ) ∧
      DirectedOn (· ≤ ·) s ∧
      IsLUB s μ := by
  obtain ⟨s0, hsne0, hmem0, hdir0, hlub0⟩ := IsSimpleValuation.wayBelow_basis μ.1
  have hmemY : ∀ ν ∈ s0, ν ∈ SubprobSet D := fun ν hν =>
    SubprobSet.isLowerSet D (WayBelow.le (hmem0 ν hν).2) μ.property
  let s : Set (SubprobValuation D) := { ν | ν.1 ∈ s0 }
  have hsne : s.Nonempty := by
    obtain ⟨ν0, hν0⟩ := hsne0
    exact ⟨⟨ν0, hmemY ν0 hν0⟩, hν0⟩
  have hmem : ∀ ν ∈ s, IsSimpleValuation ν.1 ∧ ν ≪ μ := by
    intro ν hν
    have h0 := hmem0 ν.1 hν
    exact ⟨h0.1, wayBelow_of_ambient h0.2⟩
  have hdir : DirectedOn (· ≤ ·) s := by
    intro a ha b hb
    obtain ⟨c0, hc0, hac, hbc⟩ := hdir0 a.1 ha b.1 hb
    exact ⟨⟨c0, hmemY c0 hc0⟩, hc0, hac, hbc⟩
  refine ⟨s, hsne, hmem, hdir, ?_⟩
  refine ⟨fun ν hν => WayBelow.le (hmem ν hν).2, fun ub hub => ?_⟩
  have hub0 : ∀ ν0 ∈ s0, ν0 ≤ ub.1 := by
    intro ν0 hν0
    exact hub (show (⟨ν0, hmemY ν0 hν0⟩ : SubprobValuation D) ∈ s from hν0)
  exact hlub0.2 hub0

/-- Package the subprobability simple basis as `ContinuousDcpo`. -/
noncomputable def continuousDcpo_of_wayBelow_basis {D : Type*} [ContinuousDcpo D]
    (hbasis : ∀ μ : SubprobValuation D,
      ∃ s : Set (SubprobValuation D),
        s.Nonempty ∧
        (∀ ν ∈ s, IsSimpleValuation ν.1 ∧ ν ≪ μ) ∧
        DirectedOn (· ≤ ·) s ∧
        IsLUB s μ) :
    ContinuousDcpo (SubprobValuation D) :=
  let hne : ∀ μ : SubprobValuation D, {ν : SubprobValuation D | ν ≪ μ}.Nonempty :=
    fun μ => by
      refine ⟨⟨ContValuation.zero, fun U => by simp [ContValuation.zero]⟩, ?_⟩
      intro s hsne _hdir _hle
      obtain ⟨a, ha⟩ := hsne
      exact ⟨a, ha, fun U => bot_le⟩
  let hdir : ∀ μ : SubprobValuation D,
      DirectedOn (· ≤ ·) {ν | ν ≪ μ} := fun μ a ha b hb => by
    obtain ⟨s, hneS, hs, hdirS, hlub⟩ := hbasis μ
    have hdSup : Dcpo.dSup s hneS hdirS = μ :=
      IsLUB.unique (Dcpo.isLUB_dSup s hneS hdirS) hlub
    have hx_le : μ ≤ Dcpo.dSup s hneS hdirS := hdSup.symm.le
    obtain ⟨σ, hσ, haσ⟩ := ha s hneS hdirS hx_le
    obtain ⟨τ, hτ, hbτ⟩ := hb s hneS hdirS hx_le
    obtain ⟨ρ, hρ, hσρ, hτρ⟩ := hdirS σ hσ τ hτ
    exact ⟨ρ, (hs ρ hρ).2, haσ.trans hσρ, hbτ.trans hτρ⟩
  let hdSup : ∀ μ : SubprobValuation D,
      Dcpo.dSup {ν | ν ≪ μ} (hne μ) (hdir μ) = μ := fun μ => by
    obtain ⟨s, hneS, hs, hdirS, hlub⟩ := hbasis μ
    have hdSup_s : Dcpo.dSup s hneS hdirS = μ :=
      IsLUB.unique (Dcpo.isLUB_dSup s hneS hdirS) hlub
    refine le_antisymm ?_ ?_
    · exact Dcpo.dSup_le _ _ _ fun ν hν => WayBelow.le hν
    · have hsub : ∀ ν ∈ s, ν ≤ Dcpo.dSup {τ | τ ≪ μ} (hne μ) (hdir μ) := by
        intro ν hν
        exact Dcpo.le_dSup _ _ _ (hs ν hν).2
      have : Dcpo.dSup s hneS hdirS ≤ Dcpo.dSup {τ | τ ≪ μ} (hne μ) (hdir μ) :=
        Dcpo.dSup_le _ _ _ hsub
      rwa [hdSup_s] at this
  { wayBelow_nonempty := hne, wayBelow_directed := hdir, wayBelow_dSup := hdSup }

end SubprobValuation

/-- **Subgoal** (Jones / Jung–Tix): `V_≤1(D)` is a continuous dcpo. -/
noncomputable instance instContinuousDcpoSubprob (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (SubprobValuation D) :=
  SubprobValuation.continuousDcpo_of_wayBelow_basis SubprobValuation.wayBelow_basis

end GoubaultLarrecq21
