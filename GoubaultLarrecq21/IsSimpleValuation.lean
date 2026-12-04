/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.WayBelow
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.dirac

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

def IsSimpleValuation {D : Type*} [Dcpo D] (μ : ContValuation D) : Prop :=
  ∃ (n : ℕ) (α : Fin n → NNReal) (x : Fin n → D),
    ∀ U : ScottOpen D, μ U = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) U

namespace IsSimpleValuation

/-- **Subgoal** (Jones / Jung–Tix): finite simple valuations have finite total mass. -/
theorem total_lt_top {D : Type*} [Dcpo D]
    {μ : ContValuation D} (hμ : IsSimpleValuation μ) :
    μ (ScottOpen.univ D) < ⊤ := by
  obtain ⟨n, α, x, hμ⟩ := hμ
  have hsum :
      μ (ScottOpen.univ D) = ∑ i : Fin n, (α i : ℝ≥0∞) * dirac (x i) (ScottOpen.univ D) :=
    hμ _
  have hdirac : ∀ i, dirac (x i) (ScottOpen.univ D) = 1 := by
    intro i
    exact (dirac.apply (x i) (ScottOpen.univ D)).1 (by trivial)
  simp only [hsum, hdirac, mul_one]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.coe_lt_top

/-- **Subgoal** (Jones Thm 5.2 / Cor 5.4): simple valuations way-below `μ` form a
directed basis with lub `μ`. Proof outline: dissect Scott opens `V_b \ U`
(Jones §5.1), then refine each simple by `(1-ε)` point masses on way-below
points (Jones §4.4). -/
theorem wayBelow_basis {D : Type*} [ContinuousDcpo D] (μ : ContValuation D) :
    ∃ s : Set (ContValuation D),
      s.Nonempty ∧
      (∀ ν ∈ s, IsSimpleValuation ν ∧ ν ≪ μ) ∧
      DirectedOn (· ≤ ·) s ∧
      IsLUB s μ :=
  sorry

/-- **Subgoal** (Jones Cor. 5.4): package the simple way-below basis as a
`ContinuousDcpo` structure on `V(D)`. -/
noncomputable def continuousDcpo_of_wayBelow_basis {D : Type*} [ContinuousDcpo D]
    (hbasis : ∀ μ : ContValuation D,
      ∃ s : Set (ContValuation D),
        s.Nonempty ∧
        (∀ ν ∈ s, IsSimpleValuation ν ∧ ν ≪ μ) ∧
        DirectedOn (· ≤ ·) s ∧
        IsLUB s μ) :
    ContinuousDcpo (ContValuation D) :=
  let hne : ∀ μ : ContValuation D, {ν : ContValuation D | ν ≪ μ}.Nonempty := fun μ => by
    refine ⟨ContValuation.zero, fun s hsne _hdir _hle => ?_⟩
    obtain ⟨a, ha⟩ := hsne
    exact ⟨a, ha, fun U => bot_le⟩
  let hdir : ∀ μ : ContValuation D, DirectedOn (· ≤ ·) {ν | ν ≪ μ} := fun μ a ha b hb => by
    obtain ⟨s, hneS, hs, hdirS, hlub⟩ := hbasis μ
    have hdSup : Dcpo.dSup s hneS hdirS = μ :=
      IsLUB.unique (Dcpo.isLUB_dSup s hneS hdirS) hlub
    have hx_le : μ ≤ Dcpo.dSup s hneS hdirS := hdSup.symm.le
    obtain ⟨σ, hσ, haσ⟩ := ha s hneS hdirS hx_le
    obtain ⟨τ, hτ, hbτ⟩ := hb s hneS hdirS hx_le
    obtain ⟨ρ, hρ, hσρ, hτρ⟩ := hdirS σ hσ τ hτ
    exact ⟨ρ, (hs ρ hρ).2, haσ.trans hσρ, hbτ.trans hτρ⟩
  let hdSup : ∀ μ : ContValuation D,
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

/-- Jones Cor. 5.4: `V(D)` is a continuous dcpo whenever `D` is. -/
noncomputable instance instContinuousDcpoContValuation (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (ContValuation D) :=
  continuousDcpo_of_wayBelow_basis wayBelow_basis

/-- **Subgoal** (Jones / Jung–Tix): interpolate a way-below constraint through a simple.
Needs denseness of ≪ among simples (Jones §4.4); not just domination in the basis. -/
theorem basis_interpolation {D : Type*} [ContinuousDcpo D]
    {σ μ : ContValuation D} (h : σ ≪ μ) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ σ ≪ ν ∧ ν ≤ μ :=
  sorry

end IsSimpleValuation

end GoubaultLarrecq21
