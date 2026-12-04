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
public import GoubaultLarrecq21.Dissection
public import GoubaultLarrecq21.openDiff

@[expose] public section

open scoped ENNReal BigOperators
open Classical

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

/-- **Subgoal** (Jones §5.1): `μ(D, r)` is simple when `r` and all crescent masses are finite. -/
theorem toValuation_isSimple {D : Type*} [ContinuousDcpo D]
    (Δ : Dissection D) (μ : ContValuation D)
    (r : NNReal) (hmass : ∀ i, Δ.mass μ i ≠ ∞) :
    IsSimpleValuation (Δ.toValuation μ (r : ℝ≥0∞)) := by
  refine ⟨Δ.n, fun i => r * (Δ.mass μ i).toNNReal, Δ.x, ?_⟩
  intro O
  have happly := Dissection.toValuation_apply Δ μ (r : ℝ≥0∞) O
  rw [happly]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : ((Δ.mass μ i).toNNReal : ℝ≥0∞) = Δ.mass μ i :=
    ENNReal.coe_toNNReal (hmass i)
  by_cases hx : Δ.x i ∈ O.carrier
  · have hdir : dirac (Δ.x i) O = 1 := (dirac.apply (Δ.x i) O).1 hx
    simp [hx, hdir, ENNReal.coe_mul, hm]
  · have hdir : dirac (Δ.x i) O = 0 := (dirac.apply (Δ.x i) O).2 hx
    simp [hx, hdir]

/-- **Subgoal** (Jones Lemma 5.3 / Thm 5.2): a finite way-below approx of `O` with
finite mass packages as a simple `μ(D, 1) ≤ μ` beating `t` on `O`. -/
theorem exists_simple_gt_on_open {D : Type*} [ContinuousDcpo D]
    (μ : ContValuation D) (O : ScottOpen D) {t : ℝ≥0∞} (_ht : t < μ O)
    {n : ℕ} {x : Fin n → D}
    (hxO : ∀ i, x i ∈ O.carrier)
    (hgt : t < μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)))
    (hLast : μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) ≠ ∞) :
    ∃ ν : ContValuation D, IsSimpleValuation ν ∧ ν ≤ μ ∧ t < ν O := by
  let Δ := Dissection.mkTelescoping (ScottOpen.empty D) x
  have hW : ∀ k : Fin (n + 1),
      μ (Dissection.telescopingW (ScottOpen.empty D) x k) ≠ ∞ := by
    intro k
    have hsub :
        (Dissection.telescopingW (ScottOpen.empty D) x k).carrier ⊆
          (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier :=
      Dissection.telescopingW_mono (ScottOpen.empty D) x (Nat.lt_succ_iff.mp k.isLt)
    exact fun h => hLast <| top_unique <| by rw [← h]; exact μ.mono _ _ hsub
  have hW' : ∀ i : Fin n,
      μ (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc) ≠ ∞ :=
    fun i => hW i.castSucc
  have hle : Δ.toValuation μ 1 ≤ μ :=
    Dissection.toValuation_le_empty x μ le_rfl hW
  have hmass_ne : ∀ i : Fin n, Δ.mass μ i ≠ ∞ := by
    intro i
    have hnest :
        (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc).carrier ⊆
          (Dissection.telescopingW (ScottOpen.empty D) x i.succ).carrier :=
      Dissection.telescopingW_mono (ScottOpen.empty D) x (Nat.le_succ _)
    have hstep :=
      Dissection.telescoping_step_mass μ (ScottOpen.empty D) x i (hW i.castSucc)
    have hform := Dissection.openDiff_eq_sub_of_le μ hnest
    have hs : μ (Dissection.telescopingW (ScottOpen.empty D) x i.succ) ≠ ∞ :=
      hW i.succ
    change openDiff μ (ScottOpen.wayBelow (x i))
        (Dissection.telescopingW (ScottOpen.empty D) x i.castSucc) ≠ ∞
    rw [hstep, hform]
    exact ENNReal.sub_ne_top hs
  have hsimple : IsSimpleValuation (Δ.toValuation μ 1) :=
    toValuation_isSimple Δ μ (1 : NNReal) hmass_ne
  have hval : t < Δ.toValuation μ 1 O := by
    have happly := Dissection.toValuation_apply Δ μ 1 O
    have hsum :
        ∑ i : Fin n, (if x i ∈ O.carrier then (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
          ∑ i : Fin n, Δ.mass μ i :=
      Finset.sum_congr rfl fun i _ => by simp [hxO i]
    have htel :
        ∑ i : Fin n, Δ.mass μ i =
          μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) := by
      have h := Dissection.telescoping_sum_mass μ (ScottOpen.empty D) x hW'
      have hsub :
          (ScottOpen.empty D).carrier ⊆
            (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)).carrier :=
        Set.empty_subset _
      have hδ := Dissection.openDiff_eq_sub_of_le μ hsub
      simp only [Dissection.mkTelescoping_mass, hδ, μ.strict (ScottOpen.empty D) rfl,
        tsub_zero] at h
      simpa [Δ, Dissection.mkTelescoping_mass] using h
    have heq : Δ.toValuation μ 1 O =
        μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n)) := by
      rw [happly]
      change ∑ i : Fin n, (if x i ∈ O.carrier then (1 : ℝ≥0∞) * Δ.mass μ i else 0) =
        μ (Dissection.telescopingW (ScottOpen.empty D) x (Fin.last n))
      rw [hsum, htel]
    rwa [heq]
  exact ⟨Δ.toValuation μ 1, hsimple, hle, hval⟩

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
