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
public import GoubaultLarrecq21.IsFinitelySeparated
public import GoubaultLarrecq21.IsFSDomain
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.SubprobSet
public import GoubaultLarrecq21.SubprobValuation
public import GoubaultLarrecq21.ProbValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.diffVal
public import GoubaultLarrecq21.profile
public import GoubaultLarrecq21.profileRange
public import GoubaultLarrecq21.preimageUpperScottOpen
public import GoubaultLarrecq21.openA
public import GoubaultLarrecq21.openB
public import GoubaultLarrecq21.cellC
public import GoubaultLarrecq21.profileRep
public import GoubaultLarrecq21.anchor
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.wPlusReal
public import GoubaultLarrecq21.wTentReal
public import GoubaultLarrecq21.WPlusReal
public import GoubaultLarrecq21.FPlusReal
public import GoubaultLarrecq21.psiReal
public import GoubaultLarrecq21.wPlus
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus
public import GoubaultLarrecq21.psiBuf
public import GoubaultLarrecq21.eta
public import GoubaultLarrecq21.kappa
public import GoubaultLarrecq21.rawTerm
public import GoubaultLarrecq21.rawCoeff
public import GoubaultLarrecq21.anchorCoeff
public import GoubaultLarrecq21.coeffMax
public import GoubaultLarrecq21.approxOp
public import GoubaultLarrecq21.anchorBound
public import GoubaultLarrecq21.activeProfiles
public import GoubaultLarrecq21.gridMesh
public import GoubaultLarrecq21.gridVal
public import GoubaultLarrecq21.approxOpReal
public import GoubaultLarrecq21.cellPushReal
public import GoubaultLarrecq21.indReal
public import GoubaultLarrecq21.sqFamily
public import GoubaultLarrecq21.Misc
public import GoubaultLarrecq21.Component1
public import GoubaultLarrecq21.Component2
public import GoubaultLarrecq21.Component3
public import GoubaultLarrecq21.Component5
public import GoubaultLarrecq21.Component6

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 7.1a): single way-below pair reached by scaled FS pushforward. -/
theorem single_fs_pushforward_reach {D : Type*} [ContinuousDcpo D]
    (F : Set (D → D)) (hFne : F.Nonempty) (hFdir : DirectedOn (· ≤ ·) F)
    (hFfs : ∀ f ∈ F, IsFinitelySeparated f)
    (hFlub : ∀ x : D, IsLUB ((fun f : D → D => f x) '' F) x)
    {σ ν : ContValuation D} (hwb : σ ≪ ν) :
    ∃ (ε : ℝ) (f : D → D) (hf : f ∈ F),
      0 < ε ∧ ε < 1 / 2 ∧
      ∀ U : ScottOpen D,
        σ U ≤ ENNReal.ofReal (1 - ε) *
          pushforward (f ∘ f) (ScottContinuous.comp (hFfs f hf).1 (hFfs f hf).1) ν U := by
  -- Coefficients `1 - 1/(n+3)` increase to `1`, so scaling does not drop the supremum.
  have hscale : ⨆ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3)) = 1 := by
    refine le_antisymm (iSup_le fun n => (ENNReal.ofReal_le_one).2 ?_) ?_
    · have : 0 ≤ 1 / ((n : ℝ) + 3) := by positivity
      linarith
    · by_contra h
      let s : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3))
      have hs_lt : s < 1 := lt_of_not_ge h
      have hs_top : s ≠ ⊤ := (hs_lt.trans ENNReal.one_lt_top).ne
      have hreal : s.toReal < 1 := by
        simpa using ENNReal.toReal_strict_mono (by simp) hs_lt
      have hgap : 0 < 1 - s.toReal := sub_pos.mpr hreal
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - s.toReal))
      have hden : 1 / (1 - s.toReal) < (n : ℝ) + 3 := by linarith
      have hfrac : 1 / ((n : ℝ) + 3) < 1 - s.toReal :=
        (one_div_lt hgap (by positivity)).1 hden
      have hgt : s.toReal < 1 - 1 / ((n : ℝ) + 3) := by linarith
      have hle : ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3)) ≤ s :=
        le_iSup (fun n : ℕ => ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3))) n
      have hle' : 1 - 1 / ((n : ℝ) + 3) ≤ s.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hs_top).1 hle
      linarith
  -- Scott openness hits the image of some `f ∈ F`.
  have hhit (U : ScottOpen D) {x : D} (hx : x ∈ U) : ∃ f, f ∈ F ∧ f x ∈ U := by
    have hneImg : ((fun f : D → D => f x) '' F).Nonempty := hFne.image _
    have hdirImg : DirectedOn (· ≤ ·) ((fun f : D → D => f x) '' F) := by
      intro a ha b hb
      obtain ⟨f, hf, rfl⟩ := ha
      obtain ⟨g, hg, rfl⟩ := hb
      obtain ⟨h, hh, hfh, hgh⟩ := hFdir f hf g hg
      exact ⟨h x, Set.mem_image_of_mem _ hh, hfh x, hgh x⟩
    have hsup : Dcpo.dSup ((fun f : D → D => f x) '' F) hneImg hdirImg = x :=
      IsLUB.unique (Dcpo.isLUB_dSup _ hneImg hdirImg) (hFlub x)
    obtain ⟨_, ⟨f, hf, rfl⟩, hfU⟩ :=
      U.scott ((fun f : D → D => f x) '' F) hneImg hdirImg (by rwa [hsup])
    exact ⟨f, hf, hfU⟩
  -- A larger map and a smaller `ε` dominate the scaled squared pushforward.
  have hle_smul {ε δ : ℝ} {f h : D → D} (hf : f ∈ F) (hh : h ∈ F) (hδε : δ ≤ ε) (hfh : f ≤ h) :
      ContValuation.smul (ENNReal.ofReal (1 - ε))
          (pushforward (f ∘ f) (ScottContinuous.comp (hFfs f hf).1 (hFfs f hf).1) ν) ≤
        ContValuation.smul (ENNReal.ofReal (1 - δ))
          (pushforward (h ∘ h) (ScottContinuous.comp (hFfs h hh).1 (hFfs h hh).1) ν) := by
    intro U
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) ?_
    refine ν.mono _ _ fun x hx => ?_
    exact U.isUpper
      (show (f ∘ f) x ≤ (h ∘ h) x from
        calc
          f (f x) ≤ h (f x) := hfh (f x)
          _ ≤ h (h x) := (hFfs h hh).1.1 (hfh x)) hx
  let S : Set (ContValuation D) :=
    { μ | ∃ (ε : ℝ) (f : D → D) (hf : f ∈ F), 0 < ε ∧ ε < 1 / 2 ∧
        μ = ContValuation.smul (ENNReal.ofReal (1 - ε))
          (pushforward (f ∘ f) (ScottContinuous.comp (hFfs f hf).1 (hFfs f hf).1) ν) }
  have hSne : S.Nonempty := by
    obtain ⟨f, hf⟩ := hFne
    exact ⟨ContValuation.smul (ENNReal.ofReal (1 - (1 : ℝ) / 4))
        (pushforward (f ∘ f) (ScottContinuous.comp (hFfs f hf).1 (hFfs f hf).1) ν),
      ⟨(1 : ℝ) / 4, f, hf, by norm_num, by norm_num, rfl⟩⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    intro μ hμ ρ hρ
    obtain ⟨ε, f, hf, hε0, hεhalf, rfl⟩ := hμ
    obtain ⟨δ, g, hg, hδ0, hδhalf, rfl⟩ := hρ
    obtain ⟨h, hh, hfh, hgh⟩ := hFdir f hf g hg
    let ε' : ℝ := min ε δ
    have hε'0 : 0 < ε' := lt_min hε0 hδ0
    have hε'half : ε' < 1 / 2 := lt_of_le_of_lt (min_le_left ε δ) hεhalf
    let κ : ContValuation D :=
      ContValuation.smul (ENNReal.ofReal (1 - ε'))
        (pushforward (h ∘ h) (ScottContinuous.comp (hFfs h hh).1 (hFfs h hh).1) ν)
    exact ⟨κ, ⟨ε', h, hh, hε'0, hε'half, rfl⟩,
      hle_smul hf hh (min_le_left ε δ) hfh,
      hle_smul hg hh (min_le_right ε δ) hgh⟩
  -- `U = ⋃_f (f∘f)⁻¹ U`, so `ν` is the directed supremum of the scaled pushforwards.
  have hνle : ν ≤ Dcpo.dSup S hSne hSdir := by
    intro U
    have hdSupU : Dcpo.dSup S hSne hSdir U = ⨆ μ : S, (μ : ContValuation D) U := rfl
    rw [hdSupU]
    let ι := {f : D → D // f ∈ F}
    obtain ⟨f0, hf0⟩ := hFne
    have hι : Nonempty ι := ⟨⟨f0, hf0⟩⟩
    let V : ι → ScottOpen D := fun i =>
      ScottOpen.preimage (i.1 ∘ i.1)
        (ScottContinuous.comp (hFfs i.1 i.2).1 (hFfs i.1 i.2).1) U
    have hdirV : Directed (· ⊆ ·) (fun i => (V i).carrier) := by
      intro i j
      obtain ⟨k, hk, hik, hjk⟩ := hFdir i.1 i.2 j.1 j.2
      refine ⟨⟨k, hk⟩, ?_, ?_⟩
      · intro x hx
        exact U.isUpper
          (show (i.1 ∘ i.1) x ≤ (k ∘ k) x from
            calc
              i.1 (i.1 x) ≤ k (i.1 x) := hik (i.1 x)
              _ ≤ k (k x) := (hFfs k hk).1.1 (hik x)) hx
      · intro x hx
        exact U.isUpper
          (show (j.1 ∘ j.1) x ≤ (k ∘ k) x from
            calc
              j.1 (j.1 x) ≤ k (j.1 x) := hjk (j.1 x)
              _ ≤ k (k x) := (hFfs k hk).1.1 (hjk x)) hx
    have hUnion : U.carrier = ⋃ i, (V i).carrier := by
      ext x
      constructor
      · intro hx
        obtain ⟨f, hf, hfx⟩ := hhit U hx
        obtain ⟨h, hh, hhfx⟩ := hhit U hfx
        obtain ⟨k, hk, hfk, hhk⟩ := hFdir f hf h hh
        have hkU : (k ∘ k) x ∈ U :=
          U.isUpper
            (show h (f x) ≤ k (k x) from
              calc
                h (f x) ≤ h (k x) := (hFfs h hh).1.1 (hfk x)
                _ ≤ k (k x) := hhk (k x)) hhfx
        exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hkU⟩
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact U.isUpper
          ((IsFinitelySeparated.le_id (hFfs i.1 i.2) (i.1 x)).trans
            (IsFinitelySeparated.le_id (hFfs i.1 i.2) x)) hi
    rw [ν.scott ι V U hι hdirV hUnion]
    refine iSup_le fun i => ?_
    have ha : ν (V i) =
        ⨆ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3)) * ν (V i) := by
      calc
        ν (V i) = 1 * ν (V i) := (one_mul _).symm
        _ = (⨆ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3))) * ν (V i) := by
          rw [hscale]
        _ = ⨆ n : ℕ, ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3)) * ν (V i) :=
          ENNReal.iSup_mul _ _
    rw [ha]
    refine iSup_le fun n => ?_
    have hεpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
    have hεlt : 1 / ((n : ℝ) + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    let μn : ContValuation D :=
      ContValuation.smul (ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3)))
        (pushforward (i.1 ∘ i.1)
          (ScottContinuous.comp (hFfs i.1 i.2).1 (hFfs i.1 i.2).1) ν)
    have hmem : μn ∈ S := ⟨1 / ((n : ℝ) + 3), i.1, i.2, hεpos, hεlt, rfl⟩
    have hval : μn U = ENNReal.ofReal (1 - 1 / ((n : ℝ) + 3)) * ν (V i) := rfl
    rw [← hval]
    exact le_iSup (fun μ : S => (μ : ContValuation D) U) ⟨μn, hmem⟩
  obtain ⟨μ, hμ, hσμ⟩ := hwb S hSne hSdir hνle
  obtain ⟨ε, f, hf, hε0, hεhalf, rfl⟩ := hμ
  exact ⟨ε, f, hf, hε0, hεhalf, fun U => hσμ U⟩

/-- **Subgoal** (Component 7.1b): finite batch of way-below pairs reached by one scaled FS pushforward. -/
theorem fin_batch_fs_pushforward_reach {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (L : ℕ) (σ ν : Fin L → ContValuation D)
    (hwb : ∀ i, σ i ≪ ν i) :
    ∃ (ε : ℝ) (f : D → D) (hf : IsFinitelySeparated f),
      0 < ε ∧ ε < 1 / 2 ∧
      ∀ (i : Fin L) (U : ScottOpen D),
        σ i U ≤ ENNReal.ofReal (1 - ε) *
          pushforward (f ∘ f) (ScottContinuous.comp hf.1 hf.1) (ν i) U := by
  classical
  obtain ⟨F, hFne, hFdir, hFfs, hFlub⟩ := hFS
  by_cases hL : L = 0
  · subst hL
    obtain ⟨f, hf⟩ := hFne
    refine ⟨(1 : ℝ) / 4, f, hFfs f hf, by norm_num, by norm_num, ?_⟩
    intro i
    nomatch i
  · haveI : DecidableEq (D → D) := Classical.typeDecidableEq (D → D)
    have hsingle : ∀ i : Fin L,
        ∃ ε : ℝ, ∃ f : D → D, ∃ hf : f ∈ F,
          0 < ε ∧ ε < 1 / 2 ∧ ∀ U : ScottOpen D,
            σ i U ≤ ENNReal.ofReal (1 - ε) *
              pushforward (f ∘ f) (ScottContinuous.comp (hFfs f hf).1 (hFfs f hf).1) (ν i) U :=
      fun i => single_fs_pushforward_reach F hFne hFdir hFfs hFlub (hwb i)
    choose ε f hf hε0 hεhalf hreach using hsingle
    have hpos : 0 < L := Nat.pos_of_ne_zero hL
    haveI : Nonempty (Fin L) := ⟨⟨0, hpos⟩⟩
    obtain ⟨i0, -, hi0⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin L)) ε Finset.univ_nonempty
    let ε0 : ℝ := ε i0
    have hε0le : ∀ i, ε0 ≤ ε i := fun i => hi0 i (Finset.mem_univ _)
    let fs : Finset (D → D) := Finset.univ.image f
    have hfs : ∀ a ∈ fs, a ∈ F := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact hf i
    obtain ⟨g, hg, hgub⟩ := directedOn_finset_ub hFne hFdir fs hfs
    refine ⟨ε0, g, hFfs g hg, hε0 i0, hεhalf i0, ?_⟩
    intro i U
    have hfg : f i ≤ g := hgub (f i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hsc : ENNReal.ofReal (1 - ε i) ≤ ENNReal.ofReal (1 - ε0) :=
      ENNReal.ofReal_le_ofReal (by linarith [hε0le i])
    have hpush :
        pushforward ((f i) ∘ (f i))
            (ScottContinuous.comp (hFfs (f i) (hf i)).1 (hFfs (f i) (hf i)).1) (ν i) U ≤
          pushforward (g ∘ g)
            (ScottContinuous.comp (hFfs g hg).1 (hFfs g hg).1) (ν i) U := by
      refine (ν i).mono _ _ fun x hx => ?_
      exact U.isUpper
        (show ((f i) ∘ (f i)) x ≤ (g ∘ g) x from
          calc
            f i (f i x) ≤ g (f i x) := hfg (f i x)
            _ ≤ g (g x) := (hFfs g hg).1.1 (hfg x)) hx
    exact (hreach i U).trans (mul_le_mul' hsc hpush)

/-- **Subgoal** (Component 7.2b): positive floor and finite ceiling for nonzero cell masses. -/
theorem finset_pos_min_and_max {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (L : ℕ) (ν : Fin L → ContValuation D) (hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤) :
    ∃ (rmin Mmax : ℝ), 0 < rmin ∧ 0 ≤ Mmax ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) = 0 ∨ ENNReal.ofReal rmin ≤ ν i (P.A S)) ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) ≤ ENNReal.ofReal Mmax) := by
  classical
  have hA_lt (i : Fin L) (S : Finset D) : ν i (P.A S) < ⊤ :=
    lt_of_le_of_lt ((ν i).mono _ _ (Set.subset_univ _)) (hfin i)
  let posPairs : Finset (Fin L × Finset D) :=
    ((Finset.univ : Finset (Fin L)).product P.R).filter fun p => ν p.1 (P.A p.2) ≠ 0
  let posVals : Finset ℝ := posPairs.image fun p => (ν p.1 (P.A p.2)).toReal
  let rmin : ℝ := if h : posVals.Nonempty then posVals.min' h else 1
  have hrmin_pos : 0 < rmin := by
    by_cases h : posVals.Nonempty
    · simp only [rmin, h, ↓reduceDIte]
      obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (posVals.min'_mem h)
      have hne : ν p.1 (P.A p.2) ≠ 0 := (Finset.mem_filter.mp hp).2
      rw [← heq]
      exact ENNReal.toReal_pos hne (ne_of_lt (hA_lt p.1 p.2))
    · simp only [rmin, h, ↓reduceDIte]; exact one_pos
  let Mmax : ℝ := ∑ i : Fin L, (ν i (ScottOpen.univ D)).toReal
  have hMmax_nonneg : 0 ≤ Mmax := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨rmin, Mmax, hrmin_pos, hMmax_nonneg, ?_, ?_⟩
  · intro i S hS
    by_cases h0 : ν i (P.A S) = 0
    · exact Or.inl h0
    · right
      have hp : (i, S) ∈ posPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hS⟩, h0⟩
      have hmem : (ν i (P.A S)).toReal ∈ posVals :=
        Finset.mem_image.mpr ⟨(i, S), hp, rfl⟩
      have hle : rmin ≤ (ν i (P.A S)).toReal := by
        by_cases hne : posVals.Nonempty
        · simp only [rmin, hne, ↓reduceDIte]
          exact Finset.min'_le posVals _ hmem
        · exact (hne ⟨_, hmem⟩).elim
      have hlt : ν i (P.A S) < ⊤ := hA_lt i S
      rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
      exact ENNReal.ofReal_le_ofReal hle
  · intro i S hS
    have hleA : ν i (P.A S) ≤ ν i (ScottOpen.univ D) :=
      (ν i).mono _ _ (Set.subset_univ _)
    have hle : (ν i (P.A S)).toReal ≤ (ν i (ScottOpen.univ D)).toReal :=
      ENNReal.toReal_mono (ne_of_lt (hfin i)) hleA
    have hsum : (ν i (ScottOpen.univ D)).toReal ≤ Mmax := by
      simpa [Mmax] using
        (Finset.single_le_sum (f := fun j => (ν j (ScottOpen.univ D)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i) :
          (ν i (ScottOpen.univ D)).toReal ≤ ∑ j : Fin L, (ν j (ScottOpen.univ D)).toReal)
    have hlt : ν i (P.A S) < ⊤ := hA_lt i S
    rw [← ENNReal.ofReal_toReal (ne_of_lt hlt)]
    exact ENNReal.ofReal_le_ofReal (hle.trans hsum)

namespace TentParams
/-- **Subgoal** (Component 7.2): choose tent parameters placing cell masses on the plateau. -/
theorem choose {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (L : ℕ) (ν : Fin L → ContValuation D) (hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤) :
    ∃ p : TentParams,
      eta P p ≤ ε ∧
      eta P p < 1 / 2 ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) < ENNReal.ofReal p.K0) ∧
      (∀ (i : Fin L) (S : Finset D), S ∈ P.R →
        ν i (P.A S) = 0 ∨ ENNReal.ofReal p.a1 ≤ ν i (P.A S)) := by
  obtain ⟨rmin, Mmax, hrmin, hMmax, hlower, hupper⟩ := finset_pos_min_and_max P L ν hfin
  let b : ℝ := ε / ((P.R.card : ℝ) ^ 2 + 1)
  have hden : 0 < (P.R.card : ℝ) ^ 2 + 1 := by positivity
  have hb : 0 < b := div_pos hε0 hden
  let a : ℝ := rmin * Real.exp (-(1 / b))
  have ha : 0 < a := mul_pos hrmin (Real.exp_pos _)
  have ha1_eq : a * Real.exp (1 / b) = rmin := by
    dsimp only [a]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let K0 : ℝ := max rmin (Mmax + 1)
  have hK0 : a * Real.exp (1 / b) ≤ K0 := by rw [ha1_eq]; exact le_max_left _ _
  let p : TentParams := ⟨b, a, K0, hb, ha, hK0⟩
  have heta_le : eta P p ≤ ε := by
    unfold eta
    dsimp only [p, b]
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  have hMmax_lt_K0 : Mmax < p.K0 := by
    dsimp only [p, K0]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hK0_pos : 0 < p.K0 := lt_of_le_of_lt hMmax hMmax_lt_K0
  refine ⟨p, heta_le, lt_of_le_of_lt heta_le hεhalf, ?_, ?_⟩
  · intro i S hS
    exact lt_of_le_of_lt (hupper i S hS)
      ((ENNReal.ofReal_lt_ofReal_iff hK0_pos).mpr hMmax_lt_K0)
  · intro i S hS
    have : p.a1 = rmin := ha1_eq
    rw [this]
    exact hlower i S hS
end TentParams

/-- **Subgoal** (Component 7): finite-batch reaching via profile approxOp. -/
theorem component7_batch_reaching {D : Type*} [ContinuousDcpo D]
    (hFS : IsFSDomain D) (n : ℕ)
    (u x : Fin n → ContValuation D) (hwb : ∀ i, u i ≪ x i) :
    ∃ (f : D → D) (hf : IsFinitelySeparated f) (p : TentParams)
      (hEta : eta (component2_profile_anchor hf) p < 1 / 2),
      ∀ i, u i ≤ approxOp (component2_profile_anchor hf) p
        (ScottContinuous.comp hf.1 hf.1) (x i) := by
  classical
  haveI : DecidableEq D := Classical.typeDecidableEq D
  let ν : Fin n → ContValuation D :=
    fun i => Classical.choose (IsSimpleValuation.basis_interpolation (hwb i))
  have hν : ∀ i, IsSimpleValuation (ν i) ∧ u i ≪ ν i ∧ ν i ≤ x i :=
    fun i => Classical.choose_spec (IsSimpleValuation.basis_interpolation (hwb i))
  have hfin : ∀ i, ν i (ScottOpen.univ D) < ⊤ :=
    fun i => IsSimpleValuation.total_lt_top (hν i).1
  obtain ⟨ε, f, hf, hε0, hεhalf, hreach⟩ :=
    fin_batch_fs_pushforward_reach hFS n u ν fun i => (hν i).2.1
  set P := component2_profile_anchor hf
  have hg : ScottContinuous (f ∘ f) := ScottContinuous.comp hf.1 hf.1
  obtain ⟨p, heta_le, hEta, hupper, hlower⟩ :=
    TentParams.choose P hε0 hεhalf n ν hfin
  refine ⟨f, hf, p, hEta, fun i => ?_⟩
  intro U
  have h1 : u i U ≤ ENNReal.ofReal (1 - ε) * pushforward (f ∘ f) hg (ν i) U := hreach i U
  have h2 : ENNReal.ofReal (1 - ε) * pushforward (f ∘ f) hg (ν i) U ≤
      ENNReal.ofReal (1 - eta P p) * pushforward (f ∘ f) hg (ν i) U :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  have h3 : ENNReal.ofReal (1 - eta P p) * pushforward (f ∘ f) hg (ν i) U ≤
      approxOp P p hg (ν i) U :=
    approxOp.ge_on_plateau P p hg (ν i) (hfin i) (hupper i) (hlower i) U
  have h4 : approxOp P p hg (ν i) U ≤ approxOp P p hg (x i) U :=
    (component6_scott_continuous P p hEta hg).1 (hν i).2.2 U
  exact h1.trans (h2.trans (h3.trans h4))

end GoubaultLarrecq21
