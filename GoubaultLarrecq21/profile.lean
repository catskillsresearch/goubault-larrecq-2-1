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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- The profile map `k(x) = {m ∈ M | ¬ (f x ≤ m)}`. -/
noncomputable def profile {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x : D) : Finset D := by
  classical
  exact M.filter (fun m => ¬ f x ≤ m)

namespace profile

/-- **Subgoal** (profile): membership characterization. -/
theorem mem_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x m : D) :
    m ∈ profile M f x ↔ m ∈ M ∧ ¬ f x ≤ m := by
  classical
  simp [profile]

/-- **Subgoal** (profile): non-membership when `m ∈ M`. -/
theorem not_mem_iff {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    {m : D} (hm : m ∈ M) (x : D) :
    m ∉ profile M f x ↔ f x ≤ m := by
  rw [mem_iff]
  simp [hm]

/-- **Subgoal** (profile): `profile M f x ⊆ M`. -/
theorem subset_sep {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (x : D) :
    profile M f x ⊆ M := by
  intro m hm
  exact (mem_iff M f x m).mp hm |>.1

/-- **Subgoal** (profile): `profile M f` is monotone in `x` when `f` is monotone. -/
theorem mono {D : Type*} [Dcpo D] (M : Finset D) (f : D → D) (hmono : Monotone f) :
    Monotone (profile M f) := by
  intro x y hxy m hm
  rw [mem_iff] at hm ⊢
  exact ⟨hm.1, fun hfy => hm.2 ((hmono hxy).trans hfy)⟩

/-- **Subgoal** (profile): membership at `dSup` comes from some element of the directed set. -/
theorem exists_mem_of_dSup {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {s : Set D} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s)
    {m : D} (hm : m ∈ profile M f (Dcpo.dSup s hne hdir)) :
    ∃ d ∈ s, m ∈ profile M f d := by
  rcases (mem_iff M f _ m).mp hm with ⟨hmM, hnot⟩
  by_contra hall
  push Not at hall
  have hle : ∀ d ∈ s, f d ≤ m := fun d hd =>
    (not_mem_iff M f hmM d).mp (hall d hd)
  have hfub : ∀ y ∈ f '' s, y ≤ m := by
    rintro y ⟨d, hd, rfl⟩
    exact hle d hd
  exact hnot ((hf.2 s hne hdir).2 hfub)

/-- **Subgoal** (profile): `profile M f` attains its value at `dSup s` on some `d ∈ s`. -/
theorem attains_dSup {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) {s : Set D} (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) :
    ∃ d ∈ s, profile M f d = profile M f (Dcpo.dSup s hne hdir) := by
  classical
  set xSup := Dcpo.dSup s hne hdir
  set S := profile M f xSup
  have hchoose : ∀ m ∈ S, ∃ d ∈ s, m ∈ profile M f d := by
    intro m hm
    dsimp [S, xSup] at hm
    exact exists_mem_of_dSup M f hf (hm := hm)
  let dOf (m : D) (hm : m ∈ S) : D := Classical.choose (hchoose m hm)
  have hdOf (m : D) (hm : m ∈ S) : dOf m hm ∈ s ∧ m ∈ profile M f (dOf m hm) :=
    Classical.choose_spec (hchoose m hm)
  let Dfin := S.attach.image fun p => dOf p.1 p.2
  have hDfin_s : ∀ d ∈ Dfin, d ∈ s := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hdOf p.1 p.2).1
  obtain ⟨dStar, hdStar, hub⟩ := directedOn_finset_ub hne hdir Dfin hDfin_s
  refine ⟨dStar, hdStar, ?_⟩
  ext m
  constructor
  · intro hm
    have hxSup : dStar ≤ xSup := Dcpo.le_dSup s hne hdir hdStar
    exact mono M f hf.1 hxSup hm
  · intro hm
    have hmem : m ∈ profile M f (dOf m hm) := (hdOf m hm).2
    have hd_le : dOf m hm ≤ dStar :=
      hub (dOf m hm) (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_attach S _, rfl⟩)
    exact mono M f hf.1 hd_le hmem

end profile

end GoubaultLarrecq21
