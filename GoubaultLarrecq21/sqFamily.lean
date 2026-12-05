/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.WayBelow
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.IsFinitelySeparated

@[expose] public section

namespace GoubaultLarrecq21

def sqFamily {X : Type*} (H : Set (X → X)) : Set (X → X) :=
  (fun h : X → X => h ∘ h) '' H

namespace sqFamily

theorem nonempty {X : Type*} {H : Set (X → X)} (hH : H.Nonempty) :
    (sqFamily H).Nonempty := hH.image _

/-- **Subgoal** (Component 1): squares of finitely separated maps stay finitely separated. -/
theorem fs {X : Type*} [Dcpo X] {H : Set (X → X)}
    (hH : ∀ h ∈ H, IsFinitelySeparated h) :
    ∀ q ∈ sqFamily H, IsFinitelySeparated q := by
  rintro _ ⟨h, hh, rfl⟩
  exact IsFinitelySeparated.comp_self (hH h hh)

/-- **Subgoal** (Component 1.3a): repackage `Fin n` batch reaching for `List (X × X)`. -/
theorem batch_reaching_list {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i))
    (L : List (X × X)) (hL : ∀ pair ∈ L, pair.1 ≪ pair.2) :
    ∃ h ∈ H, ∀ pair ∈ L, pair.1 ≤ h pair.2 := by
  classical
  let n := L.length
  let u : Fin n → X := fun i => (L.get i).1
  let x : Fin n → X := fun i => (L.get i).2
  have hwb : ∀ i, u i ≪ x i := fun i => hL (L.get i) (List.get_mem L i)
  obtain ⟨h, hhH, hh⟩ := hH_batch n u x hwb
  refine ⟨h, hhH, ?_⟩
  intro pair hp
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  exact hh i

/-- **Subgoal** (Component 1): any two squares are jointly dominated by another square. -/
theorem dominated_pair {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i))
    {p q : X → X} (hpH : p ∈ H) (hqH : q ∈ H) :
    ∃ h ∈ H, p ∘ p ≤ h ∘ h ∧ q ∘ q ≤ h ∘ h := by
  classical
  have hp : IsFinitelySeparated p := hH_fs p hpH
  have hq : IsFinitelySeparated q := hH_fs q hqH
  obtain ⟨Mp, hMp⟩ := hp.2
  obtain ⟨Mq, hMq⟩ := hq.2
  let zp : X → X := fun m =>
    Classical.choose (WayBelow.interpolation (IsFinitelySeparated.wayBelow hp m))
  have hzp : ∀ m, p m ≪ zp m ∧ zp m ≪ m := fun m =>
    Classical.choose_spec (WayBelow.interpolation (IsFinitelySeparated.wayBelow hp m))
  let zq : X → X := fun m =>
    Classical.choose (WayBelow.interpolation (IsFinitelySeparated.wayBelow hq m))
  have hzq : ∀ m, q m ≪ zq m ∧ zq m ≪ m := fun m =>
    Classical.choose_spec (WayBelow.interpolation (IsFinitelySeparated.wayBelow hq m))
  let Lp1 := Mp.toList.map (fun m => (p m, zp m))
  let Lp2 := Mp.toList.map (fun m => (zp m, m))
  let Lq1 := Mq.toList.map (fun m => (q m, zq m))
  let Lq2 := Mq.toList.map (fun m => (zq m, m))
  let L := Lp1 ++ Lp2 ++ Lq1 ++ Lq2
  have hL : ∀ pair ∈ L, pair.1 ≪ pair.2 := by
    intro pair hpair
    simp only [L, Lp1, Lp2, Lq1, Lq2, List.mem_append, List.mem_map] at hpair
    rcases hpair with (((⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩)
    · exact (hzp m).1
    · exact (hzp m).2
    · exact (hzq m).1
    · exact (hzq m).2
  obtain ⟨h, hhH, hhL⟩ := batch_reaching_list H hH_batch L hL
  have hh_mono : Monotone h := (hH_fs h hhH).1.1
  refine ⟨h, hhH, ?_, ?_⟩
  · intro x
    obtain ⟨m, hm, hpxm, hmx⟩ := hMp x
    have hmL : m ∈ Mp.toList := Finset.mem_toList.mpr hm
    have h1 : p m ≤ h (zp m) := hhL (p m, zp m) (by
      simp only [L, Lp1, List.mem_append, List.mem_map]
      exact Or.inl <| Or.inl <| Or.inl ⟨m, hmL, rfl⟩)
    have h2 : zp m ≤ h m := hhL (zp m, m) (by
      simp only [L, Lp2, List.mem_append, List.mem_map]
      exact Or.inl <| Or.inl <| Or.inr ⟨m, hmL, rfl⟩)
    exact (hp.1.1 hpxm).trans (h1.trans ((hh_mono h2).trans (hh_mono (hh_mono hmx))))
  · intro x
    obtain ⟨m, hm, hqxm, hmx⟩ := hMq x
    have hmL : m ∈ Mq.toList := Finset.mem_toList.mpr hm
    have h1 : q m ≤ h (zq m) := hhL (q m, zq m) (by
      simp only [L, Lq1, List.mem_append, List.mem_map]
      exact Or.inl <| Or.inr ⟨m, hmL, rfl⟩)
    have h2 : zq m ≤ h m := hhL (zq m, m) (by
      simp only [L, Lq2, List.mem_append, List.mem_map]
      exact Or.inr ⟨m, hmL, rfl⟩)
    exact (hq.1.1 hqxm).trans (h1.trans ((hh_mono h2).trans (hh_mono (hh_mono hmx))))

/-- **Subgoal** (Component 1): the squared family is directed. -/
theorem directed {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    DirectedOn (· ≤ ·) (sqFamily H) := by
  rintro _ ⟨p, hpH, rfl⟩ _ ⟨q, hqH, rfl⟩
  obtain ⟨h, hhH, hp_le, hq_le⟩ := dominated_pair H hH_fs hH_batch hpH hqH
  exact ⟨h ∘ h, ⟨h, hhH, rfl⟩, hp_le, hq_le⟩

/-- **Subgoal** (Component 1): pointwise LUB of the squared family is `id`. -/
theorem isLUB {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i))
    (x : X) :
    IsLUB ((fun q : X → X => q x) '' sqFamily H) x := by
  constructor
  · rintro _ ⟨f, hf, rfl⟩
    exact IsFinitelySeparated.le_id (fs hH_fs f hf) x
  · intro y hy
    rw [← ContinuousDcpo.wayBelow_dSup x]
    apply (Dcpo.isLUB_dSup {u : X | u ≪ x}
      (ContinuousDcpo.wayBelow_nonempty x) (ContinuousDcpo.wayBelow_directed x)).2
    intro u hu
    obtain ⟨z, huz, hzx⟩ := WayBelow.interpolation hu
    have hL : ∀ pair ∈ [(u, z), (z, x)], pair.1 ≪ pair.2 := by
      intro pair hpair
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with rfl | rfl
      · exact huz
      · exact hzx
    obtain ⟨h, hhH, hhL⟩ := batch_reaching_list H hH_batch [(u, z), (z, x)] hL
    have h1 : u ≤ h z := hhL (u, z) (by simp)
    have h2 : z ≤ h x := hhL (z, x) (by simp)
    have hhhx : h (h x) ≤ y := hy ⟨h ∘ h, ⟨h, hhH, rfl⟩, rfl⟩
    exact h1.trans (((hH_fs h hhH).1.1 h2).trans hhhx)

end sqFamily

end GoubaultLarrecq21
