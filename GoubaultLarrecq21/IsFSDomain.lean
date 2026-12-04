/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottContinuous
public import GoubaultLarrecq21.WayBelow
public import GoubaultLarrecq21.ContinuousDcpo
public import GoubaultLarrecq21.IsFinitelySeparated

@[expose] public section

namespace GoubaultLarrecq21

def IsFSDomain (α : Type*) [Dcpo α] : Prop :=
  ∃ (F : Set (α → α)),
    F.Nonempty ∧
    DirectedOn (· ≤ ·) F ∧
    (∀ f ∈ F, IsFinitelySeparated f) ∧
    ∀ x : α, IsLUB ((fun f : α → α => f x) '' F) x

namespace IsFSDomain

/-- Every FS-domain is a continuous dcpo. -/
noncomputable def implies_continuous {D : Type*} [Dcpo D] (hFS : IsFSDomain D) :
    ContinuousDcpo D :=
  let F := Classical.choose hFS
  have hF := Classical.choose_spec hFS
  have hFne : F.Nonempty := hF.1
  have hFdir : DirectedOn (· ≤ ·) F := hF.2.1
  have hFfs : ∀ f ∈ F, IsFinitelySeparated f := hF.2.2.1
  have hFlub : ∀ x : D, IsLUB ((fun f : D → D => f x) '' F) x := hF.2.2.2
  have hFx_ne : ∀ x, ((fun f : D → D => f x) '' F).Nonempty := fun _ => hFne.image _
  have hFx_dir : ∀ x, DirectedOn (· ≤ ·) ((fun f : D → D => f x) '' F) := by
    intro x a ha b hb
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨g, hg, rfl⟩ := hb
    obtain ⟨h, hh, hfh, hgh⟩ := hFdir f hf g hg
    exact ⟨h x, Set.mem_image_of_mem _ hh, hfh x, hgh x⟩
  have hFx_dSup :
      ∀ x, Dcpo.dSup ((fun f : D → D => f x) '' F) (hFx_ne x) (hFx_dir x) = x :=
    fun x => IsLUB.unique (Dcpo.isLUB_dSup _ _ _) (hFlub x)
  have hne : ∀ x : D, {u : D | u ≪ x}.Nonempty := by
    intro x
    obtain ⟨f, hf⟩ := hFne
    exact ⟨f x, IsFinitelySeparated.wayBelow (hFfs f hf) x⟩
  have hdir : ∀ x : D, DirectedOn (· ≤ ·) {u : D | u ≪ x} := by
    intro x u hu v hv
    have hx_le : x ≤ Dcpo.dSup ((fun f : D → D => f x) '' F) (hFx_ne x) (hFx_dir x) :=
      (hFx_dSup x).symm.le
    obtain ⟨_, ⟨f, hf, rfl⟩, huf⟩ := hu _ (hFx_ne x) (hFx_dir x) hx_le
    obtain ⟨_, ⟨g, hg, rfl⟩, hvg⟩ := hv _ (hFx_ne x) (hFx_dir x) hx_le
    obtain ⟨h, hh, hfh, hgh⟩ := hFdir f hf g hg
    exact ⟨h x, IsFinitelySeparated.wayBelow (hFfs h hh) x,
      huf.trans (hfh x), hvg.trans (hgh x)⟩
  have hdSup : ∀ x : D, Dcpo.dSup {u : D | u ≪ x} (hne x) (hdir x) = x := by
    intro x
    refine le_antisymm ?_ ?_
    · exact Dcpo.dSup_le _ _ _ fun u hu => WayBelow.le hu
    · have hsub :
          ∀ a ∈ (fun f : D → D => f x) '' F,
            a ≤ Dcpo.dSup {u : D | u ≪ x} (hne x) (hdir x) := by
        intro a ha
        obtain ⟨f, hf, rfl⟩ := ha
        exact Dcpo.le_dSup _ _ _ (IsFinitelySeparated.wayBelow (hFfs f hf) x)
      have : Dcpo.dSup ((fun f : D → D => f x) '' F) (hFx_ne x) (hFx_dir x) ≤
          Dcpo.dSup {u : D | u ≪ x} (hne x) (hdir x) :=
        Dcpo.dSup_le _ _ _ hsub
      rwa [hFx_dSup x] at this
  { wayBelow_nonempty := hne, wayBelow_directed := hdir, wayBelow_dSup := hdSup }

lemma closed_under_retract {X Y : Type*} [Dcpo X] [Dcpo Y]
    (hFS : IsFSDomain X) (i : Y → X) (r : X → Y)
    (hi : ScottContinuous i) (hr : ScottContinuous r) (hri : ∀ y, r (i y) = y) :
    IsFSDomain Y := by
  classical
  obtain ⟨F, hFne, hFdir, hFfs, hFlub⟩ := hFS
  let G : Set (Y → Y) := (fun f : X → X => r ∘ f ∘ i) '' F
  refine ⟨G, hFne.image _, ?dir, ?fs, ?lub⟩
  · intro g₁ hg₁ g₂ hg₂
    obtain ⟨f₁, hf₁, rfl⟩ := hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := hg₂
    obtain ⟨f, hf, hf₁f, hf₂f⟩ := hFdir f₁ hf₁ f₂ hf₂
    refine ⟨r ∘ f ∘ i, Set.mem_image_of_mem _ hf, ?_, ?_⟩
    · intro y; exact hr.1 (hf₁f (i y))
    · intro y; exact hr.1 (hf₂f (i y))
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := hg
    refine ⟨ScottContinuous.comp hr (ScottContinuous.comp (hFfs f hf).1 hi), ?_⟩
    obtain ⟨M, hM⟩ := (hFfs f hf).2
    refine ⟨M.image r, fun y => ?_⟩
    obtain ⟨m, hm, hfm, hmi⟩ := hM (i y)
    refine ⟨r m, Finset.mem_image_of_mem r hm, hr.1 hfm, ?_⟩
    calc
      r m ≤ r (i y) := hr.1 hmi
      _ = y := hri y
  · intro y
    have hne : ((fun f : X → X => f (i y)) '' F).Nonempty := hFne.image _
    have hdir : DirectedOn (· ≤ ·) ((fun f : X → X => f (i y)) '' F) := by
      intro a ha b hb
      obtain ⟨f, hf, rfl⟩ := ha
      obtain ⟨g, hg, rfl⟩ := hb
      obtain ⟨h, hh, hfh, hgh⟩ := hFdir f hf g hg
      exact ⟨h (i y), Set.mem_image_of_mem _ hh, hfh (i y), hgh (i y)⟩
    have heq : Dcpo.dSup ((fun f : X → X => f (i y)) '' F) hne hdir = i y :=
      IsLUB.unique (Dcpo.isLUB_dSup _ _ _) (hFlub (i y))
    have hLUB_r : IsLUB (r '' ((fun f : X → X => f (i y)) '' F))
        (r (Dcpo.dSup ((fun f : X → X => f (i y)) '' F) hne hdir)) :=
      hr.2 _ hne hdir
    rw [heq, hri] at hLUB_r
    have hset : (fun g : Y → Y => g y) '' G =
        r '' ((fun f : X → X => f (i y)) '' F) := by
      ext z
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨f (i y), Set.mem_image_of_mem _ hf, rfl⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨r ∘ f ∘ i, Set.mem_image_of_mem _ hf, rfl⟩
    rwa [← hset] at hLUB_r

/-- **Subgoal** (FS-domain): directed-complete order on a subset closed under ambient
directed suprema, with the ambient (subtype) order. -/
noncomputable def dcpo_of_isLowerSet {X : Type*} [Dcpo X] (Y : Set X)
    (hClosed : ∀ (s : Set X) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      s ⊆ Y → Dcpo.dSup s hne hdir ∈ Y) :
    Dcpo {x // x ∈ Y} where
  toPartialOrder := Subtype.partialOrder _
  dSup s hne hdir :=
    ⟨Dcpo.dSup (Subtype.val '' s) (hne.image _)
      (fun a ha b hb => by
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
        exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩),
      hClosed _ (hne.image _) _
        (by rintro _ ⟨z, _, rfl⟩; exact z.2)⟩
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

/-- A lower subset of an FS-domain closed under directed suprema is itself an FS-domain
(under the induced `Dcpo` of `dcpo_of_isLowerSet`). -/
theorem subdcpo_of_isLowerSet {X : Type*} [Dcpo X] (hFS : IsFSDomain X)
    (Y : Set X) (hLower : IsLowerSet Y)
    (hClosed : ∀ (s : Set X) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      s ⊆ Y → Dcpo.dSup s hne hdir ∈ Y) :
    @IsFSDomain {x // x ∈ Y} (dcpo_of_isLowerSet Y hClosed) := by
  classical
  letI : Dcpo {x // x ∈ Y} := dcpo_of_isLowerSet Y hClosed
  obtain ⟨F, hFne, hFdir, hFfs, hFlub⟩ := hFS
  have hmaps : ∀ f ∈ F, ∀ y : {x // x ∈ Y}, f y.1 ∈ Y := by
    intro f hf y
    obtain ⟨_, M, hM⟩ := hFfs f hf
    obtain ⟨m, _, hfm, hmy⟩ := hM y.1
    exact hLower hfm (hLower hmy y.2)
  let restrict (f : X → X) (hf : f ∈ F) : {x // x ∈ Y} → {x // x ∈ Y} :=
    fun y => ⟨f y.1, hmaps f hf y⟩
  let G : Set ({x // x ∈ Y} → {x // x ∈ Y}) :=
    { g | ∃ f, ∃ hf : f ∈ F, g = restrict f hf }
  have hGne : G.Nonempty := by
    obtain ⟨f, hf⟩ := hFne
    exact ⟨restrict f hf, f, hf, rfl⟩
  refine ⟨G, hGne, ?dir, ?fs, ?lub⟩
  · intro g₁ hg₁ g₂ hg₂
    obtain ⟨f₁, hf₁, rfl⟩ := hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := hg₂
    obtain ⟨f, hf, hf₁f, hf₂f⟩ := hFdir f₁ hf₁ f₂ hf₂
    refine ⟨restrict f hf, ⟨f, hf, rfl⟩, ?_, ?_⟩
    · intro y; exact hf₁f y.1
    · intro y; exact hf₂f y.1
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := hg
    have hfSC := (hFfs f hf).1
    refine ⟨⟨fun a b hab => hfSC.1 hab, fun s hne hdir => ?_⟩, ?_⟩
    · have hneX : (Subtype.val '' s).Nonempty := hne.image _
      have hdirX : DirectedOn (· ≤ ·) (Subtype.val '' s) := fun a ha b hb => by
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        obtain ⟨c, hc, hac, hbc⟩ := hdir a' ha' b' hb'
        exact ⟨c.1, ⟨c, hc, rfl⟩, hac, hbc⟩
      have hLUBX := hfSC.2 (Subtype.val '' s) hneX hdirX
      constructor
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := hb
        change f a.1 ≤ (restrict f hf (Dcpo.dSup s hne hdir)).1
        dsimp [restrict, dcpo_of_isLowerSet]
        exact hLUBX.1 (Set.mem_image_of_mem f (Set.mem_image_of_mem Subtype.val ha))
      · intro u hu
        change (restrict f hf (Dcpo.dSup s hne hdir)).1 ≤ u.1
        dsimp [restrict, dcpo_of_isLowerSet]
        refine hLUBX.2 ?_
        intro z hz
        obtain ⟨x, hx, rfl⟩ := hz
        obtain ⟨a, ha, rfl⟩ := hx
        exact hu (Set.mem_image_of_mem (restrict f hf) ha)
    · obtain ⟨M, hM⟩ := (hFfs f hf).2
      refine ⟨Finset.subtype (· ∈ Y) M, fun y => ?_⟩
      obtain ⟨m, hm, hfm, hmy⟩ := hM y.1
      have hmY : m ∈ Y := hLower hmy y.2
      exact ⟨⟨m, hmY⟩, Finset.mem_subtype.mpr hm, hfm, hmy⟩
  · intro y
    have hLUBX := hFlub y.1
    constructor
    · intro b hb
      obtain ⟨g, hg, rfl⟩ := hb
      obtain ⟨f, hf, rfl⟩ := hg
      exact hLUBX.1 (Set.mem_image_of_mem (fun f : X → X => f y.1) hf)
    · intro u hu
      refine hLUBX.2 ?_
      intro a ha
      obtain ⟨f, hf, rfl⟩ := ha
      have hGy : restrict f hf ∈ G := ⟨f, hf, rfl⟩
      exact hu (Set.mem_image_of_mem (fun g : _ → _ => g y) hGy)

end IsFSDomain

end GoubaultLarrecq21
