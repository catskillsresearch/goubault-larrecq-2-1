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

namespace GoubaultLarrecq21

structure ScottOpen (α : Type*) [Dcpo α] where
  carrier : Set α
  isUpper : IsUpperSet carrier
  scott : ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
    Dcpo.dSup s hne hdir ∈ carrier → ∃ x ∈ s, x ∈ carrier

instance {α : Type*} [Dcpo α] : SetLike (ScottOpen α) α where
  coe := ScottOpen.carrier
  coe_injective := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr

namespace ScottOpen

def empty (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := ∅
  isUpper := isUpperSet_empty
  scott := fun _ _ _ h => h.elim

def univ (D : Type*) [Dcpo D] : ScottOpen D where
  carrier := Set.univ
  isUpper := isUpperSet_univ
  scott := fun _ ⟨x, hx⟩ _ _ => ⟨x, hx, trivial⟩

/-- **Subgoal** (Scott topology): directed-suprema accessibility for binary unions. -/
theorem union_scott {D : Type*} [Dcpo D] (U V : ScottOpen D) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ (U.carrier ∪ V.carrier) →
      ∃ x ∈ s, x ∈ (U.carrier ∪ V.carrier) := by
  intro s hne hdir hsup
  rcases hsup with hU | hV
  · obtain ⟨x, hx, hxU⟩ := U.scott s hne hdir hU
    exact ⟨x, hx, Or.inl hxU⟩
  · obtain ⟨x, hx, hxV⟩ := V.scott s hne hdir hV
    exact ⟨x, hx, Or.inr hxV⟩

/-- **Subgoal** (Scott topology): directed-suprema accessibility for binary intersections. -/
theorem inter_scott {D : Type*} [Dcpo D] (U V : ScottOpen D) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ (U.carrier ∩ V.carrier) →
      ∃ x ∈ s, x ∈ (U.carrier ∩ V.carrier) := by
  intro s hne hdir ⟨hU, hV⟩
  obtain ⟨x, hx, hxU⟩ := U.scott s hne hdir hU
  obtain ⟨y, hy, hyV⟩ := V.scott s hne hdir hV
  obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
  exact ⟨z, hz, U.isUpper hxz hxU, V.isUpper hyz hyV⟩

/-- **Subgoal** (Scott topology): Scott-continuous preimages preserve accessibility. -/
theorem preimage_scott {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (U : ScottOpen E) :
    ∀ (s : Set D) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      Dcpo.dSup s hne hdir ∈ (g ⁻¹' U.carrier) →
      ∃ x ∈ s, x ∈ (g ⁻¹' U.carrier) := by
  intro s hne hdir hsup
  have hne' : (g '' s).Nonempty := hne.image _
  have hdir' : DirectedOn (· ≤ ·) (g '' s) := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨g z, Set.mem_image_of_mem g hz, hg.1 hxz, hg.1 hyz⟩
  have heq : Dcpo.dSup (g '' s) hne' hdir' = g (Dcpo.dSup s hne hdir) :=
    IsLUB.unique (Dcpo.isLUB_dSup _ _ _) (hg.2 s hne hdir)
  have hU : Dcpo.dSup (g '' s) hne' hdir' ∈ U.carrier := by
    rw [heq]; exact hsup
  obtain ⟨y, hy, hyU⟩ := U.scott (g '' s) hne' hdir' hU
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hx, hyU⟩

def union {D : Type*} [Dcpo D] (U V : ScottOpen D) : ScottOpen D where
  carrier := U.carrier ∪ V.carrier
  isUpper := U.isUpper.union V.isUpper
  scott := union_scott U V

def inter {D : Type*} [Dcpo D] (U V : ScottOpen D) : ScottOpen D where
  carrier := U.carrier ∩ V.carrier
  isUpper := U.isUpper.inter V.isUpper
  scott := inter_scott U V

/-- Finite union of Scott-opens (Jones dissections / Lemma 5.3). -/
noncomputable def finsetUnion {D : Type*} [Dcpo D] {ι : Type*} (s : Finset ι)
    (U : ι → ScottOpen D) : ScottOpen D where
  carrier := ⋃ i ∈ s, (U i).carrier
  isUpper := by
    intro a b hab ha
    obtain ⟨i, hi, hai⟩ := (Set.mem_iUnion₂).1 ha
    exact (Set.mem_iUnion₂).2 ⟨i, hi, (U i).isUpper hab hai⟩
  scott := by
    intro S hne hdir hsup
    obtain ⟨i, hi, hsupi⟩ := (Set.mem_iUnion₂).1 hsup
    obtain ⟨x, hxS, hxU⟩ := (U i).scott S hne hdir hsupi
    exact ⟨x, hxS, (Set.mem_iUnion₂).2 ⟨i, hi, hxU⟩⟩

@[simp] theorem finsetUnion_carrier {D : Type*} [Dcpo D] {ι : Type*} (s : Finset ι)
    (U : ι → ScottOpen D) :
    (finsetUnion s U).carrier = ⋃ i ∈ s, (U i).carrier :=
  rfl

/-- Finite intersection of Scott-opens (Jones Lemma 5.3 boolean atoms).
Empty intersection is the whole space. -/
noncomputable def finsetInter {D : Type*} [Dcpo D] {ι : Type*} (s : Finset ι)
    (U : ι → ScottOpen D) : ScottOpen D where
  carrier := ⋂ i ∈ s, (U i).carrier
  isUpper := by
    intro a b hab ha
    simp only [Set.mem_iInter] at ha ⊢
    intro i hi
    exact (U i).isUpper hab (ha i hi)
  scott := by
    intro S hne hdir hsup
    simp only [Set.mem_iInter] at hsup ⊢
    classical
    have hpt : ∀ i ∈ s, ∃ x ∈ S, x ∈ (U i).carrier := fun i hi =>
      (U i).scott S hne hdir (hsup i hi)
    -- Collect one witness per index and take a directed upper bound in `S`.
    let A : Finset D :=
      s.attach.image fun i : { x // x ∈ s } => Classical.choose (hpt i.1 i.2)
    have hA_s : ∀ a ∈ A, a ∈ S := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact (Classical.choose_spec (hpt i.1 i.2)).1
    obtain ⟨d, hdS, hdub⟩ := directedOn_finset_ub hne hdir A hA_s
    refine ⟨d, hdS, fun i hi => ?_⟩
    have hmem : Classical.choose (hpt i hi) ∈ A :=
      Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach s ⟨i, hi⟩, rfl⟩
    exact (U i).isUpper (hdub _ hmem) (Classical.choose_spec (hpt i hi)).2

@[simp] theorem finsetInter_carrier {D : Type*} [Dcpo D] {ι : Type*} (s : Finset ι)
    (U : ι → ScottOpen D) :
    (finsetInter s U).carrier = ⋂ i ∈ s, (U i).carrier :=
  rfl

def preimage {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (U : ScottOpen E) : ScottOpen D where
  carrier := g ⁻¹' U.carrier
  isUpper := fun _ _ hxy hx => U.isUpper (hg.1 hxy) hx
  scott := preimage_scott g hg U

/-- **Subgoal** (Scott topology): complement of a finite union of principal ideals is Scott-open. -/
theorem compl_finset_Iic {D : Type*} [Dcpo D] {m : ℕ} (y : Fin m → D) (J : Finset (Fin m)) :
    ∃ U : ScottOpen D, U.carrier = {x : D | ∀ j ∈ J, ¬ x ≤ y j} := by
  classical
  refine ⟨{
    carrier := {x : D | ∀ j ∈ J, ¬ x ≤ y j}
    isUpper := by
      intro a b hab ha j hj
      exact fun hbj => ha j hj (hab.trans hbj)
    scott := by
      intro s hne hdir hsup
      by_contra hnone
      push Not at hnone
      have hcover : ∀ d ∈ s, ∃ j ∈ J, d ≤ y j := by
        intro d hd
        have : ¬ ∀ j ∈ J, ¬ d ≤ y j := hnone d hd
        push Not at this
        exact this
      obtain ⟨j, hj, hcof⟩ :=
        directed_finset_cover_cofinal hne hdir J (fun d j => d ≤ y j) hcover
      have hy_ub : y j ∈ upperBounds s := by
        intro a ha
        obtain ⟨a', _, haa', ha'y⟩ := hcof a ha
        exact haa'.trans ha'y
      have : Dcpo.dSup s hne hdir ≤ y j := (Dcpo.isLUB_dSup s hne hdir).2 hy_ub
      exact hsup j hj this
  }, rfl⟩

/-- Jones' `V_b = {x | b ≪ x}`: Scott-open on a continuous dcpo. -/
def wayBelow {D : Type*} [ContinuousDcpo D] (b : D) : ScottOpen D where
  carrier := {x : D | b ≪ x}
  isUpper := fun _ _ hxy hx => WayBelow.trans_le hx hxy
  scott := by
    intro s hne hdir hb
    obtain ⟨z, hbz, hzs⟩ := WayBelow.interpolation hb
    obtain ⟨x, hx, hzx⟩ := hzs s hne hdir le_rfl
    exact ⟨x, hx, WayBelow.trans_le hbz hzx⟩

theorem wayBelow_mem {D : Type*} [ContinuousDcpo D] (b x : D) :
    x ∈ (wayBelow b).carrier ↔ b ≪ x :=
  Iff.rfl

/-- Principal upper set `↑x = {z | x ≤ z}`; Scott-open on a continuous dcpo. -/
def Ici {D : Type*} [ContinuousDcpo D] (x₀ : D) : ScottOpen D where
  carrier := {z | x₀ ≤ z}
  isUpper := fun a b hab ha => Set.mem_ofPred.mpr ((Set.mem_ofPred.mp ha).trans hab)
  scott := by
    intro s hne hdir hxsup
    have hxle : x₀ ≤ Dcpo.dSup s hne hdir := hxsup
    simpa using ContinuousDcpo.exists_ge_of_le_dSup (x := x₀) (s := s) hne hdir hxle

theorem eq_iUnion_wayBelow {D : Type*} [ContinuousDcpo D] (O : ScottOpen D) :
    O.carrier = ⋃ x ∈ O.carrier, (wayBelow x).carrier := by
  ext y
  constructor
  · intro hy
    have hne : {x : D | x ≪ y}.Nonempty := ContinuousDcpo.wayBelow_nonempty y
    have hdir : DirectedOn (· ≤ ·) {x : D | x ≪ y} := ContinuousDcpo.wayBelow_directed y
    have hsup : Dcpo.dSup {x | x ≪ y} hne hdir = y := ContinuousDcpo.wayBelow_dSup y
    have hy' : Dcpo.dSup {x | x ≪ y} hne hdir ∈ O.carrier := by
      rwa [hsup]
    obtain ⟨x, hxWB, hxO⟩ := O.scott _ hne hdir hy'
    exact (Set.mem_iUnion₂).2 ⟨x, hxO, (wayBelow_mem x y).mpr hxWB⟩
  · intro hy
    obtain ⟨x, hxO, hyx⟩ := (Set.mem_iUnion₂).1 hy
    exact O.isUpper (WayBelow.le ((wayBelow_mem x y).mp hyx)) hxO
end ScottOpen

end GoubaultLarrecq21
