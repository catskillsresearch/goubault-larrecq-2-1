/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo

@[expose] public section

namespace GoubaultLarrecq21

/-- A map is Scott-continuous iff it is monotone and preserves directed suprema. -/
def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

namespace ScottContinuous

/-- **Subgoal** (Scott continuity): composition of Scott-continuous maps is Scott-continuous.
Argument adapted from DomainTheory `ScottMap.preservesDirectedSup_comp` (complete-lattice
`sSup` form) to the unpointed `Dcpo` / `IsLUB` packaging. -/
theorem comp {α β γ : Type*} [Dcpo α] [Dcpo β] [Dcpo γ]
    {g : β → γ} {f : α → β} (hg : ScottContinuous g) (hf : ScottContinuous f) :
    ScottContinuous (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun s hne hdir => ?_⟩
  have hdir' : DirectedOn (· ≤ ·) (f '' s) := by
    intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
    exact ⟨f c, Set.mem_image_of_mem f hc, hf.1 hac, hf.1 hbc⟩
  have hne' : (f '' s).Nonempty := hne.image _
  have heq : Dcpo.dSup (f '' s) hne' hdir' = f (Dcpo.dSup s hne hdir) :=
    IsLUB.unique (Dcpo.isLUB_dSup (f '' s) hne' hdir') (hf.2 s hne hdir)
  have hLUB : IsLUB (g '' (f '' s)) (g (Dcpo.dSup (f '' s) hne' hdir')) :=
    hg.2 (f '' s) hne' hdir'
  rwa [← Set.image_comp, heq] at hLUB

end ScottContinuous

end GoubaultLarrecq21
