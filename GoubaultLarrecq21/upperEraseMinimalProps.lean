/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ProfileData

@[expose] public section

namespace GoubaultLarrecq21

open Finset

/-- **Subgoal** (Component 3): erasing a `⊆`-minimal element of an upper finset. -/
theorem upper_erase_minimal_props {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (W : Finset (Finset D)) (hW_sub : W ⊆ P.R)
    (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W)
    {Sm : Finset D} (hSmW : Sm ∈ W) (hSm_min : ∀ T ∈ W, T ⊆ Sm → T = Sm) :
    let W₀ := W.erase Sm
    W₀ ⊆ P.R ∧
      (∀ T₁ ∈ W₀, ∀ T₂ ∈ P.R, T₁ ⊆ T₂ → T₂ ∈ W₀) ∧
      (∀ T ∈ P.R, Sm ⊂ T → T ∈ W₀) ∧
      W = insert Sm W₀ ∧
      Sm ∉ W₀ ∧
      W₀.card < W.card := by
  classical
  intro W₀
  dsimp only [W₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT; exact hW_sub (mem_of_mem_erase hT)
  · intro T₁ hT₁ T₂ hT₂ hle
    have hT₁W : T₁ ∈ W := mem_of_mem_erase hT₁
    refine mem_erase.mpr ⟨?_, hW_up T₁ hT₁W T₂ hT₂ hle⟩
    intro hT₂Sm
    subst hT₂Sm
    exact (mem_erase.mp hT₁).1 (hSm_min T₁ hT₁W hle)
  · intro T hTR hSmT
    have hTW : T ∈ W := hW_up Sm hSmW T hTR (le_of_lt hSmT)
    exact mem_erase.mpr ⟨hSmT.ne.symm, hTW⟩
  · exact (insert_erase hSmW).symm
  · exact notMem_erase Sm W
  · exact card_erase_lt_of_mem hSmW

end GoubaultLarrecq21