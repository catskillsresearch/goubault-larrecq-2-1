/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.upperPreimageScottOpen

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): anchor domination (passs1 Theorem 3.3). -/
theorem component3_anchor_dom {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) (hS : S ∈ P.R) (hfin : μ (P.A S) < ⊤)
    (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :
    pushforward (f ∘ f) hg (cellVal P μ S hfin) U ≤
      (μ (P.A S) - μ (P.B S)) * dirac (P.h S hS) U :=
  anchor_dom P μ S hS hfin hg U

namespace ScottOpen
/-- **Subgoal** (Component 3.4c): Scott-open preimage of an upper finset `W ⊆ R`
(alias of `upper_preimage_scottOpen`). -/
theorem upper_preimage {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (W : Finset (Finset D)) (hW_sub : W ⊆ P.R)
    (hW_up : ∀ S ∈ W, ∀ T ∈ P.R, S ⊆ T → T ∈ W) :
    ∃ UW : ScottOpen D, (UW : Set D) = P.k ⁻¹' (W : Set (Finset D)) :=
  upper_preimage_scottOpen P W hW_sub hW_up
end ScottOpen

end GoubaultLarrecq21
