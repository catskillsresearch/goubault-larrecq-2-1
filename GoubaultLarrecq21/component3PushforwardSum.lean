/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.telescopingInter

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): pushforward splits over cells (passs1 `component3_pushforward_sum`). -/
theorem component3_pushforward_sum {D : Type*} [Dcpo D] [DecidableEq D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (hfinD : μ (ScottOpen.univ D) < ⊤)
    (hg : ScottContinuous (f ∘ f)) (U : ScottOpen D) :
    ∑ S ∈ P.R,
        pushforward (f ∘ f) hg
          (cellVal P μ S (lt_of_le_of_lt (μ.mono _ _ (Set.subset_univ _)) hfinD)) U =
      pushforward (f ∘ f) hg μ U := by
  classical
  set V := ScottOpen.preimage (f ∘ f) hg U
  have hR_univ : (ScottOpen.univ D : Set D) = P.k ⁻¹' (P.R : Set (Finset D)) := by
    ext x
    simp only [ScottOpen.univ, Set.mem_preimage, Set.mem_univ, iff_true]
    exact ⟨fun _ => ProfileData.mem_R P x, fun _ => trivial⟩
  have hV_fin : μ ((ScottOpen.univ D).inter V) < ⊤ := by
    have hle : ((ScottOpen.univ D).inter V).carrier ⊆ (ScottOpen.univ D).carrier := by
      simp [ScottOpen.inter]
    exact lt_of_le_of_lt (μ.mono _ _ hle) hfinD
  have huniv_inter (O : ScottOpen D) :
      (O.inter (ScottOpen.univ D)).carrier = O.carrier := by
    ext x; simp [ScottOpen.inter, ScottOpen.univ]
  have h1 := telescoping_inter P μ V P.R.card P.R rfl (Finset.Subset.refl _)
    (fun _ _ _ hT _ => hT) (ScottOpen.univ D) hR_univ hV_fin
  have huniv_V : ((ScottOpen.univ D).inter V).carrier = V.carrier := by
    simpa [ScottOpen.inter, and_comm] using huniv_inter V
  dsimp [pushforward, cellVal, diffVal, V]
  rw [μ.congr_carrier huniv_V] at h1
  exact h1

end GoubaultLarrecq21