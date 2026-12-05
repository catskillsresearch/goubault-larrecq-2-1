/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottContinuous
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation

@[expose] public section

open scoped ENNReal BigOperators

universe u

namespace GoubaultLarrecq21

/-- Pushforward of a continuous valuation along a Scott-continuous map. -/
noncomputable def pushforward {D E : Type u} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D) : ContValuation E where
  toFun := fun U => μ (ScottOpen.preimage g hg U)
  strict := by
    intro U hU
    exact μ.strict _ (by simp [ScottOpen.preimage, hU])
  mono := by
    intro U V h
    exact μ.mono _ _ fun x hx => h hx
  modular := by
    intro U V Ucup Ucap hcup hcap
    refine μ.modular _ _ _ _ ?_ ?_
    · simp [ScottOpen.preimage, hcup]
    · simp [ScottOpen.preimage, hcap]
  scott := by
    intro ι U Utop hι hdir hUnion
    let V : ι → ScottOpen D := fun i => ScottOpen.preimage g hg (U i)
    let Vtop : ScottOpen D := ScottOpen.preimage g hg Utop
    have hdirV : Directed (· ⊆ ·) (fun i => (V i).carrier) := fun i j => by
      obtain ⟨k, hik, hjk⟩ := hdir i j
      exact ⟨k, Set.preimage_mono hik, Set.preimage_mono hjk⟩
    have hUnionV : Vtop.carrier = ⋃ i, (V i).carrier := by
      simp [V, Vtop, ScottOpen.preimage, hUnion, Set.preimage_iUnion]
    exact μ.scott ι V Vtop hι hdirV hUnionV

namespace pushforward

/-- Pointwise domination of valuations lifts to pushforward. -/
theorem le_apply_of_forall_le {D E : Type u} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) {ν ρ : ContValuation D}
    (hle : ∀ U, ν U ≤ ρ U) (U : ScottOpen E) :
    pushforward g hg ν U ≤ pushforward g hg ρ U :=
  hle (ScottOpen.preimage g hg U)

/-- Pointwise equality of valuations lifts to pushforward. -/
theorem apply_eq_of_forall_eq {D E : Type u} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) {ν ρ : ContValuation D}
    (heq : ∀ U, ν U = ρ U) (U : ScottOpen E) :
    pushforward g hg ν U = pushforward g hg ρ U :=
  heq (ScottOpen.preimage g hg U)

/-- Pushforward distributes over pointwise addition. -/
theorem add {D E : Type u} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (ν ρ : ContValuation D) (U : ScottOpen E) :
    pushforward g hg (ContValuation.add ν ρ) U =
      pushforward g hg ν U + pushforward g hg ρ U := rfl

/-- **Subgoal** (pushforward): Scott continuity of `U ↦ g_*μ(U)` in the open argument. -/
theorem scott {D E : Type u} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D)
    (ι : Type u) (U : ι → ScottOpen E) (Utop : ScottOpen E)
    (hι : Nonempty ι) (hdir : Directed (· ⊆ ·) (fun i => (U i).carrier))
    (hUtop : Utop.carrier = ⋃ i, (U i).carrier) :
    pushforward g hg μ Utop = ⨆ i, pushforward g hg μ (U i) :=
  (pushforward g hg μ).scott ι U Utop hι hdir hUtop

end pushforward

end GoubaultLarrecq21
