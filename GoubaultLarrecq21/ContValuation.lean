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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

structure ContValuation.{u} (D : Type u) [Dcpo D] where
  toFun : ScottOpen D → ℝ≥0∞
  strict : ∀ U : ScottOpen D, U.carrier = ∅ → toFun U = 0
  mono : ∀ U V : ScottOpen D, U.carrier ⊆ V.carrier → toFun U ≤ toFun V
  modular : ∀ U V UcupV UcapV : ScottOpen D,
    UcupV.carrier = U.carrier ∪ V.carrier →
    UcapV.carrier = U.carrier ∩ V.carrier →
    toFun U + toFun V = toFun UcupV + toFun UcapV
  -- Index universe fixed to `u` so `ContValuation D` does not carry a free universe metavar.
  scott : ∀ (ι : Type u) (U : ι → ScottOpen D) (Utop : ScottOpen D),
    Nonempty ι →
    Directed (· ⊆ ·) (fun i => (U i).carrier) →
    Utop.carrier = ⋃ i, (U i).carrier →
    toFun Utop = ⨆ i, toFun (U i)

instance {D : Type*} [Dcpo D] : CoeFun (ContValuation D) (fun _ => ScottOpen D → ℝ≥0∞) where
  coe := ContValuation.toFun

instance {D : Type*} [Dcpo D] : PartialOrder (ContValuation D) where
  le μ ν := ∀ U, μ U ≤ ν U
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 U := (h1 U).trans (h2 U)
  le_antisymm μ ν h1 h2 := by
    cases μ; cases ν; congr; funext U; exact le_antisymm (h1 U) (h2 U)

instance instDcpoContValuation (D : Type*) [Dcpo D] : Dcpo (ContValuation D) := sorry

instance instContinuousDcpoContValuation (D : Type*) [ContinuousDcpo D] :
    ContinuousDcpo (ContValuation D) := sorry

namespace ContValuation

variable {D : Type*} [Dcpo D]

noncomputable def zero : ContValuation D where
  toFun := fun _ => 0
  strict := by intros; rfl
  mono := by intros; exact bot_le
  modular := by intros; simp
  scott := by intros; simp

noncomputable def smul (c : ℝ≥0∞) (μ : ContValuation D) : ContValuation D := sorry

noncomputable def add (μ ν : ContValuation D) : ContValuation D := sorry

theorem finsetSum_exists {ι : Type*} (s : Finset ι) (v : ι → ContValuation D) :
    ∃ μ : ContValuation D, ∀ U, μ U = ∑ i ∈ s, (v i) U := sorry

noncomputable def finsetSum {ι : Type*} (s : Finset ι) (v : ι → ContValuation D) :
    ContValuation D :=
  Classical.choose (finsetSum_exists s v)

theorem finsetSum_apply {ι : Type*} (s : Finset ι) (v : ι → ContValuation D)
    (U : ScottOpen D) :
    finsetSum s v U = ∑ i ∈ s, (v i) U :=
  Classical.choose_spec (finsetSum_exists s v) U

theorem congr_carrier (μ : ContValuation D) {U V : ScottOpen D}
    (h : U.carrier = V.carrier) : μ U = μ V :=
  le_antisymm (μ.mono U V h.le) (μ.mono V U h.symm.le)

end ContValuation

end GoubaultLarrecq21
