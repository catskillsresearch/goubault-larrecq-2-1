/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.ContValuation

@[expose] public section

open scoped ENNReal BigOperators
open Classical

namespace GoubaultLarrecq21

/-- Dirac valuation `δ_x`. -/
noncomputable def dirac {D : Type*} [Dcpo D] (x : D) : ContValuation D where
  toFun := fun U => if x ∈ U.carrier then (1 : ℝ≥0∞) else 0
  strict := by
    intro U hU
    simp [hU]
  mono := by
    intro U V h
    split_ifs with hxU hxV hxV
    · exact le_rfl
    · exact (hxV (h hxU)).elim
    · exact bot_le
    · exact le_rfl
  modular := by
    intro U V Ucup Ucap hcup hcap
    by_cases hxU : x ∈ U.carrier <;> by_cases hxV : x ∈ V.carrier <;>
      simp [hxU, hxV, hcup, hcap]
  scott := by
    intro ι U Utop _hι _hdir hUnion
    by_cases hx : x ∈ Utop.carrier
    · have : ∃ i, x ∈ (U i).carrier := by
        simpa [hUnion] using hx
      obtain ⟨i, hi⟩ := this
      refine le_antisymm ?_ ?_
      · simp [hx]
        exact le_iSup_of_le i (by simp [hi])
      · exact iSup_le fun j => by split_ifs <;> simp
    · have hxj : ∀ j, x ∉ (U j).carrier := by
        intro j hj
        exact hx (hUnion ▸ Set.mem_iUnion.mpr ⟨j, hj⟩)
      simp [hx, hxj]

namespace dirac

/-- **Subgoal** (Dirac δ_x): existence form of the Dirac valuation. -/
theorem is_valuation {D : Type*} [Dcpo D] (x : D) :
    ∃ δ : ContValuation D,
      ∀ U : ScottOpen D,
        (x ∈ U.carrier → δ U = 1) ∧ (x ∉ U.carrier → δ U = 0) :=
  ⟨dirac x, fun U => by
    constructor
    · intro hx; simp [dirac, hx]
    · intro hx; simp [dirac, hx]⟩

/-- **Subgoal** (Dirac δ_x): evaluation of `dirac x` on a Scott-open. -/
theorem apply {D : Type*} [Dcpo D] (x : D) (U : ScottOpen D) :
    (x ∈ U.carrier → dirac x U = 1) ∧ (x ∉ U.carrier → dirac x U = 0) := by
  constructor <;> intro h <;> simp [dirac, h]

end dirac

end GoubaultLarrecq21
