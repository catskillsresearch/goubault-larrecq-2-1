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
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.cellVal

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- Real-valued pushforward cell mass (passs1 Layer 6.2). -/
noncomputable def cellPushReal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (V : Finset D) (U : ScottOpen D) : ℝ := by
  classical
  exact if hfin : μ (P.A V) < ⊤ then
    (pushforward (f ∘ f) hg (cellVal P μ V hfin) U).toReal
  else 0

namespace cellPushReal

end cellPushReal

end GoubaultLarrecq21