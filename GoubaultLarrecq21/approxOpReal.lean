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
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus
public import GoubaultLarrecq21.psiBuf
public import GoubaultLarrecq21.indReal
public import GoubaultLarrecq21.cellPushReal

@[expose] public section

open scoped BigOperators

namespace GoubaultLarrecq21

/-- Real-valued `(1 - η)⁻¹`-normalized formula for `Q(μ)(U)` (passs1 Layer 6.2). -/
noncomputable def approxOpReal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (p : TentParams) (hg : ScottContinuous (f ∘ f)) (μ : ContValuation D) (U : ScottOpen D) : ℝ := by
  classical
  exact ∑ V ∈ P.R.attach,
    (wTent p (μ (P.A V.1)) * cellPushReal P hg μ V.1 U +
      psiBuf p (μ (P.A V.1)) * indReal (P.h V.1 V.2) U +
      (∑ W ∈ P.R.filter (fun W => V.1 ⊂ W), FPlus p (μ (P.A V.1)) (μ (P.A W))) *
        indReal (P.h V.1 V.2) U)

namespace approxOpReal

end approxOpReal

end GoubaultLarrecq21