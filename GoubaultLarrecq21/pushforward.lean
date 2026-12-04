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
public import GoubaultLarrecq21.ContValuation
public import GoubaultLarrecq21.SubprobSet
public import GoubaultLarrecq21.SubprobValuation
public import GoubaultLarrecq21.ProbValuation
public import GoubaultLarrecq21.dirac
public import GoubaultLarrecq21.IsSimpleValuation

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Pushforward of a continuous valuation along a Scott-continuous map. -/
noncomputable def pushforward {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D) : ContValuation E :=
  sorry

namespace pushforward

theorem scott {D E : Type*} [Dcpo D] [Dcpo E]
    (g : D → E) (hg : ScottContinuous g) (μ : ContValuation D)
    {ι : Type*} (U : ι → ScottOpen E) (Utop : ScottOpen E)
    (hι : Nonempty ι) (hdir : Directed (· ⊆ ·) (fun i => (U i).carrier))
    (hUtop : Utop.carrier = ⋃ i, (U i).carrier) :
    pushforward g hg μ Utop = ⨆ i, pushforward g hg μ (U i) :=
  sorry

end pushforward

end GoubaultLarrecq21
