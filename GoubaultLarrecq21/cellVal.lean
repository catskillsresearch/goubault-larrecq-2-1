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
public import GoubaultLarrecq21.pushforward
public import GoubaultLarrecq21.diffVal
public import GoubaultLarrecq21.profile
public import GoubaultLarrecq21.profileRange
public import GoubaultLarrecq21.preimageUpperScottOpen
public import GoubaultLarrecq21.openA
public import GoubaultLarrecq21.openB
public import GoubaultLarrecq21.cellC
public import GoubaultLarrecq21.profileRep
public import GoubaultLarrecq21.anchor
public import GoubaultLarrecq21.ProfileData

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

noncomputable def cellVal {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) : ContValuation D :=
  sorry

namespace cellVal

theorem univ {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) : True := sorry
theorem le_A {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f)
    (μ : ContValuation D) (S : Finset D) : True := sorry

end cellVal

end GoubaultLarrecq21
