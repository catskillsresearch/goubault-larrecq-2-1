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
public import GoubaultLarrecq21.cellVal
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.clamp
public import GoubaultLarrecq21.wPlusReal
public import GoubaultLarrecq21.wTentReal
public import GoubaultLarrecq21.WPlusReal
public import GoubaultLarrecq21.FPlusReal
public import GoubaultLarrecq21.psiReal
public import GoubaultLarrecq21.wPlus
public import GoubaultLarrecq21.wTent
public import GoubaultLarrecq21.FPlus

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

noncomputable def psiBuf (p : TentParams) (r : ℝ≥0∞) : ℝ := sorry
namespace psiBuf
theorem bound (p : TentParams) (r : ℝ≥0∞) : True := sorry
theorem self_taper_comp (p : TentParams) : True := sorry
theorem continuous (p : TentParams) : True := sorry
theorem mono (p : TentParams) : Monotone (psiBuf p) := sorry
end psiBuf

namespace TentParams
theorem zero_le_a_vanishes (p : TentParams) {r : ℝ≥0∞} (t : ℝ≥0∞)
    (hr : r ≤ ENNReal.ofReal p.a) :
    wTent p r = 0 ∧ psiBuf p r = 0 ∧ FPlus p r t = 0 := sorry
end TentParams

end GoubaultLarrecq21
