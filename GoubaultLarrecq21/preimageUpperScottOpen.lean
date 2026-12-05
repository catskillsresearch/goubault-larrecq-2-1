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

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Preimage under the profile map of an upper set of finsets is Scott-open. -/
noncomputable def preimageUpperScottOpen {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (W : Set (Finset D)) (hW : IsUpperSet W) : ScottOpen D where
  carrier := profile M f ⁻¹' W
  isUpper := fun x y hxy hx =>
    hW (Finset.subset_iff.mpr fun m hm => profile.mono M f hf.1 hxy hm) hx
  scott := fun s hne hdir hsup => by
    obtain ⟨d, hds, hd⟩ := profile.attains_dSup M f hf hne hdir
    exact ⟨d, hds, by simpa [Set.mem_preimage, hd] using hsup⟩

end GoubaultLarrecq21
