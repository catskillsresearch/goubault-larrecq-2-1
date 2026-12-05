/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.ScottOpen
public import GoubaultLarrecq21.profile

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
