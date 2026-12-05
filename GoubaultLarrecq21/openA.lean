/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.preimageUpperScottOpen

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- `A_S = {x | S ⊆ k x}` as a Scott-open subset of `D`. -/
noncomputable def openA {D : Type*} [Dcpo D] (M : Finset D) (f : D → D)
    (hf : ScottContinuous f) (S : Finset D) : ScottOpen D :=
  preimageUpperScottOpen M f hf {T : Finset D | S ⊆ T}
    (fun _ _ hab hSa => hSa.trans hab)

end GoubaultLarrecq21