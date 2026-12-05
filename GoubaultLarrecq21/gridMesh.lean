/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.ProfileData
public import GoubaultLarrecq21.TentParams
public import GoubaultLarrecq21.eta

@[expose] public section

namespace GoubaultLarrecq21

/-- Ceiling-grid mesh `η² a / |R|` (Component 5.4). -/
noncomputable def gridMesh {D : Type*} [Dcpo D] {f : D → D}
    (P : ProfileData f) (p : TentParams) : ℝ :=
  (eta P p) ^ 2 * p.a / (P.R.card : ℝ)

namespace gridMesh

/-- **Subgoal** (Component 5.4): mesh is positive when `R` is nonempty. -/
theorem pos {D : Type*} [Dcpo D] {f : D → D} (P : ProfileData f) (p : TentParams)
    (hne : P.R.Nonempty) : 0 < gridMesh P p := by
  unfold gridMesh
  exact div_pos (mul_pos (sq_pos_of_pos (eta.pos_of_nonempty P p hne)) p.ha)
    (Nat.cast_pos.mpr hne.card_pos)

end gridMesh

end GoubaultLarrecq21
