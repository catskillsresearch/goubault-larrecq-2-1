/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

open scoped ENNReal

namespace GoubaultLarrecq21

/-- **Subgoal** (Component 3): finite `ENNReal` rearrangement for modularity telescoping. -/
theorem ennreal_eq_add_tsub_of_add_eq {a b c d : ENNReal}
    (heq : a + b = c + d) (hdle : d ≤ b) (hd : d ≠ ⊤) :
    c = a + (b - d) := by
  have hb : (b - d) + d = b := tsub_add_cancel_of_le hdle
  have hstep : a + (b - d) + d = a + b := by rw [add_assoc, hb]
  have h2 : c + d = a + (b - d) + d := heq.symm.trans hstep.symm
  exact (ENNReal.add_left_inj hd).mp h2

end GoubaultLarrecq21