/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GoubaultLarrecq21.IsFSDomain
public import GoubaultLarrecq21.sqFamily

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- Alias of `sqFamily.batch_reaching_list` (Component 1.3a). -/
abbrev batch_reaching_list := @sqFamily.batch_reaching_list

theorem component1_square_saturation {X : Type*} [ContinuousDcpo X]
    (H : Set (X → X))
    (hH_nonempty : H.Nonempty)
    (hH_fs : ∀ h ∈ H, IsFinitelySeparated h)
    (hH_batch : ∀ (n : ℕ) (u x : Fin n → X),
      (∀ i, u i ≪ x i) → ∃ h ∈ H, ∀ i, u i ≤ h (x i)) :
    IsFSDomain X :=
  ⟨sqFamily H,
   sqFamily.nonempty hH_nonempty,
   sqFamily.directed H hH_fs hH_batch,
   sqFamily.fs hH_fs,
   sqFamily.isLUB H hH_fs hH_batch⟩

end GoubaultLarrecq21
