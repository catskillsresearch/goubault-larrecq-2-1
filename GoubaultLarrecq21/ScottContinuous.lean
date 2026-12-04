/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import GoubaultLarrecq21.Dcpo
public import GoubaultLarrecq21.DirectedHelpers

@[expose] public section

open scoped ENNReal BigOperators

namespace GoubaultLarrecq21

/-- A map is Scott-continuous iff it is monotone and preserves directed suprema. -/
def ScottContinuous {α β : Type*} [Dcpo α] [Dcpo β] (f : α → β) : Prop :=
  Monotone f ∧
    ∀ (s : Set α) (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s),
      IsLUB (f '' s) (f (Dcpo.dSup s hne hdir))

namespace ScottContinuous

theorem comp {α β γ : Type*} [Dcpo α] [Dcpo β] [Dcpo γ]
    {g : β → γ} {f : α → β} (hg : ScottContinuous g) (hf : ScottContinuous f) :
    ScottContinuous (g ∘ f) := sorry

end ScottContinuous

end GoubaultLarrecq21
