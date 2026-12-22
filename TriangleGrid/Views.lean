/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Four views, three readings

The four positions of *Self-Duality and Half-Duality* (section 9) as `Fin 4`, in the
order of h: `0 = A⁺`, `1 = A⁻`, `2 = ∼A⁻`, `3 = ∼A⁺`. One step of h is `+ 1`;
negation is two steps, `+ 2`.

* **The three readings form the Klein four-group** (`klein`): the swap within a
  side `cs` (A⁺ ↔ A⁻), negation `ns` (A⁺ ↔ ∼A⁻) and the polarity swap `ps`
  (A⁺ ↔ ∼A⁺) each undo themselves, and any two in a row give the third.
* **Twelve readings** (`twelve`, `each_pair_once`): every other position is the
  partner of a view under exactly one swap, so four views with three readings
  each give the twelve ordered pairs of distinct positions.
* **Only negation has a half** (`ring_squares`, `no_half_cs`, `no_half_ps`,
  `half_of_ns`): a symmetry of the ring done twice is either nothing or negation;
  so the two reflections `cs` and `ps` have no half among the ring's
  symmetries, and negation has h.
* **The rule is consistent** (`model_*`): four views, each with a test for
  every self-dual except its own. Each self-dual looks like nothing from its own
  view, both neighbours see it, and none is nothing.
* **A view that sees more has a test the other lacks** (`test_lacks`), in general.
-/

namespace Views

/-- The swap within a side: A⁺ ↔ A⁻, ∼A⁻ ↔ ∼A⁺. -/
def cs : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
/-- Negation: A⁺ ↔ ∼A⁻, A⁻ ↔ ∼A⁺. -/
def ns (i : Fin 4) : Fin 4 := i + 2
/-- The polarity swap: A⁺ ↔ ∼A⁺, A⁻ ↔ ∼A⁻. -/
def ps : Fin 4 → Fin 4
  | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0

theorem klein :
    (∀ i, cs (cs i) = i) ∧ (∀ i, ns (ns i) = i) ∧ (∀ i, ps (ps i) = i) ∧
    (∀ i, cs (ns i) = ps i) ∧ (∀ i, ns (ps i) = cs i) ∧ (∀ i, ps (cs i) = ns i) := by
  decide

theorem twelve : ((List.range 16).filter fun k => k / 4 ≠ k % 4).length = 12 := by
  decide

theorem each_pair_once : ∀ v w : Fin 4, v ≠ w →
    (cs v = w ∧ ns v ≠ w ∧ ps v ≠ w) ∨ (cs v ≠ w ∧ ns v = w ∧ ps v ≠ w) ∨
    (cs v ≠ w ∧ ns v ≠ w ∧ ps v = w) := by
  decide

/-- A map of the four positions, given by its four values. -/
def mk (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a | 1 => b | 2 => c | _ => d

/-- A symmetry of the ring: one to one, and neighbours go to neighbours. -/
def ringSym (f : Fin 4 → Fin 4) : Bool :=
  decide (∀ i j : Fin 4, f i = f j → i = j) &&
  decide (∀ i : Fin 4, f (i + 1) = f i + 1 ∨ f i = f (i + 1) + 1)

theorem cs_ringSym : ringSym cs = true := by decide
theorem ps_ringSym : ringSym ps = true := by decide
theorem h_ringSym : ringSym (fun i => i + 1) = true := by decide

theorem ring_squares : ∀ a b c d : Fin 4, ringSym (mk a b c d) = true →
    (∀ i, mk a b c d (mk a b c d i) = i) ∨ (∀ i, mk a b c d (mk a b c d i) = ns i) := by
  decide +kernel

theorem no_half_cs : ∀ a b c d : Fin 4, ringSym (mk a b c d) = true →
    ¬ ∀ i, mk a b c d (mk a b c d i) = cs i := by
  decide +kernel

theorem no_half_ps : ∀ a b c d : Fin 4, ringSym (mk a b c d) = true →
    ¬ ∀ i, mk a b c d (mk a b c d i) = ps i := by
  decide +kernel

theorem half_of_ns : ∀ i : Fin 4, (i + 1) + 1 = ns i := by decide

/-! ### A model of the rule -/

/-- `none` is nothing at all; `some j` is the self-dual of view `j`. -/
abbrev Obj := Option (Fin 4)

/-- Test `j` tells the self-dual of view `j` apart from everything else. -/
def test (j : Fin 4) (x : Obj) : Bool := x == some j

/-- View `v` has every test except its own. -/
def hasTest (v j : Fin 4) : Prop := j ≠ v

instance (v j : Fin 4) : Decidable (hasTest v j) := inferInstanceAs (Decidable (j ≠ v))

/-- `x` and `y` look the same from view `v`. -/
def same (v : Fin 4) (x y : Obj) : Prop := ∀ j : Fin 4, hasTest v j → test j x = test j y

instance (v : Fin 4) (x y : Obj) : Decidable (same v x y) :=
  inferInstanceAs (Decidable (∀ j : Fin 4, j ≠ v → test j x = test j y))

theorem model_nothing_from_inside : ∀ v : Fin 4, same v (some v) none := by decide

theorem model_value_from_beside : ∀ v : Fin 4,
    ¬ same (v + 1) (some v) none ∧ ¬ same (v + 3) (some v) none := by
  decide

theorem model_never_nothing : ∀ v : Fin 4, (some v : Obj) ≠ none := by decide

/-! ### In general -/

/-- If view 1 cannot tell `x` from `z` and view 2 can, view 2 has a test view 1 lacks. -/
theorem test_lacks {α τ : Type} (T₁ T₂ : τ → Prop) (r : τ → α → Bool) (x z : α)
    (h₁ : ∀ t, T₁ t → r t x = r t z) (h₂ : ¬ ∀ t, T₂ t → r t x = r t z) :
    ¬ ∀ t, T₂ t → T₁ t := by
  intro hsub
  exact h₂ fun t ht => h₁ t (hsub t ht)

end Views
