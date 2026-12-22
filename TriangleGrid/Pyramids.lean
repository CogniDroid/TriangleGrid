/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import TriangleGrid.Solids

/-!
# The odd/even split for every pyramid

A pyramid built from `t` triangles turned about the axis has `2 t` corners
round its base. Read the signs round the base as a function `a` on all of
`Nat` that goes round and round. The opposite rule says that the corner `t`
places further on carries the reversed sign: `a (i + t) = !a i`. (This also
makes `a` repeat every `2 t` places.) The triangle rule says that every face,
the apex `x` with two neighbouring base corners, has mixed signs.

Theorem: fused signs can keep both rules exactly when `t` is odd.

Why: if the signs alternate all the way round, then `t` steps on they are
reversed only when `t` is odd. If they do not, some two neighbours agree, and
so do the two opposite them, with the reversed sign; then the apex must
differ from both signs at once, which is impossible.
-/

namespace TriangleGrid

/-- The opposite rule round a base with `2 t` corners. -/
def Opposite (t : Nat) (a : Nat → Bool) : Prop := ∀ i, a (i + t) = !a i

/-- The triangle rule on every face, with apex sign `x`. -/
def Triangles (x : Bool) (a : Nat → Bool) : Prop := ∀ i, mixed x (a i) (a (i + 1)) = true

/-- If the signs alternate, then `k` steps on they are reversed exactly when `k` is odd. -/
theorem alt_shift (a : Nat → Bool) (h : ∀ i, a (i + 1) = !a i) (i k : Nat) :
    a (i + k) = (a i ^^ (k % 2 == 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) = (i + k) + 1 by omega, h, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have : (k + 1) % 2 = 1 := by omega
      simp [hk, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [hk, this]

/-- Both rules can hold on a pyramid of `t` triangles exactly when `t` is odd. -/
theorem pyramid_both_rules (t : Nat) :
    (∃ x a, Opposite t a ∧ Triangles x a) ↔ t % 2 = 1 := by
  constructor
  · rintro ⟨x, a, hopp, htri⟩
    by_cases halt : ∀ i, a (i + 1) = !a i
    · have h1 := alt_shift a halt 0 t
      have h2 := hopp 0
      rw [h2] at h1
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · simp [ht] at h1
      · exact ht
    · exfalso
      obtain ⟨i, hi⟩ := Classical.not_forall.mp halt
      have e1 := htri i
      have e2 := htri (i + t)
      rw [show i + t + 1 = (i + 1) + t by omega, hopp (i + 1), hopp i] at e2
      revert hi e1 e2
      cases a i <;> cases a (i + 1) <;> cases x <;> simp [mixed]
  · intro ht
    refine ⟨true, fun i => i % 2 == 0, ?_, ?_⟩
    · intro i
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have : (i + t) % 2 = 1 := by omega
        simp [hi, this]
      · have : (i + t) % 2 = 0 := by omega
        simp [hi, this]
    · intro i
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have : (i + 1) % 2 = 1 := by omega
        simp [mixed, hi, this]
      · have : (i + 1) % 2 = 0 := by omega
        simp [mixed, hi, this]

end TriangleGrid
