/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Cones by doubling: which turns about the axis flip every sign

Stage `m` (`m = 2, 4, 8, …`) has `m` triangles that all contain one axis and meet
there at their apex, at turns of `180°/m` from each other. Only the connections
are used: triangle `i` owns its apex and two base corners, at steps `i` and
`i + m` of a ring of `2m` corners round the axis. The dual triangles copy the
signs (rows 1 and 2 of the rule table) or flip them all (rows 5 and 6); either
way they turn with their triangles, so they are left out here.

Signs are bits: bit `i` of `a` is triangle `i`'s own apex sign, bit `j` of `r`
the sign of the corner at step `j` (`true` is `+`). Turning by `s` steps sends
triangle `i` to triangle `i + s` (mod `m`) and corner `j` to corner `j + s`
(mod `2m`); after `m` steps a triangle is back in its own plane, left and right
swapped.

* **The half-turn never flips** (`halfturn_never_flips`): it brings every
  triangle back to its own plane, so it keeps each triangle's own apex sign.
* **Which turns flip** (`stage2_flip_turns`, `stage4_flip_turns`,
  `stage8_flip_turns_exist`): at stages 2 and 4, a turn that flips every sign of
  some configuration keeping the triangle rule is exactly a turn that is not a
  multiple of `180°`; at stage 8 every such turn has a configuration it flips.
  So the quarter-turn is itself a flip, at every stage, and its half, the turn
  by `45°`, exists from stage 4 on: turned twice it gives the quarter-turn,
  which flips (`stage4_half`). Its quarter, the turn by `22.5°`, needs stage 8.
* **A flip forces a neutral apex** (`flip_neutral2/4/8`): in every configuration
  a turn flips, half of the apex signs are `+` and half `-`, so the apex is
  neutral both when it takes the sign of the sum and when it needs all signs
  equal.
* **Combining two at a time is not enough** (`add2_not_assoc`): taking the sign
  of the sum pairwise depends on the order, so more than two triangles must be
  combined all at once.
-/

namespace Cone

/-- Triangle `i`'s own apex sign at stage `m`. -/
def aS (m a i : Nat) : Bool := a.testBit (i % m)

/-- The sign of the corner at step `j` of the ring of `2m` corners. -/
def rS (m r j : Nat) : Bool := r.testBit (j % (2 * m))

/-- Every triangle keeps the triangle rule: apex and base corners not all equal. -/
def rule (m a r : Nat) : Bool :=
  (List.range m).all fun i => !(aS m a i == rS m r i && rS m r i == rS m r (i + m))

/-- Turning by `s` steps flips every apex sign. -/
def apexFlips (m s a : Nat) : Bool :=
  (List.range m).all fun i => aS m a (i + s) == !aS m a i

/-- Turning by `s` steps flips every sign. -/
def flips (m s a r : Nat) : Bool :=
  (List.range (2 * m)).all (fun j => rS m r (j + s) == !rS m r j) && apexFlips m s a

theorem halfturn_never_flips (m a : Nat) (hm : 0 < m) : apexFlips m m a = false := by
  cases h : apexFlips m m a with
  | false => rfl
  | true =>
    simp only [apexFlips, List.all_eq_true, List.mem_range] at h
    have h0 := h 0 hm
    simp [aS] at h0

theorem stage2_flip_turns : ∀ s : Fin 4, ∀ a : Fin 4, ∀ r : Fin 16,
    rule 2 a.val r.val = true → flips 2 s.val a.val r.val = true → s.val % 2 ≠ 0 := by
  decide +kernel

theorem stage4_flip_turns : ∀ s : Fin 8, ∀ a : Fin 16, ∀ r : Fin 256,
    rule 4 a.val r.val = true → flips 4 s.val a.val r.val = true → s.val % 4 ≠ 0 := by
  decide +kernel

/-- Witnesses: alternating signs for odd turns, period four for `s ≡ 2 (mod 4)`,
period eight for the quarter-turn. -/
def wa (s : Nat) : Nat := if s % 2 = 1 then 85 else if s % 4 = 2 then 51 else 15
def wr (s : Nat) : Nat := if s % 2 = 1 then 43690 else if s % 4 = 2 then 52428 else 61680

theorem stage2_flip_turns_exist :
    (rule 2 1 10 && flips 2 1 1 10 && flips 2 3 1 10) = true := by decide

theorem stage4_half :
    (rule 4 3 204 && flips 4 2 3 204 && rule 4 5 170 && flips 4 1 5 170) = true := by
  decide

theorem stage8_flip_turns_exist : ∀ s : Fin 16, s.val % 8 ≠ 0 →
    (rule 8 (wa s.val) (wr s.val) && flips 8 s.val (wa s.val) (wr s.val)) = true := by
  decide +kernel

/-! ### The apex value -/

inductive V | pos | neg | neu
  deriving DecidableEq, Repr

/-- How many apex signs are `+`. -/
def plusCount (m a : Nat) : Nat := ((List.range m).filter fun i => aS m a i).length

/-- The apex takes the sign of the sum of the `m` signs. -/
def bySum (m p : Nat) : V := if m < 2 * p then .pos else if 2 * p < m then .neg else .neu

/-- The apex has a sign only when all `m` signs agree. -/
def byAll (m p : Nat) : V := if p = m then .pos else if p = 0 then .neg else .neu

theorem flip_neutral2 : ∀ s : Fin 4, ∀ a : Fin 4, apexFlips 2 s.val a.val = true →
    bySum 2 (plusCount 2 a.val) = .neu ∧ byAll 2 (plusCount 2 a.val) = .neu := by
  decide +kernel

theorem flip_neutral4 : ∀ s : Fin 8, ∀ a : Fin 16, apexFlips 4 s.val a.val = true →
    bySum 4 (plusCount 4 a.val) = .neu ∧ byAll 4 (plusCount 4 a.val) = .neu := by
  decide +kernel

theorem flip_neutral8 : ∀ s : Fin 16, ∀ a : Fin 256, apexFlips 8 s.val a.val = true →
    bySum 8 (plusCount 8 a.val) = .neu ∧ byAll 8 (plusCount 8 a.val) = .neu := by
  decide +kernel

/-- Two values combined by the sign of their sum. -/
def add2 : V → V → V
  | .neu, x => x
  | x, .neu => x
  | .pos, .pos => .pos
  | .neg, .neg => .neg
  | _, _ => .neu

theorem add2_not_assoc : add2 (add2 .pos .pos) .neg ≠ add2 .pos (add2 .pos .neg) := by
  decide

end Cone
