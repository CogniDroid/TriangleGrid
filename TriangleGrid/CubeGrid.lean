/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# A half-step of the flip on the cube grid of pyramids

Six square pyramids with their apexes at the centre of a cube fill the cube,
so pyramids tile space as a grid of cubes. Each sloping triangle of a pyramid
is a cube centre together with the two ends of one of the cube's twelve edges.

One sign is placed on every cube corner and every cube centre (`true` for +).
The rule, as in the plane: every sloping triangle has two equal signs and one
odd, that is, its three signs are not all equal.

The pattern below repeats every 2 cubes across and every 4 cubes up.
Going up, the corner layers read `− + + −`, `+ + + +`, `+ − − +`, `− − − −`
(corners `(0,0), (1,0), (0,1), (1,1)` of a layer) and the cube centres
`−, −, +, +`.

Proved below by checking every cube of the repeat:

* the pattern keeps the rule;
* shifted two cubes up, every sign is flipped;
* shifted one cube up, it is a third pattern, neither itself nor its flip,
  and it keeps the rule too.

So the one-cube shift is a half-step of the flip: done twice it flips every
sign. For contrast, in the flat triangle field no shift flips every sign.
-/

namespace TriangleGrid.CubeGrid

/-- Sign of the corner at `(x, y, z)`. -/
def corner (x y z : Nat) : Bool :=
  match z % 4 with
  | 0 => x % 2 != y % 2
  | 1 => true
  | 2 => x % 2 == y % 2
  | _ => false

/-- Sign of the centre of the cube whose lowest corner is `(i, j, k)`. -/
def centre (_i _j k : Nat) : Bool := decide (k % 4 ≥ 2)

/-- Not all three equal: two equal signs and one odd. -/
def mixed (a b c : Bool) : Bool := !(a == b && b == c)

/-- The twelve edges of a cube, as pairs of corner offsets. -/
def edges : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  [((0,0,0),(1,0,0)), ((0,1,0),(1,1,0)), ((0,0,1),(1,0,1)), ((0,1,1),(1,1,1)),
   ((0,0,0),(0,1,0)), ((1,0,0),(1,1,0)), ((0,0,1),(0,1,1)), ((1,0,1),(1,1,1)),
   ((0,0,0),(0,0,1)), ((1,0,0),(1,0,1)), ((0,1,0),(0,1,1)), ((1,1,0),(1,1,1))]

/-- Every sloping triangle of the cube `(i, j, k)` keeps the rule, for signs
`P` on corners and `Q` on centres. -/
def cubeOK (P Q : Nat → Nat → Nat → Bool) (i j k : Nat) : Bool :=
  edges.all fun ⟨(a, b, c), (d, e, f)⟩ =>
    mixed (Q i j k) (P (i + a) (j + b) (k + c)) (P (i + d) (j + e) (k + f))

/-- The pattern keeps the rule on every cube of the repeat. -/
theorem keeps_rule : ∀ i < 2, ∀ j < 2, ∀ k < 4, cubeOK corner centre i j k = true := by
  decide

/-- Shifted two cubes up, every sign is flipped. -/
theorem shift_two_flips :
    (∀ x < 2, ∀ y < 2, ∀ z < 4, corner x y (z + 2) = !corner x y z) ∧
    (∀ i < 2, ∀ j < 2, ∀ k < 4, centre i j (k + 2) = !centre i j k) := by
  decide

/-- Shifted one cube up, the pattern still keeps the rule. -/
theorem shift_one_keeps_rule :
    ∀ i < 2, ∀ j < 2, ∀ k < 4,
      cubeOK (fun x y z => corner x y (z + 1)) (fun a b c => centre a b (c + 1)) i j k = true := by
  decide

/-- Shifted one cube up, the pattern is neither itself nor its flip. -/
theorem shift_one_is_new :
    (∃ x < 2, ∃ y < 2, ∃ z < 4, corner x y (z + 1) ≠ corner x y z) ∧
    (∃ x < 2, ∃ y < 2, ∃ z < 4, corner x y (z + 1) ≠ !corner x y z) := by
  decide

/-- The flat triangle field: the three kinds of point, `(i - j) mod 3`, written
with natural numbers; up-triangles carry these signs, down-triangles their flips. -/
def flat (i j : Nat) : Bool := (i + 2 * j) % 3 != 1

/-- No shift of the flat field flips every sign (the field repeats every three
steps, so shifts by `0, 1, 2` in each direction cover all shifts). -/
theorem flat_no_shift_flips :
    ∀ di < 3, ∀ dj < 3, ∃ i < 3, ∃ j < 3, flat (i + di) (j + dj) ≠ !flat i j := by
  decide

end TriangleGrid.CubeGrid
