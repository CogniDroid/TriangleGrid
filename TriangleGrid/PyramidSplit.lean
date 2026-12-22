/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Splitting a pyramid, level by level: the counts

*The Triangle Grid: Mirrors, Flips and Half-Turns*, section 3, "Splitting a pyramid, level by level".

## What this file depends on

This file proves the counts **from the splitting rules**, not the rules themselves.
The rules are taken as given (`step` below). They rest on two things that are not
proved here:

* **The geometry of the split.** Joining the midpoints of the edges of a square pyramid
  with all edges equal gives five half-size pyramids pointing up, one pointing down and
  four tetrahedra; a tetrahedron gives four tetrahedra and a middle octahedron. That the
  pieces fill the solid exactly was checked by computer (by volume at every level, and at
  sample points at levels 1 to 3), not proved.
* **A choice.** The middle octahedron is cut along its vertical axis, into one pyramid up
  and one down. Another axis gives pyramids lying on their side, and other counts.

If either changes, `step` changes, and so do the results below.

## The rules

With `U`, `D`, `T` the pyramids pointing up, pyramids pointing down and tetrahedra:

* a pyramid pointing up gives 5 up, 1 down and 4 tetrahedra;
* a pyramid pointing down gives 1 up, 5 down and 4 tetrahedra;
* a tetrahedron gives 4 tetrahedra, 1 pyramid up and 1 down.

## Proved here, for every level `k`, starting from one pyramid pointing up

* `up_lead`: `U k = D k + 4 ^ k`, the pyramids pointing up lead by exactly `4 ^ k`;
* `pyramids`: `3 * (U k + D k) = 2 * 8 ^ k + 2 ^ k`;
* `tetrahedra`: `3 * T k + 2 * 2 ^ k = 2 * 8 ^ k`.

In the plane the counts were `u - d = 2 ^ k` and `u + d = 4 ^ k`.
-/

namespace PyramidSplit

/-- Numbers of pieces: pyramids up, pyramids down, tetrahedra. -/
structure Counts where
  U : Nat
  D : Nat
  T : Nat

/-- One level of splitting, by the rules above (an assumption of this file, see the top). -/
def step (c : Counts) : Counts where
  U := 5 * c.U + c.D + c.T
  D := c.U + 5 * c.D + c.T
  T := 4 * c.U + 4 * c.D + 4 * c.T

/-- The counts after `k` levels, starting from one pyramid pointing up. -/
def level : Nat → Counts
  | 0 => ⟨1, 0, 0⟩
  | k + 1 => step (level k)

/-- The first levels, as found by the computer check. -/
example : level 1 = ⟨5, 1, 4⟩ := rfl
example : level 2 = ⟨30, 14, 40⟩ := rfl
example : level 3 = ⟨204, 140, 336⟩ := rfl
example : level 5 = ⟨11440, 10416, 21824⟩ := rfl

/-- All three counts at once, by induction on the level. -/
theorem counts (k : Nat) :
    (level k).U = (level k).D + 4 ^ k ∧
    3 * ((level k).U + (level k).D) = 2 * 8 ^ k + 2 ^ k ∧
    3 * (level k).T + 2 * 2 ^ k = 2 * 8 ^ k := by
  induction k with
  | zero => simp [level]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [level, step, Nat.pow_succ]
    generalize (level k).U = u at *
    generalize (level k).D = d at *
    generalize (level k).T = t at *
    generalize 4 ^ k = a at *
    generalize 8 ^ k = b at *
    generalize 2 ^ k = c at *
    omega

/-- The pyramids pointing up lead those pointing down by exactly `4 ^ k`. -/
theorem up_lead (k : Nat) : (level k).U = (level k).D + 4 ^ k := (counts k).1

theorem pyramids (k : Nat) : 3 * ((level k).U + (level k).D) = 2 * 8 ^ k + 2 ^ k :=
  (counts k).2.1

theorem tetrahedra (k : Nat) : 3 * (level k).T + 2 * 2 ^ k = 2 * 8 ^ k := (counts k).2.2

end PyramidSplit
