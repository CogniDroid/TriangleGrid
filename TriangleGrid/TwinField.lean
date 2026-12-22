/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# The triangle field and its twin

Points of the triangle grid are pairs of integers `(i, j)`, with grid edges along
`(1, 0)`, `(0, 1)` and `(-1, 1)`. Drawn regularly, `(i, j)` sits at
`i · (1, 0) + j · (1/2, √3/2)`; only the connections are used here.

* **No quarter-turn round a point.** A linear move of the grid that sends the six
  neighbours of a point to the six neighbours is fixed by where it sends `(1, 0)`
  and `(0, 1)`. Among all of them, any move done four times that gives the start
  back already gives it back done twice: none has order four (`no_order_four`).
* **The twin.** The quarter-turn `R (i, j) = (-j, i)` of the square grid of points
  is no move of the triangle grid: it sends the edge `(-1, 1)` to `(-1, -1)`, which
  is no edge (`R_not_grid`); it sends the six neighbours to those of the twin,
  where the squares are cut along the other diagonal (`R_to_twin`). The left–right
  flip `Lf` and the top–bottom flip `Tf` are moves of the grid (`Lf_keeps`,
  `Tf_keeps`), and `R` done twice is `Lf` after `Tf` (`R_twice`).
* **The field.** The three kinds of point are the classes of `i - j` mod 3; star
  centres are class 0. Up triangles `(i,j), (i+1,j), (i,j+1)` carry `-` at their
  star-centre corner and `+` at the other two; down triangles
  `(i+1,j), (i,j+1), (i+1,j+1)` the reverse. Every triangle keeps the triangle
  rule and every shared edge is attracted (`field_ok`). Signs depend on the
  coordinates only mod 3, so the field is written on `Fin 3 × Fin 3`.
* **The half-turn.** A half-turn of the grid is `v ↦ c - v` for an integer point
  `c`, twice its centre. It flips every sign of every triangle exactly when `c` is
  a star centre (`halfturn_flips_iff`): the centre is a star centre, or the
  midpoint of an edge whose ends add up to one, that is an edge joining the two
  other kinds of point.
* **The twin is a third pattern.** Carry the field to the twin by `R` about an
  integer point, turning either way, and compare each twin triangle with the two
  field triangles it overlaps, mirrored across their shared side. Over one period
  of 3 by 3 squares, of the 36 pairs 6 keep every sign, 6 flip every sign and 24
  are mixed; at the two shared corners 10 pairs are fused, 10 attracted and 16 split
  (`twin_mirror_counts`, `twin_shared_counts`), for every centre and both ways.
-/

namespace TriangleGrid.Twin

/-! ## No quarter-turn round a point -/

/-- The six neighbours of a point. -/
def nb : Fin 6 → Int × Int
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1)

/-- The linear move sending `(1, 0)` to `nb a` and `(0, 1)` to `nb b`. -/
def app (a b : Fin 6) (v : Int × Int) : Int × Int :=
  (v.1 * (nb a).1 + v.2 * (nb b).1, v.1 * (nb a).2 + v.2 * (nb b).2)

/-- The move sends every neighbour to a neighbour. -/
def Keeps (a b : Fin 6) : Prop := ∀ k : Fin 6, ∃ l : Fin 6, app a b (nb k) = nb l

instance (a b : Fin 6) : Decidable (Keeps a b) := by unfold Keeps; infer_instance

def app4 (a b : Fin 6) (v : Int × Int) : Int × Int := app a b (app a b (app a b (app a b v)))
def app2 (a b : Fin 6) (v : Int × Int) : Int × Int := app a b (app a b v)

/-- No move of the triangle grid round a point has order four. -/
theorem no_order_four : ∀ a b : Fin 6, Keeps a b →
    app4 a b (1, 0) = (1, 0) → app4 a b (0, 1) = (0, 1) →
    app2 a b (1, 0) = (1, 0) ∧ app2 a b (0, 1) = (0, 1) := by
  decide

/-- There are exactly twelve moves round a point. -/
theorem twelve_moves :
    ((List.finRange 6).flatMap fun a => (List.finRange 6).filter fun b => Keeps a b).length
      = 12 := by
  decide

/-! ## The twin -/

def R (v : Int × Int) : Int × Int := (-v.2, v.1)
def Lf (v : Int × Int) : Int × Int := (-v.1 - v.2, v.2)
def Tf (v : Int × Int) : Int × Int := (v.1 + v.2, -v.2)

/-- The six neighbours in the twin, cut along the other diagonal. -/
def twinNb : Fin 6 → Int × Int
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (-1, -1)

theorem R_not_grid : ¬ ∃ l : Fin 6, R (nb 2) = nb l := by decide

theorem R_to_twin : ∀ k : Fin 6, ∃ l : Fin 6, R (nb k) = twinNb l := by decide

theorem Lf_keeps : ∀ k : Fin 6, ∃ l : Fin 6, Lf (nb k) = nb l := by decide

theorem Tf_keeps : ∀ k : Fin 6, ∃ l : Fin 6, Tf (nb k) = nb l := by decide

theorem R_twice (v : Int × Int) : R (R v) = Lf (Tf v) := by
  obtain ⟨a, b⟩ := v
  refine Prod.ext ?_ ?_ <;> simp [R, Lf, Tf] <;> omega

/-! ## The field -/

abbrev P := Fin 3 × Fin 3

def star (v : P) : Bool := decide (v.1 - v.2 = 0)
def upSign (v : P) : Bool := !star v
def downSign (v : P) : Bool := star v
def mixed (a b c : Bool) : Bool := !(a == b && b == c)

/-- The triangle rule on every triangle, and reversed signs at both ends of every
shared edge (a down triangle shares its two lower corners with the up triangle of its
square, and its upper side with the up triangle above). -/
theorem field_ok : ∀ i j : Fin 3,
    mixed (upSign (i, j)) (upSign (i + 1, j)) (upSign (i, j + 1)) = true ∧
    mixed (downSign (i + 1, j)) (downSign (i, j + 1)) (downSign (i + 1, j + 1)) = true ∧
    ∀ a b : Fin 3, upSign (a, b) ≠ downSign (a, b) := by
  decide

/-- A half-turn `v ↦ c - v` flips every sign of every triangle exactly when `c` is a
star centre: up triangles land on down triangles and the other way round. -/
theorem halfturn_flips_iff : ∀ c₁ c₂ : Fin 3,
    ((∀ a b : Fin 3, downSign (c₁ - a, c₂ - b) = !upSign (a, b)) ∧
      (∀ a b : Fin 3, upSign (c₁ - a, c₂ - b) = !downSign (a, b)))
      ↔ star (c₁, c₂) = true := by
  decide

/-! ## The twin is a third pattern -/

/-- The inverse of the quarter-turn about `c`: `d = true` for `R`, `false` for its inverse. -/
def rotInv (d : Bool) (c v : P) : P :=
  if d then (c.1 + (v.2 - c.2), c.2 - (v.1 - c.1)) else (c.1 - (v.2 - c.2), c.2 + (v.1 - c.1))

/-- The sign of the twin triangle `T1 (i,j) = (i,j), (i+1,j), (i+1,j+1)` (`t1 = true`) or
`T2 (i,j) = (i,j), (i,j+1), (i+1,j+1)` at `w`: read off the field triangle it came from.
Turning one way, `T1` comes from an up triangle and `T2` from a down one; the other way,
the reverse. -/
def twinSign (d : Bool) (c : P) (t1 : Bool) (w : P) : Bool :=
  if t1 == d then upSign (rotInv d c w) else downSign (rotInv d c w)

/-- 0: all kept (or fused), 1: all flipped (or attracted), 2: mixed (or split). -/
def cls (eqs : List Bool) : Nat :=
  if eqs.all id then 0 else if eqs.all (fun b => !b) then 1 else 2

def upT (i j : Fin 3) : List P := [(i, j), (i + 1, j), (i, j + 1)]
def downT (i j : Fin 3) : List P := [(i + 1, j), (i, j + 1), (i + 1, j + 1)]

/-- Twin against field, mirrored across the shared side, for the four pairs of a square. -/
def mirrorCls (d : Bool) (c : P) (i j : Fin 3) : List Nat :=
  let mx : P → P := fun v => (2 * i + 1 - v.1, v.2)
  let my : P → P := fun v => (v.1, 2 * j + 1 - v.2)
  [ cls ((upT i j).map fun v => twinSign d c true (mx v) == upSign v),
    cls ((downT i j).map fun v => twinSign d c true (my v) == downSign v),
    cls ((upT i j).map fun v => twinSign d c false (my v) == upSign v),
    cls ((downT i j).map fun v => twinSign d c false (mx v) == downSign v) ]

/-- Twin against field at the two corners each pair shares. -/
def sharedCls (d : Bool) (c : P) (i j : Fin 3) : List Nat :=
  [ cls ([(i, j), (i + 1, j)].map fun v => twinSign d c true v == upSign v),
    cls ([(i + 1, j), (i + 1, j + 1)].map fun v => twinSign d c true v == downSign v),
    cls ([(i, j), (i, j + 1)].map fun v => twinSign d c false v == upSign v),
    cls ([(i, j + 1), (i + 1, j + 1)].map fun v => twinSign d c false v == downSign v) ]

def three : List (Fin 3) := [0, 1, 2]

def tally (f : Fin 3 → Fin 3 → List Nat) : Nat × Nat × Nat :=
  let all := three.flatMap fun i => three.flatMap fun j => f i j
  (all.count 0, all.count 1, all.count 2)

theorem twin_mirror_counts : ∀ d : Bool, ∀ c₁ c₂ : Fin 3,
    tally (mirrorCls d (c₁, c₂)) = (6, 6, 24) := by
  decide

theorem twin_shared_counts : ∀ d : Bool, ∀ c₁ c₂ : Fin 3,
    tally (sharedCls d (c₁, c₂)) = (10, 10, 16) := by
  decide

end TriangleGrid.Twin
