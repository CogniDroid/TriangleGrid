/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Signs on folded solids

Each corner of a solid carries a sign, `true` for + and `false` for −.
An assignment of signs to the corners `0, …, n-1` is coded as a number
`m < 2 ^ n`: bit `v` of `m` is the sign of corner `v`.

* The *triangle rule*: every triangular face has two equal signs and one odd
  one, that is, its three signs are not all equal.
* The *opposite rule*: corners in a given list of opposite pairs carry
  opposite signs.

Signs placed this way, one per corner shared by the faces that meet there,
are the "fused" way of the triangle grid. Every count below is checked by
Lean over all `2 ^ n` assignments.
-/

namespace TriangleGrid

/-- A triangular face, given by its three corners. -/
abbrev Face := Nat × Nat × Nat

/-- The sign of corner `v` under assignment `m`. -/
def sgn (m v : Nat) : Bool := m.testBit v

/-- Three signs that are not all equal. -/
def mixed (a b c : Bool) : Bool := !(a == b && b == c)

/-- The triangle rule on every face. -/
def triRule (faces : List Face) (m : Nat) : Bool :=
  faces.all fun (a, b, c) => mixed (sgn m a) (sgn m b) (sgn m c)

/-- The opposite rule on every listed pair. -/
def oppRule (pairs : List (Nat × Nat)) (m : Nat) : Bool :=
  pairs.all fun (u, v) => sgn m u != sgn m v

/-- The number of assignments of signs to `n` corners that pass `p`. -/
def count (n : Nat) (p : Nat → Bool) : Nat :=
  ((List.range (2 ^ n)).filter p).length

/-! ## The solids -/

def tetraFaces : List Face := [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

/-- Corners `i` and `i + 3` are opposite; a face takes one corner of each pair. -/
def octaFaces : List Face :=
  [(0, 1, 2), (0, 1, 5), (0, 4, 2), (0, 4, 5), (3, 1, 2), (3, 1, 5), (3, 4, 2), (3, 4, 5)]
def octaPairs : List (Nat × Nat) := [(0, 3), (1, 4), (2, 5)]

def icosaFaces : List Face :=
  [(0, 1, 2), (0, 1, 7), (0, 2, 6), (0, 5, 6), (0, 5, 7), (1, 2, 8), (1, 3, 7), (1, 3, 8),
   (2, 4, 6), (2, 4, 8), (3, 7, 11), (3, 8, 9), (3, 9, 11), (4, 6, 10), (4, 8, 9),
   (4, 9, 10), (5, 6, 10), (5, 7, 11), (5, 10, 11), (9, 10, 11)]
def icosaPairs : List (Nat × Nat) := [(0, 9), (1, 10), (2, 11), (3, 6), (4, 7), (5, 8)]

/-- A pyramid on a base with `k` corners: apex `0`, base corners `1, …, k`. -/
def pyrFaces (k : Nat) : List Face :=
  (List.range k).map fun i => (0, 1 + i, 1 + (i + 1) % k)

/-- Opposite corners of a base with an even number `k` of corners. -/
def basePairs (k : Nat) : List (Nat × Nat) :=
  (List.range (k / 2)).map fun i => (1 + i, 1 + i + k / 2)

/-- A double pyramid on a base with `k` corners: apexes `0` and `k + 1`. -/
def bipyrFaces (k : Nat) : List Face :=
  pyrFaces k ++ (List.range k).map fun i => (k + 1, 1 + i, 1 + (i + 1) % k)

def bipyrPairs (k : Nat) : List (Nat × Nat) := (0, k + 1) :: basePairs k

/-! ## The triangle rule alone -/

theorem tetra_tri : count 4 (triRule tetraFaces) = 6 := by decide +kernel
theorem octa_tri : count 6 (triRule octaFaces) = 18 := by decide +kernel
theorem icosa_tri : count 12 (triRule icosaFaces) = 72 := by decide +kernel

/-! ## Both rules -/

/-- The octahedron allows no assignment with both rules. -/
theorem octa_both : count 6 (fun m => triRule octaFaces m && oppRule octaPairs m) = 0 := by
  decide +kernel

/-- The icosahedron allows twelve. -/
theorem icosa_both :
    count 12 (fun m => triRule icosaFaces m && oppRule icosaPairs m) = 12 := by
  decide +kernel

/-! ## Pyramids on the way to the cone

With `t` triangles turned about the axis, the base has `2 t` corners.
Both rules hold for odd `t` and fail for even `t`. -/

theorem pyr4_both : count 5 (fun m => triRule (pyrFaces 4) m && oppRule (basePairs 4) m) = 0 := by
  decide +kernel
theorem pyr6_both : count 7 (fun m => triRule (pyrFaces 6) m && oppRule (basePairs 6) m) = 4 := by
  decide +kernel
theorem pyr8_both : count 9 (fun m => triRule (pyrFaces 8) m && oppRule (basePairs 8) m) = 0 := by
  decide +kernel
theorem pyr10_both :
    count 11 (fun m => triRule (pyrFaces 10) m && oppRule (basePairs 10) m) = 4 := by
  decide +kernel

theorem bipyr6_both :
    count 8 (fun m => triRule (bipyrFaces 6) m && oppRule (bipyrPairs 6) m) = 4 := by
  decide +kernel
theorem bipyr8_both :
    count 10 (fun m => triRule (bipyrFaces 8) m && oppRule (bipyrPairs 8) m) = 0 := by
  decide +kernel

/-! ## Attracted signs: going round a corner

In the "attracted" way each face keeps its own signs, and across every shared
edge they are reversed. Going round a corner where `k` faces meet, the sign
of that corner must then flip `k` times and return to where it started.
That is possible exactly when `k` is even. -/

/-- Signs on a cycle of `k` places, each the reverse of the one before. -/
def alternates (k m : Nat) : Bool :=
  (List.range k).all fun i => sgn m ((i + 1) % k) != sgn m i

theorem round3 : count 3 (alternates 3) = 0 := by decide +kernel
theorem round4 : count 4 (alternates 4) = 2 := by decide +kernel
theorem round5 : count 5 (alternates 5) = 0 := by decide +kernel
theorem round6 : count 6 (alternates 6) = 2 := by decide +kernel

end TriangleGrid
