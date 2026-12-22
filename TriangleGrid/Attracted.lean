/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import TriangleGrid.Solids
import Std.Tactic.BVDecide

/-!
# Attracted signs on folded solids

In the attracted way, two faces that share an edge each keep their own signs,
and at both corners of the shared edge the two faces carry reversed signs.
So every face has its own sign at each of its corners: `c i v` is the sign
that face number `i` puts on corner `v`.

* Where an odd number of faces meet at a corner, going round that corner the
  sign must flip an odd number of times and still come back to itself: no
  attracted signs at all. This rules out the tetrahedron (three faces at a
  corner) and the icosahedron (five).
* On the octahedron (four faces at a corner) attracted signs are exactly fused
  signs in disguise: give every corner one sign `b v`, and let each face
  reverse all of its signs or none, by a fixed parity of the face. The triangle
  rule then holds for the attracted signs exactly when it holds for `b`, so the
  attracted arrangements match the 18 fused ones counted in `Solids.lean`.
-/

namespace TriangleGrid

/-- Corner signs in the attracted way: `c i v` is the sign that face number `i` puts on corner `v`. -/
abbrev Corners := Nat → Nat → Bool

def faceList (f : Face) : List Nat := [f.1, f.2.1, f.2.2]

/-- Corners shared across an edge: for faces `i < j` with two corners in common,
one entry `(i, j, v)` for each common corner `v`. -/
def sharedCorners (faces : List Face) : List (Nat × Nat × Nat) :=
  (List.range faces.length).flatMap fun i =>
    (List.range faces.length).flatMap fun j =>
      if i < j then
        let common := (faceList (faces.getD i (0, 0, 0))).filter
          fun v => (faceList (faces.getD j (0, 0, 0))).contains v
        if common.length == 2 then common.map fun v => (i, j, v) else []
      else []

/-- Across every shared edge, both corners carry reversed signs. -/
def EdgeRule (faces : List Face) (c : Corners) : Prop :=
  ∀ t ∈ sharedCorners faces, c t.1 t.2.2 ≠ c t.2.1 t.2.2

/-- Three faces meet at corner 0 of the tetrahedron, an odd number: no attracted signs. -/
theorem tetra_attracted_none (c : Corners) : ¬ EdgeRule tetraFaces c := by
  intro h
  have h1 := h (0, 1, 0) (by decide)
  have h2 := h (1, 2, 0) (by decide)
  have h3 := h (0, 2, 0) (by decide)
  simp only at h1 h2 h3
  revert h1 h2 h3
  cases c 0 0 <;> cases c 1 0 <;> cases c 2 0 <;> simp

/-- Five faces meet at corner 0 of the icosahedron, an odd number: no attracted signs. -/
theorem icosa_attracted_none (c : Corners) : ¬ EdgeRule icosaFaces c := by
  intro h
  have h1 := h (0, 1, 0) (by decide)
  have h2 := h (1, 4, 0) (by decide)
  have h3 := h (3, 4, 0) (by decide)
  have h4 := h (2, 3, 0) (by decide)
  have h5 := h (0, 2, 0) (by decide)
  simp only at h1 h2 h3 h4 h5
  revert h1 h2 h3 h4 h5
  cases c 0 0 <;> cases c 1 0 <;> cases c 2 0 <;> cases c 3 0 <;> cases c 4 0 <;> simp

/-! ## The octahedron -/


def octaShared : List (Nat × Nat × Nat) :=
  [(0, 1, 0), (0, 1, 1), (0, 2, 0), (0, 2, 2), (0, 4, 1), (0, 4, 2), (1, 3, 0), (1, 3, 5),
   (1, 5, 1), (1, 5, 5), (2, 3, 0), (2, 3, 4), (2, 6, 4), (2, 6, 2), (3, 7, 4), (3, 7, 5),
   (4, 5, 3), (4, 5, 1), (4, 6, 3), (4, 6, 2), (5, 7, 3), (5, 7, 5), (6, 7, 3), (6, 7, 4)]

theorem octa_shared : sharedCorners octaFaces = octaShared := by decide

def octaPar (i : Nat) : Bool := [false, true, true, false, true, false, false, true].getD i false
def octaRef (v : Nat) : Nat := [0, 0, 0, 4, 2, 1].getD v 0

def disguise (b : Nat → Bool) : Corners := fun i v => b v ^^ octaPar i

theorem octa_disguise_edge (b : Nat → Bool) : EdgeRule octaFaces (disguise b) := by
  rw [EdgeRule, octa_shared]
  simp [octaShared, disguise, octaPar]

theorem octa_attracted_form (c : Corners) (h : EdgeRule octaFaces c) :
    ∀ i < 8, ∀ v ∈ faceList (octaFaces.getD i (0, 0, 0)),
      c i v = disguise (fun v => c (octaRef v) v ^^ octaPar (octaRef v)) i v := by
  rw [EdgeRule, octa_shared] at h
  simp [octaShared] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24⟩ := h
  intro i hi v hv
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [octaFaces, faceList] at hv <;>
  rcases hv with rfl | rfl | rfl <;>
  simp [disguise, octaPar, octaRef] <;> bv_decide


/-- The triangle rule on every face, in the attracted way. -/
def FaceRule (faces : List Face) (c : Corners) : Prop :=
  ∀ i < faces.length, mixed (c i (faces.getD i (0, 0, 0)).1) (c i (faces.getD i (0, 0, 0)).2.1)
    (c i (faces.getD i (0, 0, 0)).2.2) = true

theorem mixed_xor (a b c p : Bool) : mixed (a ^^ p) (b ^^ p) (c ^^ p) = mixed a b c := by
  cases a <;> cases b <;> cases c <;> cases p <;> rfl

/-- Fused signs `b` under the triangle rule on the octahedron. -/
def OctaFused (b : Nat → Bool) : Prop :=
  ∀ i < 8, mixed (b (octaFaces.getD i (0, 0, 0)).1) (b (octaFaces.getD i (0, 0, 0)).2.1)
    (b (octaFaces.getD i (0, 0, 0)).2.2) = true

theorem octa_shared_mem : ∀ t ∈ octaShared, t.1 < 8 ∧ t.2.1 < 8 ∧
    t.2.2 ∈ faceList (octaFaces.getD t.1 (0, 0, 0)) ∧
    t.2.2 ∈ faceList (octaFaces.getD t.2.1 (0, 0, 0)) := by decide

/-- On the octahedron, attracted signs are exactly fused signs in disguise: each face
reverses all its signs or none, by the parity of the face. -/
theorem octa_attracted_iff (c : Corners) :
    (EdgeRule octaFaces c ∧ FaceRule octaFaces c) ↔
    ∃ b, OctaFused b ∧ ∀ i < 8, ∀ v ∈ faceList (octaFaces.getD i (0, 0, 0)),
      c i v = disguise b i v := by
  constructor
  · rintro ⟨he, hf⟩
    refine ⟨fun v => c (octaRef v) v ^^ octaPar (octaRef v), ?_, octa_attracted_form c he⟩
    intro i hi
    have hform := octa_attracted_form c he i hi
    have := hf i (by simpa [octaFaces] using hi)
    rw [hform _ (by simp [faceList]), hform _ (by simp [faceList]),
      hform _ (by simp [faceList])] at this
    simp only [disguise] at this
    rwa [mixed_xor] at this
  · rintro ⟨b, hb, hc⟩
    constructor
    · intro t ht
      rw [octa_shared] at ht
      obtain ⟨h1, h2, m1, m2⟩ := octa_shared_mem t ht
      rw [hc _ h1 _ m1, hc _ h2 _ m2]
      exact octa_disguise_edge b t (by rw [octa_shared]; exact ht)
    · intro i hi
      have hi8 : i < 8 := by simpa [octaFaces] using hi
      rw [hc i hi8 _ (by simp [faceList]), hc i hi8 _ (by simp [faceList]),
        hc i hi8 _ (by simp [faceList])]
      simp only [disguise]
      rw [mixed_xor]
      exact hb i hi8

end TriangleGrid
