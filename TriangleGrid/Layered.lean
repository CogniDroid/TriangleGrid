/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# Every allowed pattern on the packing is layered

*The Triangle Grid: Mirrors, Flips and Half-Turns*, section 3, "Every allowed pattern is layered".

## What this file depends on

The packing of octahedra and tetrahedra is described by its points, the integer triples
`(x, y, z)` with `x + y + z` even. Every unit cube `[x, x+1] × [y, y+1] × [z, z+1]` has
four such corners, and they form one tetrahedron of the packing; every tetrahedron arises
this way, once. A sign pattern is a function `s : ℤ → ℤ → ℤ → Bool` (fused signs: one sign
per point; its values at odd points are never used).

The hypothesis is the triangle rule on the four faces of every tetrahedron: no face has
three equal signs. Every triangle of the packing is a face of a tetrahedron, so this is the
triangle rule of the document, nothing more.

## Proved here

* `local_rule`: a tetrahedron's signs split two and two, and exactly one of its three
  pairs of opposite edges joins equal signs (its axis).
* `fz_step`, `fx_step`, `fy_step`: the axis is passed on to the next cube along it.
* `never_three`: the three axes never all occur.
* `layered`: so for one axis, every edge inside the layers across it joins opposite signs.
* `flipped_by_shift`: hence one plain shift flips every sign.

## Known before

The result itself is established: these are the ground states of the nearest-neighbour
Ising antiferromagnet on the face-centred cubic lattice (two up, two down on every
tetrahedron), known to be stacks of antiferromagnetic layers across one axis since
A. Danielian, Phys. Rev. Lett. 6, 670 (1961), doi:10.1103/PhysRevLett.6.670; see also
Danielian, Phys. Rev. 133, A1344 (1964), and R. Stübel and W. Janke, arXiv:1810.05006
(2018) for the count `3 · 2^(2L) - 6`. This file gives a machine-checked proof.
-/

namespace Layered

abbrev Sig := Int → Int → Int → Bool

/-- Parity of a cube's corner `(x, y, z)`. -/
def Even3 (x y z : Int) : Prop := (x + y + z) % 2 = 0
instance (x y z : Int) : Decidable (Even3 x y z) := by unfold Even3; infer_instance

/-! The four even corners of the unit cube at `(x, y, z)`, named so that
`(a, b)` and `(c, d)` are its two z-edges, `(a, c)` and `(b, d)` its two y-edges,
`(a, d)` and `(b, c)` its two x-edges. -/
def ca (s : Sig) (x y z : Int) : Bool := if Even3 x y z then s x y z else s (x+1) y z
def cb (s : Sig) (x y z : Int) : Bool := if Even3 x y z then s (x+1) (y+1) z else s x (y+1) z
def cc (s : Sig) (x y z : Int) : Bool := if Even3 x y z then s (x+1) y (z+1) else s x y (z+1)
def cd (s : Sig) (x y z : Int) : Bool := if Even3 x y z then s x (y+1) (z+1) else s (x+1) (y+1) (z+1)

/-- The triangle rule on one face: not all three signs equal. -/
def Tri (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

/-- The triangle rule on the four faces of every tetrahedron. -/
def Valid (s : Sig) : Prop :=
  ∀ x y z, Tri (ca s x y z) (cb s x y z) (cc s x y z) ∧ Tri (ca s x y z) (cb s x y z) (cd s x y z) ∧
           Tri (ca s x y z) (cc s x y z) (cd s x y z) ∧ Tri (cb s x y z) (cc s x y z) (cd s x y z)

/-- One tetrahedron: opposite edges agree, and exactly one pair joins equal signs. -/
theorem local_rule (a b c d : Bool)
    (h1 : Tri a b c) (h2 : Tri a b d) (h3 : Tri a c d) (h4 : Tri b c d) :
    (a == b) = (c == d) ∧ (a == c) = (b == d) ∧ (a == d) = (b == c) ∧
    ((a == b) || (a == c) || (a == d)) = true ∧
    ((a == b) && (a == c)) = false ∧ ((a == b) && (a == d)) = false ∧ ((a == c) && (a == d)) = false := by
  unfold Tri at *
  revert h1 h2 h3 h4; revert a b c d; decide

/-- The axis flags of the cube at `(x, y, z)`: its z-, y- and x-edges join equal signs. -/
def fz (s : Sig) (x y z : Int) : Bool := ca s x y z == cb s x y z
def fy (s : Sig) (x y z : Int) : Bool := ca s x y z == cc s x y z
def fx (s : Sig) (x y z : Int) : Bool := ca s x y z == cd s x y z

theorem flags (s : Sig) (h : Valid s) (x y z : Int) :
    (fz s x y z = (cc s x y z == cd s x y z)) ∧ (fy s x y z = (cb s x y z == cd s x y z)) ∧
    (fx s x y z = (cb s x y z == cc s x y z)) ∧
    (fz s x y z || fy s x y z || fx s x y z) = true ∧
    (fz s x y z && fy s x y z) = false ∧ (fz s x y z && fx s x y z) = false ∧
    (fy s x y z && fx s x y z) = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h x y z
  have := local_rule _ _ _ _ h1 h2 h3 h4
  unfold fz fy fx
  exact this

theorem par_z (x y z : Int) : Even3 x y (z+1) ↔ ¬ Even3 x y z := by unfold Even3; omega
theorem par_y (x y z : Int) : Even3 x (y+1) z ↔ ¬ Even3 x y z := by unfold Even3; omega
theorem par_x (x y z : Int) : Even3 (x+1) y z ↔ ¬ Even3 x y z := by unfold Even3; omega

/-- The axis z is passed on to the cube above: the top z-edge of one cube is the
bottom z-edge of the next. -/
theorem fz_step (s : Sig) (h : Valid s) (x y z : Int) : fz s x y z = fz s x y (z+1) := by
  rw [(flags s h x y z).1]
  unfold fz ca cb cc cd
  by_cases e : Even3 x y z
  · have e' : ¬ Even3 x y (z+1) := fun h' => ((par_z x y z).mp h') e
    simp [e, e']
  · have e' : Even3 x y (z+1) := (par_z x y z).mpr e
    simp [e, e']

theorem fy_step (s : Sig) (h : Valid s) (x y z : Int) : fy s x y z = fy s x (y+1) z := by
  rw [(flags s h x y z).2.1]
  unfold fy ca cb cc cd
  by_cases e : Even3 x y z
  · have e' : ¬ Even3 x (y+1) z := fun h' => ((par_y x y z).mp h') e
    simp [e, e']
  · have e' : Even3 x (y+1) z := (par_y x y z).mpr e
    simp [e, e']

theorem fx_step (s : Sig) (h : Valid s) (x y z : Int) : fx s x y z = fx s (x+1) y z := by
  by_cases e : Even3 x y z
  · rw [(flags s h x y z).2.2.1, (flags s h (x+1) y z).2.2.1]
    have e' : ¬ Even3 (x+1) y z := fun h' => ((par_x x y z).mp h') e
    unfold cb cc; simp [e, e']
  · have e' : Even3 (x+1) y z := (par_x x y z).mpr e
    unfold fx ca cd; simp [e, e']

/-- A function on the integers that does not change from each integer to the next is constant. -/
theorem const_of_step (f : Int → Bool) (hf : ∀ z, f z = f (z+1)) (a b : Int) : f a = f b := by
  have up : ∀ (a : Int) (n : Nat), f a = f (a + n) := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hf]; congr 1; omega
  by_cases hab : a ≤ b
  · have := up a (b - a).toNat
    rw [this]; congr 1; omega
  · have := up b (a - b).toNat
    rw [this]; congr 1; omega

/-- The three axes never all occur. -/
theorem never_three (s : Sig) (h : Valid s) :
    ¬ ((∃ x y z, fz s x y z = true) ∧ (∃ x y z, fx s x y z = true) ∧ (∃ x y z, fy s x y z = true)) := by
  rintro ⟨⟨a1, a2, a3, hA⟩, ⟨b1, b2, b3, hB⟩, ⟨c1, c2, c3, hC⟩⟩
  have lz : ∀ x y z z', fz s x y z = fz s x y z' := fun x y z z' =>
    const_of_step (fun t => fz s x y t) (fun t => fz_step s h x y t) z z'
  have lx : ∀ x x' y z, fx s x y z = fx s x' y z := fun x x' y z =>
    const_of_step (fun t => fx s t y z) (fun t => fx_step s h t y z) x x'
  have ly : ∀ x y y' z, fy s x y z = fy s x y' z := fun x y y' z =>
    const_of_step (fun t => fy s x t z) (fun t => fy_step s h x t z) y y'
  obtain ⟨-, -, -, hor, hzy, hzx, hyx⟩ := flags s h a1 b2 c3
  -- the point P = (a1, b2, c3) has one of the three axes
  cases hz : fz s a1 b2 c3 <;> cases hy : fy s a1 b2 c3 <;> cases hx : fx s a1 b2 c3 <;>
    simp_all
  · -- axis x at P: the cube (c1, b2, c3) has axes x and y
    have h1 : fx s c1 b2 c3 = true := by rw [lx c1 a1]; exact hx
    have h2 : fy s c1 b2 c3 = true := by rw [ly c1 b2 c2]; exact hC
    have := (flags s h c1 b2 c3).2.2.2.2.2.2
    simp_all
  · -- axis y at P: the cube (a1, a2, c3) has axes y and z
    have h1 : fy s a1 a2 c3 = true := by rw [ly a1 a2 b2]; exact hy
    have h2 : fz s a1 a2 c3 = true := by rw [lz a1 a2 c3 a3]; exact hA
    have := (flags s h a1 a2 c3).2.2.2.2.1
    simp_all
  · -- axis z at P: the cube (a1, b2, b3) has axes z and x
    have h1 : fz s a1 b2 b3 = true := by rw [lz a1 b2 b3 c3]; exact hz
    have h2 : fx s a1 b2 b3 = true := by rw [lx a1 b1]; exact hB
    have := (flags s h a1 b2 b3).2.2.2.2.2.1
    simp_all

theorem bne_false {a b : Bool} (h : (a == b) = false) : a ≠ b := by
  intro e; subst e; simp at h

/-- **Every allowed pattern is layered.** For one axis, every edge inside the layers across it
joins opposite signs: in the layers across z, the edges `(1, 1, 0)` and `(1, -1, 0)`; across x,
`(0, 1, 1)` and `(0, 1, -1)`; across y, `(1, 0, 1)` and `(1, 0, -1)`. -/
theorem layered (s : Sig) (h : Valid s) :
    (∀ x y z, Even3 x y z → s x y z ≠ s (x+1) (y+1) z ∧ s (x+1) (y-1) z ≠ s x y z) ∨
    (∀ x y z, Even3 x y z → s x y z ≠ s x (y+1) (z+1) ∧ s x (y+1) (z-1) ≠ s x y z) ∨
    (∀ x y z, Even3 x y z → s x y z ≠ s (x+1) y (z+1) ∧ s (x+1) y (z-1) ≠ s x y z) := by
  have nt := never_three s h
  have hz1 : ∀ y : Int, y - 1 + 1 = y := fun y => by omega
  by_cases az : ∃ x y z, fz s x y z = true
  · by_cases ax : ∃ x y z, fx s x y z = true
    · -- then y never occurs
      have ay : ∀ x y z, fy s x y z = false := by
        intro x y z
        cases hh : fy s x y z
        · rfl
        · exact absurd ⟨az, ax, ⟨x, y, z, hh⟩⟩ nt
      right; right
      intro x y z e
      have o : ¬ Even3 x y (z-1) := by unfold Even3 at *; omega
      have h1 := ay x y z
      have h2 := ay x y (z-1)
      unfold fy ca cc at h1 h2
      simp [e, o, hz1] at h1 h2
      exact ⟨bne_false (by simpa using h1), bne_false (by simpa using h2)⟩
    · have ax' : ∀ x y z, fx s x y z = false := by
        intro x y z
        cases hh : fx s x y z
        · rfl
        · exact absurd ⟨x, y, z, hh⟩ ax
      right; left
      intro x y z e
      have o : ¬ Even3 x y (z-1) := by unfold Even3 at *; omega
      have h1 := ax' x y z
      have h2 := ax' x y (z-1)
      rw [(flags s h x y (z-1)).2.2.1] at h2
      unfold fx ca cd at h1
      unfold cb cc at h2
      simp [e, o, hz1] at h1 h2
      exact ⟨bne_false (by simpa using h1), bne_false (by simpa using h2)⟩
  · have az' : ∀ x y z, fz s x y z = false := by
      intro x y z
      cases hh : fz s x y z
      · rfl
      · exact absurd ⟨x, y, z, hh⟩ az
    left
    intro x y z e
    have o : ¬ Even3 x (y-1) z := by unfold Even3 at *; omega
    have h1 := az' x y z
    have h2 := az' x (y-1) z
    unfold fz ca cb at h1 h2
    simp [e, o, hz1] at h1 h2
    exact ⟨bne_false (by simpa using h1), bne_false (by simpa using h2)⟩

/-- **One plain shift flips every sign**: by `(1, 1, 0)`, `(0, 1, 1)` or `(1, 0, 1)`. -/
theorem flipped_by_shift (s : Sig) (h : Valid s) :
    (∀ x y z, Even3 x y z → s (x+1) (y+1) z ≠ s x y z) ∨
    (∀ x y z, Even3 x y z → s x (y+1) (z+1) ≠ s x y z) ∨
    (∀ x y z, Even3 x y z → s (x+1) y (z+1) ≠ s x y z) := by
  rcases layered s h with l | l | l
  · exact Or.inl fun x y z e => fun q => (l x y z e).1 q.symm
  · exact Or.inr (Or.inl fun x y z e => fun q => (l x y z e).1 q.symm)
  · exact Or.inr (Or.inr fun x y z e => fun q => (l x y z e).1 q.symm)

/-- The hypothesis is not empty: the pattern given by the parity of `x` keeps the rule. -/
example : Valid (fun x _ _ => decide (x % 2 = 0)) := by
  intro x y z
  unfold Tri ca cb cc cd
  by_cases e : Even3 x y z <;> simp [e] <;> omega

end Layered
