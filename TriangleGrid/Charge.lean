/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# A charge kept by every interaction of Lafont's directed combinators

Lafont's directed combinators (Interaction combinators, Information and
Computation 137, 1997, section 3.4, Fig. 16) have six symbols: `γ, γ*, δ, δ*`
with two auxiliary ports and the erasers `ε, ε*`. Nine rules tell what two
cells joined at their principal ports become:

* `γ γ*`, `δ δ*`, `ε ε*` annihilate: no cell is left;
* `γ δ*` commutes into two `δ*` and two `γ`; `δ γ*` into two `γ*` and two `δ`;
* `γ ε*` and `δ ε*` leave two `ε*`; `ε γ*` and `ε δ*` leave two `ε`.

Only the cells matter here, not how they are wired. Count `+1` for every
`γ, δ, ε*` and `−1` for every `γ*, δ*, ε`: the *charge*. Proved below:

* every rule keeps the charge;
* so does every step of interaction, and every run of steps;
* the star, which sends each combinator to its dual partner, reverses it;
* so a net can reach its own dual only if its charge is zero.
-/

namespace TriangleGrid.Charge

/-- The directed combinators: `g = γ`, `G = γ*`, `d = δ`, `D = δ*`, `e = ε`, `E = ε*`. -/
inductive Cell where
  | g | G | d | D | e | E
  deriving DecidableEq, Repr

open Cell

/-- The charge of one cell. -/
def w : Cell → Int
  | g => 1 | G => -1 | d => 1 | D => -1 | e => -1 | E => 1

/-- The charge of a list of cells. -/
def charge : List Cell → Int
  | [] => 0
  | x :: l => w x + charge l

/-- The cells that two cells joined at their principal ports become. -/
def rule : Cell → Cell → Option (List Cell)
  | g, G | G, g | d, D | D, d | e, E | E, e => some []
  | g, D | D, g => some [D, D, g, g]
  | d, G | G, d => some [G, G, d, d]
  | g, E | E, g | d, E | E, d => some [E, E]
  | e, G | G, e | e, D | D, e => some [e, e]
  | _, _ => none

/-- The star: each combinator to its dual partner. -/
def star : Cell → Cell
  | g => G | G => g | d => D | D => d | e => E | E => e

def keeps (s t : Cell) : Bool :=
  match rule s t with
  | some r => charge r == w s + w t
  | none => true

theorem all_keep (s t : Cell) : keeps s t = true := by
  cases s <;> cases t <;> rfl

/-- Every rule keeps the charge. -/
theorem rule_keeps {s t : Cell} {r : List Cell} (h : rule s t = some r) :
    charge r = w s + w t := by
  have := all_keep s t
  simp only [keeps, h] at this
  exact beq_iff_eq.mp this

theorem charge_append (a b : List Cell) : charge (a ++ b) = charge a + charge b := by
  induction a with
  | nil => simp [charge]
  | cons x a ih => simp only [List.cons_append, charge, ih]; omega

theorem charge_perm {a b : List Cell} (h : a.Perm b) : charge a = charge b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [charge, ih]
  | swap x y l => simp only [charge]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- One step of interaction: two cells of the net, joined at their principal
ports, are replaced by what their rule gives; the order of cells does not matter. -/
def Step (l l' : List Cell) : Prop :=
  ∃ s t r rest, rule s t = some r ∧ l.Perm (s :: t :: rest) ∧ l' = r ++ rest

/-- Any number of steps. -/
inductive Reach : List Cell → List Cell → Prop
  | refl (l : List Cell) : Reach l l
  | step {l l' l'' : List Cell} : Step l l' → Reach l' l'' → Reach l l''

/-- Every step keeps the charge. -/
theorem step_keeps {l l' : List Cell} (h : Step l l') : charge l' = charge l := by
  obtain ⟨s, t, r, rest, hr, hp, rfl⟩ := h
  rw [charge_append, rule_keeps hr, charge_perm hp]
  simp only [charge]; omega

/-- Every run of steps keeps the charge. -/
theorem reach_keeps {l l' : List Cell} (h : Reach l l') : charge l' = charge l := by
  induction h with
  | refl => rfl
  | step hs _ ih => rw [ih, step_keeps hs]

/-- The star reverses the charge. -/
theorem charge_star (l : List Cell) : charge (l.map star) = - charge l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp only [List.map, charge, star, w, ih] <;> omega

/-- A net can reach its own dual only if its charge is zero. -/
theorem dual_needs_zero {l : List Cell} (h : Reach l (l.map star)) : charge l = 0 := by
  have h1 := reach_keeps h
  rw [charge_star] at h1
  omega

end TriangleGrid.Charge
