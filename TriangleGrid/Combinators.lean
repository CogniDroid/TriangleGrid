/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/

/-!
# No half-step for the duality of Lafont's directed combinators

Lafont's directed combinators (Interaction combinators, Information and
Computation 137, 1997, section 3.4) have the binary symbols `γ, γ*, δ, δ*`
and two erasers. Between the binary symbols there are four rules:

* annihilation for `γ, γ*` and for `δ, δ*`;
* commutation for `γ, δ*` and for `δ, γ*`;

and no rule for the other pairs (`γ, γ`, `γ, δ`, `γ*, δ*`, …).
So the four binary symbols form a square of interactions,
`γ — γ* — δ — δ* — γ`, whose sides are alternately annihilation and
commutation.

A symmetry of the system renames the symbols (perhaps also exchanging the
two auxiliary ports of a cell). On the binary symbols it gives a map `f`
that keeps, for every pair, whether the pair has a rule and of which kind.
The *star* sends each combinator to its dual partner: `γ ↔ γ*`, `δ ↔ δ*`.

Proved below, by checking all `4 ^ 4` maps:

* the star keeps the square of interactions;
* every map that keeps it is undone by doing it twice;
* so no symmetry done twice gives the star: the duality has no half-step.

The computer check in *The Triangle Grid: Mirrors, Flips and Half-Turns*, section 2, works
with the full rules, ports included: there are 16 symmetries, four of them
quarter-turns, and each quarter-turn done twice exchanges the auxiliary
ports of every cell, a mirror, never the star. That finer count is not
proved here; the statement here is what makes the star impossible to halve
whatever is done with the ports.
-/

namespace TriangleGrid.Combinators

/-- The binary directed combinators: `g = γ`, `G = γ*`, `d = δ`, `D = δ*`. -/
inductive Sym where
  | g | G | d | D
  deriving DecidableEq, Repr

open Sym

/-- What happens when two cells meet at their principal ports. -/
inductive Kind where
  | none | annihilate | commute
  deriving DecidableEq, Repr

/-- The rules of the directed combinators, on the binary symbols. -/
def rule : Sym → Sym → Kind
  | g, G | G, g | d, D | D, d => .annihilate
  | g, D | D, g | d, G | G, d => .commute
  | _, _ => .none

/-- A map of symbols keeps the rules when every pair meets as its image does. -/
def Keeps (f : Sym → Sym) : Prop := ∀ s t, rule (f s) (f t) = rule s t

/-- The star: each combinator to its dual partner. -/
def star : Sym → Sym
  | g => G | G => g | d => D | D => d

/-- A map of four symbols, given by its four values. -/
def mk (a b c e : Sym) : Sym → Sym
  | g => a | G => b | d => c | D => e

theorem mk_eq (f : Sym → Sym) : f = mk (f g) (f G) (f d) (f D) := by
  funext s; cases s <;> rfl

/-- The star keeps the rules. -/
theorem star_keeps : Keeps star := by
  intro s t; cases s <;> cases t <;> rfl

/-- Checked over all `4 ^ 4` maps given by four values. -/
theorem mk_involutive (a b c e : Sym) (h : Keeps (mk a b c e)) :
    ∀ s, mk a b c e (mk a b c e s) = s := by
  revert h
  cases a <;> cases b <;> cases c <;> cases e <;>
    first
    | (intro _ s; cases s <;> rfl)
    | (intro h; exfalso;
       first
       | exact absurd (h g G) (by decide)
       | exact absurd (h d D) (by decide)
       | exact absurd (h g D) (by decide)
       | exact absurd (h d G) (by decide)
       | exact absurd (h g g) (by decide)
       | exact absurd (h G G) (by decide)
       | exact absurd (h d d) (by decide)
       | exact absurd (h D D) (by decide)
       | exact absurd (h g d) (by decide)
       | exact absurd (h G D) (by decide))

/-- Every map that keeps the rules, done twice, changes nothing. -/
theorem keeps_involutive (f : Sym → Sym) (h : Keeps f) : ∀ s, f (f s) = s := by
  rw [mk_eq f] at h ⊢
  exact mk_involutive _ _ _ _ h

/-- No map that keeps the rules, done twice, gives the star. -/
theorem no_half_star (f : Sym → Sym) (h : Keeps f) : ¬ ∀ s, f (f s) = star s := by
  intro hs
  have h1 := hs g
  rw [keeps_involutive f h g] at h1
  exact absurd h1 (by decide)

end TriangleGrid.Combinators
