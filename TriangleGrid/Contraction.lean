/-
Copyright (c) 2026 Dries Frederickx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dries Frederickx
-/
import TriangleGrid.Views

/-!
# Reuse toward neighbours

Positions as in `Views`, in the order of h: `0 = A⁺`, `1 = A⁻`, `2 = ∼A⁻`, `3 = ∼A⁺`.
One step of h is `+ 1`; negation is two steps, `+ 2`.

In linear logic every occurrence of an atom is joined to exactly one partner.
In the four-view reading a view reaches both neighbours at the same time
(arms straight and crossed together), so one occurrence can take part in more
than one link: that is contraction, reuse of one thing.

* **One-to-one pairing forces an even count** (`pairing_even`, `no_pairing_odd`,
  `zero_to_one_unpaired`): when each occurrence sits in exactly one pair, the number
  of occurrences is twice the number of pairs. So `0 ⊸ S0` in the screenshot's
  numerals (2 + 3 = 5 occurrences of one self-dual symbol) has no pairing.
* **Two hands at once allow an odd count** (`two_hands_odd`): A⁺ joined to both
  neighbours, A⁻ and ∼A⁺, covers three occurrences with neighbour links only.
* **No position is its own dual, and the dual is never a neighbour**
  (`no_self_dual`, `dual_not_neighbour`): so reuse that runs only toward
  neighbours never joins anything to its own dual.
* **The other hand is one step after negation** (`hinv_eq`): h⁻¹ = h ∘ ∼.
* **Contexts form the same ring** (`ctx_*`): a context is two neighbouring
  positions, context `e` = {e, e+1} (finite = context 0 = {A⁺, A⁻}, infinite =
  context 2 = {∼A⁻, ∼A⁺}). No context holds a position with its dual; negation
  carries each context to the one across; the context across shares no position;
  each neighbouring context shares exactly one.
-/

namespace Contraction

/-- The occurrences covered by a list of pairs, each pair giving two. -/
def occ {α : Type} : List (α × α) → List α
  | [] => []
  | (a, b) :: ps => a :: b :: occ ps

theorem pairing_even {α : Type} (ps : List (α × α)) :
    (occ ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [occ, List.length_cons, ih]
    omega

theorem no_pairing_odd {α : Type} (n : Nat) (h : n % 2 = 1) (ps : List (α × α)) :
    (occ ps).length ≠ n := by
  rw [pairing_even]
  omega

/-- `0 ⊸ S0` with zero = ⅂ ⅋ ⅂ and S y = y ⊗ ⅂: 2 + 3 = 5 occurrences. -/
theorem zero_to_one_unpaired {α : Type} (ps : List (α × α)) : (occ ps).length ≠ 5 :=
  no_pairing_odd 5 rfl ps

/-- Neighbours on the ring: one step of h either way. -/
def isNb (p q : Fin 4) : Bool := q == p + 1 || q == p + 3

/-- Three occurrences: A⁺, A⁻, ∼A⁺. -/
def hands : List (Fin 4) := [0, 1, 3]
/-- A⁺ (occurrence 0) reaches both neighbours at once. -/
def handLinks : List (Nat × Nat) := [(0, 1), (0, 2)]

def linkOk (o : List (Fin 4)) (l : Nat × Nat) : Bool :=
  match o[l.1]?, o[l.2]? with
  | some p, some q => isNb p q
  | _, _ => false

def covered (o : List (Fin 4)) (ls : List (Nat × Nat)) : Bool :=
  (List.range o.length).all fun i => ls.any fun l => l.1 == i || l.2 == i

def uses (ls : List (Nat × Nat)) (i : Nat) : Nat :=
  (ls.filter fun l => l.1 == i || l.2 == i).length

theorem two_hands_odd :
    handLinks.all (linkOk hands) = true ∧ covered hands handLinks = true ∧
    uses handLinks 0 = 2 ∧ hands.length % 2 = 1 := by
  decide +kernel

theorem no_self_dual : ∀ p : Fin 4, p + 2 ≠ p := by decide

theorem dual_not_neighbour : ∀ p : Fin 4, isNb p (p + 2) = false := by decide

theorem hinv_eq : ∀ p : Fin 4, p + 3 = (p + 2) + 1 := by decide

/-- Context `e` holds the neighbouring positions `e` and `e + 1`. -/
def inCtx (e p : Fin 4) : Bool := p == e || p == e + 1

theorem ctx_no_dual_pair :
    ∀ e p : Fin 4, inCtx e p = true → inCtx e (p + 2) = false := by decide

theorem ctx_negation_across :
    ∀ e p : Fin 4, inCtx (e + 2) (p + 2) = inCtx e p := by decide

theorem ctx_across_disjoint :
    ∀ e p : Fin 4, ¬ (inCtx e p = true ∧ inCtx (e + 2) p = true) := by decide

theorem ctx_beside_share :
    ∀ e : Fin 4,
      (([0, 1, 2, 3] : List (Fin 4)).filter fun p => inCtx e p && inCtx (e + 1) p).length = 1 := by
  decide

/-! ## Mirror and shadow of a context

A reflection keeps context `e` when it maps the context onto itself (its mirror),
and sends it to `e'` when it maps it onto `e'`. Of the three reflections of
`Views` (cs, ps, ns), exactly one keeps each context and the other two send it
across; none sends it beside. Only the turn h (`+ 1`) reaches a neighbour.
-/

def all4 : List (Fin 4) := [0, 1, 2, 3]

/-- `f` maps context `e` onto context `e'`. -/
def sendsB (f : Fin 4 → Fin 4) (e e' : Fin 4) : Bool :=
  all4.all fun p => inCtx e' (f p) == inCtx e p

/-- `f` maps context `e` onto itself. -/
def keepsB (f : Fin 4 → Fin 4) (e : Fin 4) : Bool := sendsB f e e

/-- The finite and infinite contexts are kept by the swap within a side, the
other two by the polarity swap. -/
theorem ctx_mirror :
    keepsB Views.cs 0 = true ∧ keepsB Views.cs 2 = true ∧
    keepsB Views.ps 1 = true ∧ keepsB Views.ps 3 = true := by
  decide

/-- Exactly one reflection keeps each context. -/
theorem ctx_one_mirror :
    ∀ e : Fin 4, ([keepsB Views.cs e, keepsB Views.ps e, keepsB Views.ns e].count true) = 1 := by
  decide

/-- Each reflection either keeps a context or sends it across. -/
theorem ctx_keep_or_across :
    ∀ e : Fin 4,
      (keepsB Views.cs e || sendsB Views.cs e (e + 2)) = true ∧
      (keepsB Views.ps e || sendsB Views.ps e (e + 2)) = true ∧
      (keepsB Views.ns e || sendsB Views.ns e (e + 2)) = true := by
  decide

/-- So the shadow, the context across, is reached by two reflections. -/
theorem ctx_two_shadows :
    ∀ e : Fin 4,
      ([sendsB Views.cs e (e + 2), sendsB Views.ps e (e + 2), sendsB Views.ns e (e + 2)].count true) = 2 := by
  decide

/-- No reflection sends a context beside it. -/
theorem ctx_no_mirror_beside :
    ∀ e : Fin 4,
      (sendsB Views.cs e (e + 1) || sendsB Views.cs e (e + 3) ||
       sendsB Views.ps e (e + 1) || sendsB Views.ps e (e + 3) ||
       sendsB Views.ns e (e + 1) || sendsB Views.ns e (e + 3)) = false := by
  decide

/-- The turn h reaches the context beside. -/
theorem ctx_turn_beside : ∀ e : Fin 4, sendsB (· + 1) e (e + 1) = true := by
  decide

end Contraction
