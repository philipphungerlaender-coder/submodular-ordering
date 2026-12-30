import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm

/-! # Tournaments, orders, submodular functions, and the Single-Row Facility Layout Problem: definitions

The elements are `0, …, n - 1`, that is, the elements of `Fin n`. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace TournamentOrders

variable {n : ℕ}

/-! ### Tournaments and orders -/

/-- `T` is a tournament: `T i i` never holds, and for `i ≠ j` exactly one of `T i j` and `T j i` holds. We read `T i j` as
"`i` beats `j`" and write `i → j`. -/
def IsTournament (T : Fin n → Fin n → Prop) : Prop := (∀ i, ¬T i i) ∧ ∀ i j, i ≠ j → (T i j ↔ ¬T j i)

/-- An order of the elements is given by a permutation `σ`: the element `i` stands at position `σ i`. The tournament of an
order: every element beats all later elements. -/
def order (σ : Equiv.Perm (Fin n)) (i j : Fin n) : Prop := σ i < σ j

/-- `N⁺(v)`: the elements that `v` beats. For an order these are the elements after `v`. -/
def out (T : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) := {u | T v u}

/-- `N⁺[v] = N⁺(v) ∪ {v}`. -/
def outClosed (T : Fin n → Fin n → Prop) (v : Fin n) : Finset (Fin n) := insert v (out T v)

/-! ### Submodular functions -/

/-- `f` is submodular. (It need not be monotone or nonnegative.) -/
def Submodular {E : Type} [DecidableEq E] (f : Finset E → ℝ) : Prop :=
  ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- `f` is submodular with strict inequality for all pairs of sets where none contains the other. -/
def StrictlySubmodular {E : Type} [DecidableEq E] (f : Finset E → ℝ) : Prop :=
  ∀ A B, ¬A ⊆ B → ¬B ⊆ A → f (A ∪ B) + f (A ∩ B) < f A + f B

/-! ### The Single-Row Facility Layout Problem

Facilities with the lengths `l 0, …, l (n - 1)` are placed next to each other on a line, and `c i j` is the weight of the
pair `i, j`. -/

/-- The center of the facility `i` in the order `σ`: the lengths of all facilities before `i` and half of the length of
`i`. -/
def center (l : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  (∑ k with σ k < σ i, l k) + l i / 2

/-- The objective function of the Single-Row Facility Layout Problem: the weighted sum of the distances of the centers, over
all pairs `i < j`. -/
def layoutCost (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j with i < j, c i j * |center l σ i - center l σ j|

/-- The same objective function in betweenness form for any tournament `T`: a constant, and `l k * c i j` for all triples
with `i → k → j`. There is no condition on the cycles of `T`. -/
def tournamentCost (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (T : Fin n → Fin n → Prop) : ℝ :=
  (∑ i, ∑ j with i < j, c i j * ((l i + l j) / 2)) + ∑ k, l k * ∑ i, ∑ j, if T i k ∧ T k j then c i j else 0

/-- The objective function with one variable `y i j ∈ {1, -1}` for every pair, `y j i = -y i j`, where `y i j = 1` means
`i → j`. There is no condition on triples. -/
def signCost (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (y : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j with i < j, c i j * ((l i + l j) / 2 + ∑ k with k ≠ i ∧ k ≠ j, l k * ((1 + y i k * y k j) / 2))

/-- The same for weights that depend on the direction: `c i j` is the cost per unit of length if `i` stands before `j`. The sum
is over all pairs with `i` before `j`. -/
def directedLayoutCost (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j with σ i < σ j, c i j * (center l σ j - center l σ i)

/-- The betweenness form of `directedLayoutCost` for any tournament `T`. -/
def directedTournamentCost (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (T : Fin n → Fin n → Prop) : ℝ :=
  (∑ i, ∑ j with T i j, c i j * ((l i + l j) / 2)) + ∑ k, l k * ∑ i, ∑ j, if T i k ∧ T k j then c i j else 0

end TournamentOrders
