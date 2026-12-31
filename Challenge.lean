import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Convex.Function

/-!
# Tournaments and orders with submodular costs: definitions and statements

This file contains all definitions and the statements of the theorems. The proofs are in the folder `Submodular`. The
elements are `0, …, n - 1`, that is, the elements of `Fin n`.
-/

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

/-! ### Orders are at least as good as tournaments -/

/-- **Tournaments and orders with submodular costs (KwikSort with weights).** For every tournament `T` and all weights
`w ≥ 0` there is a probability distribution `μ` on the orders such that for **every** submodular function `f` the expected
value of `∑ v, w v * f (N⁺(v))` for the random order is at most the value for `T`, and the same holds with the closed
neighbourhoods `N⁺[v]`. The distribution depends on `T` and `w` only, not on `f`. -/
theorem exists_distribution {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧ ∀ f : Finset (Fin n) → ℝ, Submodular f →
      ∑ σ, μ σ * ∑ v, w v * f (out (order σ) v) ≤ ∑ v, w v * f (out T v) ∧
      ∑ σ, μ σ * ∑ v, w v * f (outClosed (order σ) v) ≤ ∑ v, w v * f (outClosed T v) := by
  sorry

/-- **An order is at least as good as the tournament**, for two submodular functions at the same time, one for `N⁺(v)` and one
for `N⁺[v]`. -/
theorem exists_order_le {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v)
    {f g : Finset (Fin n) → ℝ} (hf : Submodular f) (hg : Submodular g) : ∃ σ : Equiv.Perm (Fin n),
      ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) ≤ ∑ v, w v * (f (out T v) + g (outClosed T v)) := by
  sorry

/-- **The minimum over all tournaments is attained by an order.** -/
theorem exists_best_order {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) {f g : Finset (Fin n) → ℝ} (hf : Submodular f)
    (hg : Submodular g) : ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T →
      ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) ≤ ∑ v, w v * (f (out T v) + g (outClosed T v)) := by
  sorry

/-! ### Prescribed pairs -/

/-- **`exists_distribution` with prescribed pairs.** In all orders that have a positive probability, `i` stands before `j` if
`i → j` and this arc lies on no directed 3-cycle, that is, there is no `k` with `j → k → i`. -/
theorem exists_distribution_forced {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      (∀ σ, μ σ ≠ 0 → ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j) ∧
      ∀ f : Finset (Fin n) → ℝ, Submodular f →
        ∑ σ, μ σ * ∑ v, w v * f (out (order σ) v) ≤ ∑ v, w v * f (out T v) ∧
        ∑ σ, μ σ * ∑ v, w v * f (outClosed (order σ) v) ≤ ∑ v, w v * f (outClosed T v) := by
  sorry

/-- **An order that is at least as good as the tournament and respects all arcs on no directed 3-cycle**: if `i → j` and there
is no `k` with `j → k → i`, then `i` stands before `j`. -/
theorem exists_order_le_forced {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v)
    {f g : Finset (Fin n) → ℝ} (hf : Submodular f) (hg : Submodular g) : ∃ σ : Equiv.Perm (Fin n),
      ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) ≤ ∑ v, w v * (f (out T v) + g (outClosed T v)) ∧
        ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j := by
  sorry

/-! ### Strict inequality -/

/-- If `f` is strictly submodular and all weights are positive, then every tournament that is not transitive costs more than
some order. -/
theorem exists_order_lt {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 < w v)
    {f g : Finset (Fin n) → ℝ} (hf : StrictlySubmodular f) (hg : Submodular g) (hne : ¬∀ i j k, T i j → T j k → T i k) :
    ∃ σ : Equiv.Perm (Fin n), ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) <
      ∑ v, w v * (f (out T v) + g (outClosed T v)) := by
  sorry

/-- **If `f` is strictly submodular and all weights are positive, then every optimal tournament is transitive.** -/
theorem transitive_of_optimal {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 < w v)
    {f g : Finset (Fin n) → ℝ} (hf : StrictlySubmodular f) (hg : Submodular g)
    (hopt : ∀ T' : Fin n → Fin n → Prop, IsTournament T' →
      ∑ v, w v * (f (out T v) + g (outClosed T v)) ≤ ∑ v, w v * (f (out T' v) + g (outClosed T' v))) :
    ∀ i j k, T i j → T j k → T i k := by
  sorry

/-! ### The Single-Row Facility Layout Problem -/

section Layout

variable {c : Fin n → Fin n → ℝ} {l : Fin n → ℝ}

/-- **The betweenness form of the objective function**: for an order, `tournamentCost` is the objective function of the
Single-Row Facility Layout Problem. -/
theorem layoutCost_eq (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) (σ : Equiv.Perm (Fin n)) :
    layoutCost c l σ = tournamentCost c l (order σ) := by
  sorry

/-- **For the Single-Row Facility Layout Problem, tournaments are not better than orders**: for every tournament `T` there is
an order whose layout costs at most the value of the betweenness form for `T`. So the 3-cycle conditions can be left out. -/
theorem exists_layout_le (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k)
    {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    ∃ σ : Equiv.Perm (Fin n), layoutCost c l σ ≤ tournamentCost c l T := by
  sorry

/-- The optimal order is at least as good as every tournament. -/
theorem exists_best_layout (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T → layoutCost c l σ ≤ tournamentCost c l T := by
  sorry

/-- **The Single-Row Facility Layout Problem is an unconstrained quadratic problem in `1, -1` variables**, one for every
pair: the variables of an order give its objective value, and for every choice of the variables there is an order that is at
least as good. -/
theorem layout_sign (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) :
    (∀ σ : Equiv.Perm (Fin n), layoutCost c l σ = signCost c l fun i j => if i = j then 0 else if σ i < σ j then 1 else -1) ∧
      ∀ y : Fin n → Fin n → ℝ, (∀ i j, i ≠ j → y i j = 1 ∨ y i j = -1) → (∀ i j, y j i = -y i j) →
        ∃ σ : Equiv.Perm (Fin n), layoutCost c l σ ≤ signCost c l y := by
  sorry

/-- If all weights and all lengths are positive, then every tournament with a cycle costs more than some layout. -/
theorem exists_layout_lt (hc : ∀ i j, i ≠ j → 0 < c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 < l k)
    {T : Fin n → Fin n → Prop} (hT : IsTournament T) (hne : ¬∀ i j k, T i j → T j k → T i k) :
    ∃ σ : Equiv.Perm (Fin n), layoutCost c l σ < tournamentCost c l T := by
  sorry

/-- **If all weights and all lengths are positive, then every optimal tournament is transitive.** -/
theorem transitive_of_optimal_layout (hc : ∀ i j, i ≠ j → 0 < c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 < l k)
    {T : Fin n → Fin n → Prop} (hT : IsTournament T)
    (hopt : ∀ T' : Fin n → Fin n → Prop, IsTournament T' → tournamentCost c l T ≤ tournamentCost c l T') :
    ∀ i j k, T i j → T j k → T i k := by
  sorry

end Layout

/-- For equal lengths `1` the objective function is the one of the Minimum Linear Arrangement Problem. -/
theorem layoutCost_one (c : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : layoutCost c (fun _ => 1) σ =
    ∑ i, ∑ j with i < j, c i j * |((σ i : ℕ) : ℝ) - ((σ j : ℕ) : ℝ)| := by
  sorry

/-! ### The Single-Row Facility Layout Problem with weights that depend on the direction

The conditions `c i j = c j i` are not needed here. -/

section Directed

variable {c : Fin n → Fin n → ℝ} {l : Fin n → ℝ}

/-- For an order, `directedTournamentCost` is the objective function with weights that depend on the direction. -/
theorem directedLayoutCost_eq (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    directedLayoutCost c l σ = directedTournamentCost c l (order σ) := by
  sorry

/-- For symmetric weights the two objective functions are equal. -/
theorem directedLayoutCost_of_symm (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) (σ : Equiv.Perm (Fin n)) :
    directedLayoutCost c l σ = layoutCost c l σ := by
  sorry

/-- **KwikSort with the lengths as weights.** For every tournament `T` and all lengths `l ≥ 0` there is a probability
distribution `μ` on the orders such that for **all** weights `c ≥ 0` (which may depend on the direction) the expected cost of
the layout is at most the value for `T`. In all orders that have a positive probability, `i` stands before `j` if `i → j` and
this arc lies on no directed 3-cycle. -/
theorem exists_layout_distribution (hl : ∀ k, 0 ≤ l k) {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      (∀ σ, μ σ ≠ 0 → ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j) ∧
      ∀ c : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ c i j) →
        ∑ σ, μ σ * directedLayoutCost c l σ ≤ directedTournamentCost c l T := by
  sorry

/-- For every tournament there is an order that costs at most as much, for weights that depend on the direction. It respects
all arcs on no directed 3-cycle. -/
theorem exists_directed_layout_le (hc : ∀ i j, 0 ≤ c i j) (hl : ∀ k, 0 ≤ l k) {T : Fin n → Fin n → Prop}
    (hT : IsTournament T) : ∃ σ : Equiv.Perm (Fin n), directedLayoutCost c l σ ≤ directedTournamentCost c l T ∧
      ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j := by
  sorry

/-- The optimal order is at least as good as every tournament, for weights that depend on the direction. -/
theorem exists_best_directed_layout (hc : ∀ i j, 0 ≤ c i j) (hl : ∀ k, 0 ≤ l k) : ∃ σ : Equiv.Perm (Fin n),
    ∀ T : Fin n → Fin n → Prop, IsTournament T → directedLayoutCost c l σ ≤ directedTournamentCost c l T := by
  sorry

/-- **If all lengths are positive and every pair has a positive weight in at least one direction, then every optimal
tournament is transitive**, for weights that depend on the direction. -/
theorem transitive_of_optimal_directed_layout (hc : ∀ i j, 0 ≤ c i j) (hp : ∀ i j, i ≠ j → 0 < c i j + c j i)
    (hl : ∀ k, 0 < l k) {T : Fin n → Fin n → Prop} (hT : IsTournament T) (hopt : ∀ T' : Fin n → Fin n → Prop,
      IsTournament T' → directedTournamentCost c l T ≤ directedTournamentCost c l T') : ∀ i j k, T i j → T j k → T i k := by
  sorry

/-! ### The price of the directed 3-cycles

Let `σ` be an optimal order and `L` the sum of the lengths. Then `L` times the value of a tournament is at least `L` times the
cost of `σ` plus a term for every directed 3-cycle. -/

/-- **The price of the directed 3-cycles, for weights that depend on the direction.** The sum on the left is over all ordered
triples `i → j → k → i`, so that every directed 3-cycle appears three times. -/
theorem exists_best_directed_layout_cycles (hc : ∀ i j, 0 ≤ c i j) (hl : ∀ k, 0 ≤ l k) : ∃ σ : Equiv.Perm (Fin n),
    ∀ T : Fin n → Fin n → Prop, IsTournament T → (∑ k, l k) * directedLayoutCost c l σ +
      (∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then (c i j + c j i) * l k * (l i + l j) else 0) / 2 ≤
        (∑ k, l k) * directedTournamentCost c l T := by
  sorry

/-- **The price of the directed 3-cycles, for the Single-Row Facility Layout Problem.** The second sum is over all ordered
triples `i → j → k → i`, so that every directed 3-cycle appears three times. -/
theorem exists_best_layout_cycles (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T → (∑ k, l k) * layoutCost c l σ +
      (∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then c i j * l k * (l i + l j) else 0) ≤
        (∑ k, l k) * tournamentCost c l T := by
  sorry

end Directed

/-! ### Concave functions of submodular costs -/

/-- **One distribution for all elements.** For every submodular function `f` and every tournament `T` there is a probability
distribution on the orders such that for **every** element `v` the expected values of `f (N⁺(v))` and of `f (N⁺[v])` are at most
the values for `T`. (In `exists_distribution` the distribution depends on the weights, but not on `f`; here it depends on `f`.) -/
theorem exists_distribution_elements {T : Fin n → Fin n → Prop} (hT : IsTournament T) {f : Finset (Fin n) → ℝ}
    (hf : Submodular f) : ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      ∀ v, ∑ σ, μ σ * f (out (order σ) v) ≤ f (out T v) ∧ ∑ σ, μ σ * f (outClosed (order σ) v) ≤ f (outClosed T v) := by
  sorry

/-- **Concave functions of submodular costs.** Let `f` be submodular with values in the interval `I`, and let `Ψ` be a function
of the `2n` numbers `f (N⁺(v))` and `f (N⁺[v])` that is concave and nondecreasing in each of them, for all values in `I`. Then the
minimum over all tournaments is attained by an order. -/
theorem exists_best_order_concave {f : Finset (Fin n) → ℝ} (hf : Submodular f) {I : Set ℝ} (hI : ∀ A, f A ∈ I)
    {Ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hΨ : ConcaveOn ℝ {x | ∀ v, x.1 v ∈ I ∧ x.2 v ∈ I} Ψ)
    (hm : MonotoneOn Ψ {x | ∀ v, x.1 v ∈ I ∧ x.2 v ∈ I}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T →
      Ψ (fun v => f (out (order σ) v), fun v => f (outClosed (order σ) v)) ≤
        Ψ (fun v => f (out T v), fun v => f (outClosed T v)) := by
  sorry

/-- **Concave functions of several costs with the same weights.** For fixed weights, the distribution in `exists_distribution` does
not depend on the submodular function. So let `Ψ` be a function of `k` costs with the same weights that is concave and
nondecreasing in each of them, for all values in the interval `I`. Then the minimum over all tournaments is attained by an
order. -/
theorem exists_best_order_concave_costs {k : ℕ} {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) {f g : Fin k → Finset (Fin n) → ℝ}
    (hf : ∀ i, Submodular (f i)) (hg : ∀ i, Submodular (g i)) {I : Set ℝ}
    (hI : ∀ T : Fin n → Fin n → Prop, IsTournament T → ∀ i, ∑ v, w v * (f i (out T v) + g i (outClosed T v)) ∈ I)
    {Ψ : (Fin k → ℝ) → ℝ} (hΨ : ConcaveOn ℝ {x | ∀ i, x i ∈ I} Ψ) (hm : MonotoneOn Ψ {x | ∀ i, x i ∈ I}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T →
      Ψ (fun i => ∑ v, w v * (f i (out (order σ) v) + g i (outClosed (order σ) v))) ≤
        Ψ (fun i => ∑ v, w v * (f i (out T v) + g i (outClosed T v))) := by
  sorry

end TournamentOrders
