import Submodular.Layout

/-! # The Single-Row Facility Layout Problem with weights that depend on the direction

`c i j` is the cost per unit of length if `i` stands before `j`. The conditions `c i j = c j i` are not needed. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace TournamentOrders

variable {n : ℕ} {c : Fin n → Fin n → ℝ} {l : Fin n → ℝ}

/-- For an order, `directedTournamentCost` is the objective function with weights that depend on the direction. -/
theorem directedLayoutCost_eq (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    directedLayoutCost c l σ = directedTournamentCost c l (order σ) := by
  unfold directedTournamentCost
  change _ = _ + ∑ k, l k * between c (order σ) k
  rw [sum_between, directedLayoutCost, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : σ i < σ j
  · rw [ite_eq_left h, ite_eq_left (show order σ i j from h), center_eq h]; ring
  · rw [ite_eq_right h, ite_eq_right (show ¬order σ i j from h), sum_eq_zero, mul_zero, add_zero]
    exact fun k _ => ite_eq_right fun h1 => h (h1.1.trans h1.2)

/-- The betweenness form as a weighted sum of the cut function (with the transposed weights) of the neighbourhoods. -/
theorem two_mul_directedTournamentCost (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) {T : Fin n → Fin n → Prop}
    (hT : IsTournament T) : 2 * directedTournamentCost c l T =
      ∑ k, l k * (cut (fun i j => c j i) (out T k) + cut (fun i j => c j i) (outClosed T k)) := by
  have h1 : ∀ k, ∑ i, ∑ j, (if T k i ∧ T j k then c j i else 0) = between c T k := by
    intro k
    unfold between
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr and_comm rfl rfl
  have h2 : ∑ i, ∑ j with T i j, c i j * ((l i + l j) / 2) =
      ((∑ k, l k * ∑ i, if T k i then c k i else 0) + ∑ k, l k * ∑ j, if T j k then c j k else 0) / 2 := by
    simp only [mul_sum]
    rw [sum_comm (f := fun k j => l k * if T j k then c j k else 0), ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  unfold directedTournamentCost
  change 2 * (_ + ∑ k, l k * between c T k) = _
  simp only [cut_out hT, cut_outClosed hT, h1, h2, mul_add, sum_add_distrib]
  ring

/-- **KwikSort with the lengths as weights.** For every tournament `T` and all lengths `l ≥ 0` there is a probability
distribution `μ` on the orders such that for **all** weights `c ≥ 0` (which may depend on the direction) the expected cost of
the layout is at most the value for `T`. In all orders that have a positive probability, `i` stands before `j` if `i → j` and
this arc lies on no directed 3-cycle. -/
theorem exists_layout_distribution (hl : ∀ k, 0 ≤ l k) {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      (∀ σ, μ σ ≠ 0 → ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j) ∧
      ∀ c : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ c i j) →
        ∑ σ, μ σ * directedLayoutCost c l σ ≤ directedTournamentCost c l T := by
  obtain ⟨μ, h0, h1, h2, h⟩ := exists_distribution₂ hT hl
  refine ⟨μ, h0, h1, h2, fun c hc => ?_⟩
  have h3 := submodular_cut (c := fun i j => c j i) fun i j _ => hc j i
  have h4 := h _ _ h3 h3
  rw [← two_mul_directedTournamentCost c l hT] at h4
  simp only [← two_mul_directedTournamentCost c l (isTournament_order _)] at h4
  have h5 : ∑ σ, μ σ * (2 * directedTournamentCost c l (order σ)) = 2 * ∑ σ, μ σ * directedLayoutCost c l σ := by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ => by rw [directedLayoutCost_eq]; ring
  rw [h5] at h4
  linarith

/-- For every tournament there is an order that costs at most as much, for weights that depend on the direction. It respects
all arcs on no directed 3-cycle. -/
theorem exists_directed_layout_le (hc : ∀ i j, 0 ≤ c i j) (hl : ∀ k, 0 ≤ l k) {T : Fin n → Fin n → Prop}
    (hT : IsTournament T) : ∃ σ : Equiv.Perm (Fin n), directedLayoutCost c l σ ≤ directedTournamentCost c l T ∧
      ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j := by
  have h1 := submodular_cut (c := fun i j => c j i) fun i j _ => hc j i
  obtain ⟨σ, hσ, hσ'⟩ := exists_order_le_forced hT hl h1 h1
  refine ⟨σ, ?_, hσ'⟩
  rw [← two_mul_directedTournamentCost c l hT, ← two_mul_directedTournamentCost c l (isTournament_order σ)] at hσ
  rw [directedLayoutCost_eq]
  linarith

/-- The optimal order is at least as good as every tournament, for weights that depend on the direction. -/
theorem exists_best_directed_layout (hc : ∀ i j, 0 ≤ c i j) (hl : ∀ k, 0 ≤ l k) : ∃ σ : Equiv.Perm (Fin n),
    ∀ T : Fin n → Fin n → Prop, IsTournament T → directedLayoutCost c l σ ≤ directedTournamentCost c l T := by
  obtain ⟨σ, -, hσ⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin n))) (directedLayoutCost c l) ⟨1, mem_univ 1⟩
  refine ⟨σ, fun T hT => ?_⟩
  obtain ⟨τ, hτ, -⟩ := exists_directed_layout_le hc hl hT
  exact (hσ τ (mem_univ τ)).trans hτ

/-- For symmetric weights the two betweenness forms are equal. -/
theorem directedTournamentCost_of_symm (hs : ∀ i j, c i j = c j i) {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    directedTournamentCost c l T = tournamentCost c l T := by
  have h := sum_pairs (fun i j => if T i j then c i j * ((l i + l j) / 2) else 0) fun i => ite_eq_right (hT.1 i)
  unfold directedTournamentCost tournamentCost
  congr 1
  simp only [sum_filter] at h ⊢
  rw [← h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij]
    have h1 := hT.2 i j (ne_of_lt hij)
    by_cases h2 : T i j
    · rw [ite_eq_left h2, ite_eq_right (h1.mp h2), add_zero]
    · have h3 : T j i := by by_contra h3; exact h2 (h1.mpr h3)
      rw [ite_eq_right h2, ite_eq_left h3, zero_add, hs j i, add_comm (l j)]
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- For symmetric weights the two objective functions are equal. -/
theorem directedLayoutCost_of_symm (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) (σ : Equiv.Perm (Fin n)) :
    directedLayoutCost c l σ = layoutCost c l σ := by
  rw [directedLayoutCost_eq, layoutCost_eq hs hl, directedTournamentCost_of_symm hs (isTournament_order σ)]

end TournamentOrders
