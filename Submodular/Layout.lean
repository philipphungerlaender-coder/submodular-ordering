import Submodular.Orders
import Mathlib.Order.Interval.Finset.Fin

/-! # The Single-Row Facility Layout Problem: orders are at least as good as tournaments -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace TournamentOrders

variable {n : ℕ} {c : Fin n → Fin n → ℝ} {l : Fin n → ℝ}

/-! ### The cut function -/

/-- The weight of all pairs with the first element in `S` and the second one outside. -/
def cut (c : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ i, ∑ j, if i ∈ S ∧ j ∉ S then c i j else 0

theorem submodular_cut (hc : ∀ i j, i ≠ j → 0 ≤ c i j) : Submodular (cut c) := by
  intro A B
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [h1, h2]
  have h := hc i j hij
  by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> by_cases h3 : j ∈ A <;> by_cases h4 : j ∈ B <;>
    simp [h1, h2, h3, h4, h]

theorem strictlySubmodular_cut (hc : ∀ i j, i ≠ j → 0 < c i j) : StrictlySubmodular (cut c) := by
  intro A B hAB hBA
  obtain ⟨a, ha, ha'⟩ := not_subset.mp hAB
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hBA
  have hab : a ≠ b := fun h => ha' (h ▸ hb)
  have key : ∀ i j, ((if i ∈ A ∪ B ∧ j ∉ A ∪ B then c i j else 0) + if i ∈ A ∩ B ∧ j ∉ A ∩ B then c i j else 0) ≤
      (if i ∈ A ∧ j ∉ A then c i j else 0) + if i ∈ B ∧ j ∉ B then c i j else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [h1, h2]
    have h := (hc i j hij).le
    by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> by_cases h3 : j ∈ A <;> by_cases h4 : j ∈ B <;>
      simp [h1, h2, h3, h4, h]
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_lt_sum (fun i _ => ?_) ⟨a, mem_univ a, ?_⟩
  · rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ => key i j
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_lt_sum (fun j _ => key a j) ⟨b, mem_univ b, ?_⟩
    simp [ha, ha', hb, hb', hc a b hab]

/-! ### Betweenness -/

/-- The weight of all pairs `i, j` with `i → k → j`. -/
def between (c : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Prop) (k : Fin n) : ℝ :=
  ∑ i, ∑ j, if T i k ∧ T k j then c i j else 0

/-- The cut function for `N⁺(k)`: the pairs `i, j` with `j → k → i` and the pairs `i, k` with `k → i`. -/
theorem cut_out {T : Fin n → Fin n → Prop} (hT : IsTournament T) (c : Fin n → Fin n → ℝ) (k : Fin n) : cut c (out T k) =
    ∑ i, ∑ j, (if T k i ∧ T j k then c i j else 0) + ∑ i, if T k i then c i k else 0 := by
  rw [cut, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h3 : ∀ j, (if i ∈ out T k ∧ j ∉ out T k then c i j else 0) =
      (if T k i ∧ T j k then c i j else 0) + if j = k then (if T k i then c i k else 0) else 0 := by
    intro j
    simp only [out, mem_filter, mem_univ, true_and]
    by_cases hj : j = k
    · subst hj; simp [hT.1 j]
    · have := hT.2 j k hj
      by_cases h4 : T k i <;> by_cases h5 : T k j <;> simp [h4, h5, hj, this]
  rw [sum_congr rfl fun j _ => h3 j, sum_add_distrib, sum_ite_eq' univ k, ite_eq_left (mem_univ k)]

/-- The cut function for `N⁺[k]`: the pairs `i, j` with `j → k → i` and the pairs `k, j` with `j → k`. -/
theorem cut_outClosed {T : Fin n → Fin n → Prop} (hT : IsTournament T) (c : Fin n → Fin n → ℝ) (k : Fin n) :
    cut c (outClosed T k) = ∑ i, ∑ j, (if T k i ∧ T j k then c i j else 0) + ∑ j, if T j k then c k j else 0 := by
  have h4 : ∀ i j, (if i ∈ outClosed T k ∧ j ∉ outClosed T k then c i j else 0) =
      (if T k i ∧ T j k then c i j else 0) + if i = k then (if T j k then c k j else 0) else 0 := by
    intro i j
    simp only [outClosed, out, mem_insert, mem_filter, mem_univ, true_and]
    have h5 : ¬(j = k ∨ T k j) ↔ T j k := by
      by_cases hj : j = k
      · subst hj; simp [hT.1 j]
      · have := hT.2 j k hj; simp [hj, this]
    by_cases hi : i = k
    · subst hi; simp [h5, hT.1 i]
    · simp [h5, hi]
  rw [cut]
  simp only [h4, sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq' univ k, ite_eq_left (mem_univ k)]

theorem cut_out_add {T : Fin n → Fin n → Prop} (hT : IsTournament T) (hs : ∀ i j, c i j = c j i) (k : Fin n) :
    cut c (out T k) + cut c (outClosed T k) = 2 * between c T k + ∑ j, if j = k then 0 else c k j := by
  have h1 : ∑ i, ∑ j, (if T k i ∧ T j k then c i j else 0) = between c T k := by
    unfold between
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i]
    exact if_congr and_comm rfl rfl
  have h4 : ∑ j, (if j = k then 0 else c k j) = ∑ j, (if T k j then c j k else 0) + ∑ j, if T j k then c k j else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · subst hj; simp [hT.1 j]
    · have := hT.2 j k hj
      by_cases h5 : T k j <;> simp [h5, hj, this, hs j k]
  rw [cut_out hT, cut_outClosed hT, h1, h4]; ring

/-- The sum over the pairs `i < j` of a sum over both directions. -/
theorem sum_pairs (G : Fin n → Fin n → ℝ) (h0 : ∀ i, G i i = 0) :
    ∑ i, ∑ j with i < j, (G i j + G j i) = ∑ i, ∑ j, G i j := by
  have h1 : ∑ i, ∑ j with i < j, (G i j + G j i) =
      ∑ i, ∑ j, (if i < j then G i j else 0) + ∑ i, ∑ j, if j < i then G i j else 0 := by
    rw [sum_comm (f := fun i j => if j < i then G i j else 0), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp [h0]
  · simp [h, not_lt.mpr h.le]

/-- The total length of the elements between `i` and `j`. -/
theorem sum_between (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (T : Fin n → Fin n → Prop) :
    ∑ k, l k * between c T k = ∑ i, ∑ j, c i j * ∑ k, if T i k ∧ T k j then l k else 0 := by
  unfold between
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- The betweenness form as a sum over pairs `i < j`. -/
theorem tournamentCost_eq (hs : ∀ i j, c i j = c j i) {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    tournamentCost c l T = ∑ i, ∑ j with i < j, c i j * ((l i + l j) / 2 +
      ((∑ k, if T i k ∧ T k j then l k else 0) + ∑ k, if T j k ∧ T k i then l k else 0)) := by
  have h1 := sum_between c l T
  rw [← sum_pairs _ fun i => ?_] at h1
  · unfold tournamentCost
    change _ + ∑ k, l k * between c T k = _
    rw [h1, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hs j i]; ring
  · refine mul_eq_zero_of_right _ (sum_eq_zero fun k _ => ite_eq_right fun h => ?_)
    by_cases hik : i = k
    · subst hik; exact hT.1 i h.1
    · exact (hT.2 i k hik).mp h.1 h.2

/-! ### Distances -/

/-- The distance of two centers: half of both lengths and everything between. -/
theorem center_eq {σ : Equiv.Perm (Fin n)} {i j : Fin n} (h : σ i < σ j) : center l σ j =
    center l σ i + ((l i + l j) / 2 + ∑ k, if order σ i k ∧ order σ k j then l k else 0) := by
  have h1 : ∀ k, (if σ k < σ j then l k else 0) = (if σ k < σ i then l k else 0) + (if k = i then l i else 0) +
      if order σ i k ∧ order σ k j then l k else 0 := by
    intro k
    unfold order
    rcases lt_trichotomy (σ k) (σ i) with h2 | h2 | h2
    · have h3 : k ≠ i := fun h' => by subst h'; exact lt_irrefl _ h2
      simp [h2, h2.trans h, h3, not_lt.mpr h2.le]
    · have h3 : k = i := σ.injective h2
      subst h3; simp [h]
    · have h3 : k ≠ i := fun h' => by subst h'; exact lt_irrefl _ h2
      simp [h2, h3, not_lt.mpr h2.le]
  unfold center
  rw [sum_filter, sum_filter, sum_congr rfl fun k _ => h1 k, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ i,
    ite_eq_left (mem_univ i)]
  ring

theorem abs_center {σ : Equiv.Perm (Fin n)} (hl : ∀ k, 0 ≤ l k) {i j : Fin n} (hij : i ≠ j) :
    |center l σ i - center l σ j| = (l i + l j) / 2 +
      ((∑ k, if order σ i k ∧ order σ k j then l k else 0) + ∑ k, if order σ j k ∧ order σ k i then l k else 0) := by
  have key : ∀ i j, σ i < σ j → |center l σ i - center l σ j| = (l i + l j) / 2 +
      ((∑ k, if order σ i k ∧ order σ k j then l k else 0) + ∑ k, if order σ j k ∧ order σ k i then l k else 0) := by
    intro i j h
    have h1 : ∑ k, (if order σ j k ∧ order σ k i then l k else 0) = 0 :=
      sum_eq_zero fun k _ => ite_eq_right fun h2 => absurd ((h2.1.trans h2.2).trans h) (lt_irrefl _)
    have h2 : 0 ≤ ∑ k, if order σ i k ∧ order σ k j then l k else 0 :=
      sum_nonneg fun k _ => by split_ifs; exacts [hl k, le_rfl]
    rw [h1, add_zero, center_eq h, sub_add_cancel_left, abs_neg, abs_of_nonneg]
    linarith [hl i, hl j]
  rcases lt_or_gt_of_ne fun h => hij (σ.injective h) with h | h
  · exact key i j h
  · rw [abs_sub_comm, key j i h]; ring

/-! ### The theorems -/

/-- **The betweenness form of the objective function**: for an order, `tournamentCost` is the objective function of the
Single-Row Facility Layout Problem. -/
theorem layoutCost_eq (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) (σ : Equiv.Perm (Fin n)) :
    layoutCost c l σ = tournamentCost c l (order σ) := by
  rw [tournamentCost_eq hs (isTournament_order σ), layoutCost]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [abs_center hl (ne_of_lt (mem_filter.mp hj).2)]

theorem tournamentCost_le_iff (hs : ∀ i j, c i j = c j i) {T T' : Fin n → Fin n → Prop} (hT : IsTournament T)
    (hT' : IsTournament T') : 2 * (tournamentCost c l T' - tournamentCost c l T) =
      ∑ v, l v * (cut c (out T' v) + cut c (outClosed T' v)) - ∑ v, l v * (cut c (out T v) + cut c (outClosed T v)) := by
  simp only [cut_out_add hT hs, cut_out_add hT' hs, mul_add, sum_add_distrib]
  unfold tournamentCost
  change 2 * (_ + ∑ k, l k * between c T' k - (_ + ∑ k, l k * between c T k)) = _
  have h : ∀ T : Fin n → Fin n → Prop, ∑ k, l k * (2 * between c T k) = 2 * ∑ k, l k * between c T k := by
    intro T
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h, h]; ring

/-- **For the Single-Row Facility Layout Problem, tournaments are not better than orders**: for every tournament `T` there is
an order whose layout costs at most the value of the betweenness form for `T`. So the 3-cycle conditions can be left out. -/
theorem exists_layout_le (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k)
    {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    ∃ σ : Equiv.Perm (Fin n), layoutCost c l σ ≤ tournamentCost c l T := by
  have h1 := submodular_cut (c := c) fun i j _ => hc i j
  obtain ⟨σ, hσ⟩ := exists_order_le hT hl h1 h1
  refine ⟨σ, ?_⟩
  have h2 := tournamentCost_le_iff (l := l) hs hT (isTournament_order σ)
  rw [layoutCost_eq hs hl]
  linarith

/-- The optimal order is at least as good as every tournament. -/
theorem exists_best_layout (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T → layoutCost c l σ ≤ tournamentCost c l T := by
  obtain ⟨σ, -, hσ⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin n))) (layoutCost c l) ⟨1, mem_univ 1⟩
  refine ⟨σ, fun T hT => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_layout_le hc hs hl hT
  exact (hσ τ (mem_univ τ)).trans hτ

/-- If all weights and all lengths are positive, then every tournament with a cycle costs more than some layout. -/
theorem exists_layout_lt (hc : ∀ i j, i ≠ j → 0 < c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 < l k)
    {T : Fin n → Fin n → Prop} (hT : IsTournament T) (hne : ¬∀ i j k, T i j → T j k → T i k) :
    ∃ σ : Equiv.Perm (Fin n), layoutCost c l σ < tournamentCost c l T := by
  have h1 := strictlySubmodular_cut hc
  obtain ⟨σ, hσ⟩ := exists_order_lt hT hl h1 h1.submodular hne
  refine ⟨σ, ?_⟩
  have h2 := tournamentCost_le_iff (l := l) hs hT (isTournament_order σ)
  rw [layoutCost_eq hs fun k => (hl k).le]
  linarith

/-- **If all weights and all lengths are positive, then every optimal tournament is transitive.** -/
theorem transitive_of_optimal_layout (hc : ∀ i j, i ≠ j → 0 < c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 < l k)
    {T : Fin n → Fin n → Prop} (hT : IsTournament T)
    (hopt : ∀ T' : Fin n → Fin n → Prop, IsTournament T' → tournamentCost c l T ≤ tournamentCost c l T') :
    ∀ i j k, T i j → T j k → T i k := by
  by_contra h
  obtain ⟨σ, hσ⟩ := exists_layout_lt hc hs hl hT h
  rw [layoutCost_eq hs fun k => (hl k).le] at hσ
  exact absurd (hopt _ (isTournament_order σ)) (not_le.mpr hσ)

/-! ### Variables with the values `1` and `-1` -/

theorem signCost_eq (hs : ∀ i j, c i j = c j i) {y : Fin n → Fin n → ℝ} (hy : ∀ i j, i ≠ j → y i j = 1 ∨ y i j = -1)
    (hy' : ∀ i j, y j i = -y i j) : IsTournament (fun i j => i ≠ j ∧ y i j = 1) ∧
      tournamentCost c l (fun i j => i ≠ j ∧ y i j = 1) = signCost c l y := by
  have hT : IsTournament (fun i j => i ≠ j ∧ y i j = 1) := by
    refine ⟨fun i h => h.1 rfl, fun i j hij => ?_⟩
    have h1 := hy' i j
    rcases hy i j hij with h | h
    · simp only [hij, hij.symm, h, h1, ne_eq, not_false_iff, true_and, true_iff]; norm_num
    · simp only [hij, hij.symm, h, h1, ne_eq, not_false_iff, true_and, neg_neg, not_true, iff_false]; norm_num
  refine ⟨hT, ?_⟩
  rw [tournamentCost_eq hs hT, signCost]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hij := ne_of_lt (mem_filter.mp hj).2
  congr 2
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hki : k = i
  · subst hki; simp
  by_cases hkj : k = j
  · subst hkj; simp
  have h1 := hy' i k
  have h2 := hy' k j
  rcases hy i k (Ne.symm hki) with h3 | h3 <;> rcases hy k j hkj with h4 | h4 <;>
    simp only [hki, hkj, Ne.symm hki, Ne.symm hkj, h1, h2, h3, h4, ne_eq, not_false_iff, true_and, and_self, ite_true] <;>
      norm_num

/-- **The Single-Row Facility Layout Problem is an unconstrained quadratic problem in `1, -1` variables**, one for every
pair: the variables of an order give its objective value, and for every choice of the variables there is an order that is at
least as good. -/
theorem layout_sign (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) :
    (∀ σ : Equiv.Perm (Fin n), layoutCost c l σ = signCost c l fun i j => if i = j then 0 else if σ i < σ j then 1 else -1) ∧
      ∀ y : Fin n → Fin n → ℝ, (∀ i j, i ≠ j → y i j = 1 ∨ y i j = -1) → (∀ i j, y j i = -y i j) →
        ∃ σ : Equiv.Perm (Fin n), layoutCost c l σ ≤ signCost c l y := by
  constructor
  · intro σ
    set y : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else if σ i < σ j then 1 else -1 with hy
    have h1 : ∀ i j, i ≠ j → y i j = 1 ∨ y i j = -1 := by
      intro i j hij
      simp only [hy, hij, ↓reduceIte]
      split_ifs <;> simp
    have h2 : ∀ i j, y j i = -y i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [hy]
      · have h3 : σ i ≠ σ j := fun h => hij (σ.injective h)
        rcases lt_or_gt_of_ne h3 with h | h
        · simp [hy, hij, Ne.symm hij, h, not_lt.mpr h.le]
        · simp [hy, hij, Ne.symm hij, h, not_lt.mpr h.le]
    obtain ⟨-, h3⟩ := signCost_eq (l := l) hs h1 h2
    rw [layoutCost_eq hs hl, ← h3]
    congr 1
    funext i j
    refine propext ⟨fun h => ⟨fun h' => ?_, ?_⟩, fun h => ?_⟩
    · subst h'; exact lt_irrefl _ h
    · have hij : i ≠ j := fun h' => by subst h'; exact lt_irrefl _ h
      have h4 : σ i < σ j := h
      simp [hy, hij, h4]
    · obtain ⟨hij, h4⟩ := h
      by_contra h5
      have h6 : ¬σ i < σ j := h5
      simp only [hy, hij, h6, ↓reduceIte] at h4
      norm_num at h4
  · intro y h1 h2
    obtain ⟨hT, h3⟩ := signCost_eq (l := l) hs h1 h2
    obtain ⟨σ, hσ⟩ := exists_layout_le hc hs hl hT
    exact ⟨σ, hσ.trans h3.le⟩

/-! ### Minimum Linear Arrangement -/

/-- For equal lengths `1` the objective function is the one of the Minimum Linear Arrangement Problem. -/
theorem layoutCost_one (c : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : layoutCost c (fun _ => 1) σ =
    ∑ i, ∑ j with i < j, c i j * |((σ i : ℕ) : ℝ) - ((σ j : ℕ) : ℝ)| := by
  have h : ∀ i, center (fun _ => 1) σ i = ((σ i : ℕ) : ℝ) + 1 / 2 := by
    intro i
    unfold center
    rw [sum_const, nsmul_eq_mul, mul_one]
    congr 2
    have h1 : ({k | σ k < σ i} : Finset (Fin n)) = (Iio (σ i)).map σ.symm.toEmbedding := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, mem_Iio, Equiv.symm_symm]
    rw [h1, card_map, Fin.card_Iio]
  unfold layoutCost
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h, h, add_sub_add_right_eq_sub]

end TournamentOrders
