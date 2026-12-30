import Submodular.Directed

/-! # The price of the directed 3-cycles

Let `L` be the sum of the lengths and `σ` an optimal order. Then `L` times the cost of a tournament is at least `L` times the
cost of `σ` plus a term for every directed 3-cycle of the tournament. The term comes from the difference in one step of
KwikSort, and the tournament after this step costs at least as much as `σ`. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace TournamentOrders

open KwikSort

variable {n : ℕ} {c : Fin n → Fin n → ℝ} {l : Fin n → ℝ}

/-! ### The tournament after one step -/

/-- The part of `i` for the pivot `p`: `0` if `i` beats `p`, `1` for `p`, and `2` if `p` beats `i`. -/
def part (T : Fin n → Fin n → Prop) (p i : Fin n) : ℕ := if i = p then 1 else if T i p then 0 else 2

/-- The tournament after one step with the pivot `p`. -/
def pivot (T : Fin n → Fin n → Prop) (p i j : Fin n) : Prop := part T p i < part T p j ∨ part T p i = part T p j ∧ T i j

theorem isTournament_pivot {T : Fin n → Fin n → Prop} (hT : IsTournament T) (p : Fin n) : IsTournament (pivot T p) := by
  refine ⟨fun i h => ?_, fun i j hij => ?_⟩
  · rcases h with h | h
    · exact lt_irrefl _ h
    · exact hT.1 i h.2
  · have h1 := hT.2 i j hij
    unfold pivot
    rcases lt_trichotomy (part T p i) (part T p j) with h | h | h
    · simp [h, not_lt.mpr h.le, h.ne']
    · simp [h, h1]
    · simp [h, not_lt.mpr h.le, h.ne']

theorem part_eq {T : Fin n → Fin n → Prop} (hT : IsTournament T) (p i : Fin n) :
    (i = p ∧ part T p i = 1 ∧ ¬T p i ∧ ¬T i p) ∨ (i ≠ p ∧ T i p ∧ ¬T p i ∧ part T p i = 0) ∨
      (i ≠ p ∧ T p i ∧ ¬T i p ∧ part T p i = 2) := by
  unfold part
  by_cases h : i = p
  · subst h; simp [hT.1 i]
  · have h1 := hT.2 i p h
    by_cases h2 : T i p
    · simp [h, h2, h1.mp h2]
    · have h3 : T p i := by by_contra h3; exact h2 (h1.mpr h3)
      simp [h, h2, h3]

/-- The cost of the tournament after one step. -/
theorem phi_pivot {T : Fin n → Fin n → Prop} (hT : IsTournament T) (w : Fin n → ℝ) (f g : Finset (Fin n) → ℝ)
    (p : Fin n) : phi (pivot T p) w f g univ = psi T w f g univ p := by
  unfold phi psi
  refine sum_congr rfl fun q _ => ?_
  have key : ∀ u, (u ∈ nb (pivot T p) univ q ↔ if q = p then T p u else if T p q then T p u ∧ T q u else T p u ∨ T q u) := by
    intro u
    rw [mem_nb]
    unfold pivot
    rcases part_eq hT p q with h | h | h <;> rcases part_eq hT p u with h' | h' | h'
    · simp [h, h']
    · simp [h, h']
    · obtain ⟨h1, h2, -, -⟩ := h
      rw [h1] at h2
      simp [h1, h2, h']
    · obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨h5, h6, -⟩ := h'
      subst h5
      simp [h1, h2, h3, h4, h6]
    · simp [h, h']
    · simp [h, h']
    · obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨h5, h6, -⟩ := h'
      subst h5
      simp [h1, h2, h3, h4, h6]
    · simp [h, h']
    · simp [h, h']
  by_cases hqp : q = p
  · subst hqp
    rw [ite_eq_left rfl]
    have h1 : nb (pivot T q) univ q = nb T univ q := by
      ext u; rw [key u, ite_eq_left rfl, mem_nb]; simp
    rw [h1]
  · rw [ite_eq_right hqp]
    by_cases h : T p q
    · rw [ite_eq_left h]
      have h1 : nb (pivot T p) univ q = nb T univ p ∩ nb T univ q := by
        ext u; rw [key u, ite_eq_right hqp, ite_eq_left h, mem_inter, mem_nb, mem_nb]; simp
      have h2 : insert q (nb T univ p ∩ nb T univ q) = insert p (nb T univ p) ∩ insert q (nb T univ q) := by
        have h3 : ¬T q p := (hT.2 p q (Ne.symm hqp)).mp h
        ext u; simp only [mem_insert, mem_inter, mem_nb, mem_univ, true_and]
        by_cases h4 : u = p
        · subst h4; simp [Ne.symm hqp, h3]
        · by_cases h5 : u = q
          · subst h5; simp [h]
          · simp [h4, h5]
      rw [h1, h2]
    · rw [ite_eq_right h]
      have h3 : T q p := by by_contra h3; exact h ((hT.2 p q (Ne.symm hqp)).mpr h3)
      have h1 : nb (pivot T p) univ q = nb T univ p ∪ nb T univ q := by
        ext u; rw [key u, ite_eq_right hqp, ite_eq_right h, mem_union, mem_nb, mem_nb]; simp
      have h2 : insert q (nb T univ p ∪ nb T univ q) = insert p (nb T univ p) ∪ insert q (nb T univ q) := by
        ext u; simp only [mem_insert, mem_union, mem_nb, mem_univ, true_and]
        by_cases h4 : u = p
        · subst h4; simp [h3]
        · simp only [h4, false_or]; tauto
      rw [h1, h2]

/-! ### The difference in one step -/

/-- The cut function: the difference between two sets and their union and intersection. -/
theorem cut_defect (hc : ∀ i j, 0 ≤ c i j) {A B : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) (ha' : a ∉ B) :
    cut c (A ∪ B) + cut c (A ∩ B) + ∑ z, (if z ∈ B ∧ z ∉ A then c a z + c z a else 0) ≤ cut c A + cut c B := by
  have h1 : ∑ z, (if z ∈ B ∧ z ∉ A then c a z + c z a else 0) =
      ∑ i, ∑ j, ((if i = a then (if j ∈ B ∧ j ∉ A then c a j else 0) else 0) +
        if j = a then (if i ∈ B ∧ i ∉ A then c i a else 0) else 0) := by
    simp only [sum_add_distrib]
    have h2 : ∀ z, (if z ∈ B ∧ z ∉ A then c a z + c z a else 0) =
        (if z ∈ B ∧ z ∉ A then c a z else 0) + if z ∈ B ∧ z ∉ A then c z a else 0 := by
      intro z; split_ifs <;> simp
    rw [sum_congr rfl fun z _ => h2 z, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_ite_eq' univ a, ite_eq_left (mem_univ a)]
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_ite_eq' univ a, ite_eq_left (mem_univ a)]
  rw [h1]
  unfold cut
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h := hc i j
  by_cases hi : i = a
  · subst hi
    by_cases hj : j = i
    · subst hj; simp [ha, ha']
    · by_cases h3 : j ∈ A <;> by_cases h4 : j ∈ B <;> simp [ha, ha', h3, h4, hj]
  · by_cases hj : j = a
    · subst hj
      by_cases h3 : i ∈ A <;> by_cases h4 : i ∈ B <;> simp [ha, ha', h3, h4, hi]
    · by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> by_cases h3 : j ∈ A <;> by_cases h4 : j ∈ B <;>
        simp [h1, h2, h3, h4, hi, hj, h]

/-- For an arc `p → q`: the elements `z` with `q → z → p` give a lower bound for the difference. -/
theorem defect_ge (hc : ∀ i j, 0 ≤ c i j) {T : Fin n → Fin n → Prop} (hT : IsTournament T) {p q : Fin n} (hpq : T p q) :
    cut c (nb T univ p ∪ nb T univ q) + cut c (nb T univ p ∩ nb T univ q) +
      (cut c (insert p (nb T univ p) ∪ insert q (nb T univ q)) + cut c (insert p (nb T univ p) ∩ insert q (nb T univ q))) +
      ∑ z, (if T q z ∧ T z p then c q z + c z q + (c p z + c z p) else 0) ≤
    cut c (nb T univ p) + cut c (insert p (nb T univ p)) + (cut c (nb T univ q) + cut c (insert q (nb T univ q))) := by
  have hne : p ≠ q := fun h => hT.1 p (by rw [← h] at hpq; exact hpq)
  have hqp : ¬T q p := (hT.2 p q hne).mp hpq
  have h1 : ∀ z, z ≠ p → (¬T p z ↔ T z p) := fun z hz => (hT.2 z p hz).symm
  have h2 := cut_defect hc (A := nb T univ p) (B := nb T univ q) (a := q) (by simp [mem_nb, hpq]) (by simp [mem_nb, hT.1 q])
  have h3 := cut_defect hc (A := insert p (nb T univ p)) (B := insert q (nb T univ q)) (a := p) (mem_insert_self _ _)
    (by simp [mem_nb, hne, hqp])
  have h4 : ∀ z, (z ∈ nb T univ q ∧ z ∉ nb T univ p) ↔ (T q z ∧ T z p) := by
    intro z
    simp only [mem_nb, mem_univ, true_and]
    by_cases hz : z = p
    · subst hz; simp [hqp]
    · rw [h1 z hz]
  have h5 : ∀ z, (z ∈ insert q (nb T univ q) ∧ z ∉ insert p (nb T univ p)) ↔ (T q z ∧ T z p) := by
    intro z
    simp only [mem_insert, mem_nb, mem_univ, true_and]
    by_cases hz : z = p
    · subst hz; simp [hqp, hne]
    · by_cases hz' : z = q
      · subst hz'; simp [hpq, hT.1 z]
      · simp [hz, hz', h1 z hz]
  rw [sum_congr rfl fun z _ => if_congr (h4 z) rfl rfl] at h2
  rw [sum_congr rfl fun z _ => if_congr (h5 z) rfl rfl] at h3
  have h6 : ∑ z, (if T q z ∧ T z p then c q z + c z q + (c p z + c z p) else 0) =
      ∑ z, (if T q z ∧ T z p then c q z + c z q else 0) + ∑ z, if T q z ∧ T z p then c p z + c z p else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun z _ => by split_ifs <;> simp
  rw [h6]
  linarith

/-- The sum over the directed 3-cycles that belongs to the arc `p → q`. -/
def arcPrice (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (T : Fin n → Fin n → Prop) (p q : Fin n) : ℝ :=
  if T p q then l p * l q * ∑ z, (if T q z ∧ T z p then c q z + c z q + (c p z + c z p) else 0) else 0

/-- One step of KwikSort with the prices of the 3-cycles. -/
theorem step_cycles (hc : ∀ i j, 0 ≤ c i j) (hl : ∀ k, 0 ≤ l k) {T : Fin n → Fin n → Prop} (hT : IsTournament T) :
    ∑ p, l p * psi T l (cut c) (cut c) univ p + ∑ p, ∑ q, arcPrice c l T p q ≤
      (∑ k, l k) * phi T l (cut c) (cut c) univ := by
  have h1 := step_aux (T := T) (w := l) (cut c) (cut c) univ
  have h2 := sum_symm univ (arcPrice c l T)
  have h3 : ∑ p, ∑ q, (arcPrice c l T p q + arcPrice c l T q p) ≤
      2 * ((∑ k, l k) * phi T l (cut c) (cut c) univ - ∑ p, l p * psi T l (cut c) (cut c) univ p) := by
    rw [h1]
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    unfold arcPrice
    by_cases hpq : p = q
    · subst hpq
      simp only [hT.1 p, ↓reduceIte]
      exact le_of_eq (by ring)
    · have hqp : q ≠ p := Ne.symm hpq
      have h4 : 0 ≤ l p * l q := mul_nonneg (hl p) (hl q)
      by_cases h : T p q
      · have h' : ¬T q p := (hT.2 p q hpq).mp h
        have h5 := mul_le_mul_of_nonneg_left (defect_ge hc hT h) h4
        simp only [hpq, hqp, h, h', ↓reduceIte]
        rw [union_comm (nb T univ q), union_comm (insert q (nb T univ q))]
        rw [mul_add] at h5
        linarith
      · have h' : T q p := by by_contra h''; exact h ((hT.2 p q hpq).mpr h'')
        have h5 := mul_le_mul_of_nonneg_left (defect_ge hc hT h') h4
        simp only [hpq, hqp, h, h', ↓reduceIte]
        rw [union_comm (nb T univ q), union_comm (insert q (nb T univ q)), mul_add] at h5
        linarith
  linarith

/-- The prices of all arcs, as a sum over the directed 3-cycles. -/
theorem sum_arcPrice (c : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (T : Fin n → Fin n → Prop) : ∑ p, ∑ q, arcPrice c l T p q =
    ∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then (c i j + c j i) * l k * (l i + l j) else 0 := by
  have h1 : ∀ p q, arcPrice c l T p q = ∑ z, ((if T q z ∧ T z p ∧ T p q then (c q z + c z q) * l p * l q else 0) +
      if T z p ∧ T p q ∧ T q z then (c z p + c p z) * l q * l p else 0) := by
    intro p q
    unfold arcPrice
    by_cases h : T p q
    · rw [ite_eq_left h, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases h2 : T q z <;> by_cases h3 : T z p <;> simp only [h, h2, h3, and_self, and_true, and_false, ↓reduceIte] <;> ring
    · rw [ite_eq_right h, sum_eq_zero]
      exact fun z _ => by simp [h]
  have h2 : ∑ p, ∑ q, ∑ z, (if T q z ∧ T z p ∧ T p q then (c q z + c z q) * l p * l q else 0) =
      ∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then (c i j + c j i) * l k * l i else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_comm
  have h3 : ∑ p, ∑ q, ∑ z, (if T z p ∧ T p q ∧ T q z then (c z p + c p z) * l q * l p else 0) =
      ∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then (c i j + c j i) * l k * l j else 0 := by
    rw [sum_congr rfl fun p _ => sum_comm, sum_comm]
  simp only [h1, sum_add_distrib]
  rw [h2, h3]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-! ### The theorems -/

/-- **The price of the directed 3-cycles, for weights that depend on the direction.** The sum on the left is over all ordered
triples `i → j → k → i`, so that every directed 3-cycle appears three times. -/
theorem exists_best_directed_layout_cycles (hc : ∀ i j, 0 ≤ c i j) (hl : ∀ k, 0 ≤ l k) : ∃ σ : Equiv.Perm (Fin n),
    ∀ T : Fin n → Fin n → Prop, IsTournament T → (∑ k, l k) * directedLayoutCost c l σ +
      (∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then (c i j + c j i) * l k * (l i + l j) else 0) / 2 ≤
        (∑ k, l k) * directedTournamentCost c l T := by
  obtain ⟨σ, hσ⟩ := exists_best_directed_layout hc hl
  refine ⟨σ, fun T hT => ?_⟩
  have h1 := step_cycles (c := fun i j => c j i) (fun i j => hc j i) hl hT
  have h2 := sum_arcPrice (fun i j => c j i) l T
  have h3 := two_mul_directedTournamentCost c l hT
  rw [← phi_univ] at h3
  have h4 : (∑ k, l k) * (2 * directedLayoutCost c l σ) ≤
      ∑ p, l p * psi T l (cut fun i j => c j i) (cut fun i j => c j i) univ p := by
    rw [sum_mul]
    refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hl p)
    rw [← phi_pivot hT, phi_univ, ← two_mul_directedTournamentCost c l (isTournament_pivot hT p)]
    linarith [hσ _ (isTournament_pivot hT p)]
  have h5 : ∑ i, ∑ j, ∑ k, (if T i j ∧ T j k ∧ T k i then (c j i + c i j) * l k * (l i + l j) else 0) =
      ∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then (c i j + c j i) * l k * (l i + l j) else 0 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [add_comm (c j i)]
  rw [h2, h5, ← h3] at h1
  linarith

/-- **The price of the directed 3-cycles, for the Single-Row Facility Layout Problem.** The second sum is over all ordered
triples `i → j → k → i`, so that every directed 3-cycle appears three times. -/
theorem exists_best_layout_cycles (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i) (hl : ∀ k, 0 ≤ l k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T → (∑ k, l k) * layoutCost c l σ +
      (∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then c i j * l k * (l i + l j) else 0) ≤
        (∑ k, l k) * tournamentCost c l T := by
  obtain ⟨σ, hσ⟩ := exists_best_directed_layout_cycles hc hl
  refine ⟨σ, fun T hT => ?_⟩
  have h := hσ T hT
  rw [directedLayoutCost_of_symm hs hl, directedTournamentCost_of_symm hs hT] at h
  have h1 : (∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then (c i j + c j i) * l k * (l i + l j) else 0) / 2 =
      ∑ i, ∑ j, ∑ k, if T i j ∧ T j k ∧ T k i then c i j * l k * (l i + l j) else 0 := by
    simp only [sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hs j i]
    split_ifs <;> ring
  rwa [h1] at h

/-! ### Strict inequality -/

theorem strictlySubmodular_cut' (hc : ∀ i j, 0 ≤ c i j) (hp : ∀ i j, i ≠ j → 0 < c i j + c j i) :
    StrictlySubmodular (cut c) := by
  intro A B hAB hBA
  obtain ⟨a, ha, ha'⟩ := not_subset.mp hAB
  obtain ⟨b, hb, hb'⟩ := not_subset.mp hBA
  have h := cut_defect hc ha ha'
  have h1 : 0 < ∑ z, if z ∈ B ∧ z ∉ A then c a z + c z a else 0 := by
    refine sum_pos' (fun z _ => ?_) ⟨b, mem_univ b, ?_⟩
    · split_ifs
      · exact add_nonneg (hc a z) (hc z a)
      · exact le_rfl
    · rw [ite_eq_left ⟨hb, hb'⟩]
      exact hp a b fun h2 => ha' (h2 ▸ hb)
  linarith

/-- **If all lengths are positive and every pair has a positive weight in at least one direction, then every optimal
tournament is transitive**, for weights that depend on the direction. -/
theorem transitive_of_optimal_directed_layout (hc : ∀ i j, 0 ≤ c i j) (hp : ∀ i j, i ≠ j → 0 < c i j + c j i)
    (hl : ∀ k, 0 < l k) {T : Fin n → Fin n → Prop} (hT : IsTournament T) (hopt : ∀ T' : Fin n → Fin n → Prop,
      IsTournament T' → directedTournamentCost c l T ≤ directedTournamentCost c l T') : ∀ i j k, T i j → T j k → T i k := by
  have h1 := strictlySubmodular_cut' (c := fun i j => c j i) (fun i j => hc j i) fun i j hij => by
    rw [add_comm]; exact hp i j hij
  refine transitive_of_optimal hT hl h1 h1.submodular fun T' hT' => ?_
  rw [← two_mul_directedTournamentCost c l hT, ← two_mul_directedTournamentCost c l hT']
  linarith [hopt T' hT']

end TournamentOrders
