import Submodular.KwikSort
import Mathlib.Data.List.NodupEquivFin

/-! # The theorems for orders given by permutations -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace TournamentOrders

open KwikSort

theorem lcost_eq {E : Type} [DecidableEq E] (w : E → ℝ) (f g : Finset E → ℝ) : ∀ l : List E, l.Nodup →
    lcost w f g l = phi (fun v u => l.idxOf v < l.idxOf u) w f g l.toFinset
  | [], _ => by simp [lcost, phi]
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    have h1 : ∀ v ∈ l, List.idxOf v (a :: l) = List.idxOf v l + 1 := fun v hv =>
      List.idxOf_cons_ne l fun h' => ha (h' ▸ hv)
    have h2 : nb (fun v u => (a :: l).idxOf v < (a :: l).idxOf u) (a :: l).toFinset a = l.toFinset := by
      ext u
      rw [mem_nb, List.idxOf_cons_self, List.toFinset_cons, mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨h3 | h3, h4⟩
        · rw [h3, List.idxOf_cons_self] at h4; exact absurd h4 (lt_irrefl _)
        · exact h3
      · intro h3
        exact ⟨Or.inr h3, by rw [h1 u h3]; exact Nat.succ_pos _⟩
    have h3 : ∀ v ∈ l, nb (fun v u => (a :: l).idxOf v < (a :: l).idxOf u) (a :: l).toFinset v =
        nb (fun v u => l.idxOf v < l.idxOf u) l.toFinset v := by
      intro v hv
      ext u
      rw [mem_nb, mem_nb, h1 v hv, List.toFinset_cons, mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨h3 | h3, h4⟩
        · rw [h3, List.idxOf_cons_self] at h4; exact absurd h4 (Nat.not_lt_zero _)
        · rw [h1 u h3] at h4; exact ⟨h3, Nat.lt_of_succ_lt_succ h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨Or.inr h3, by rw [h1 u h3]; exact Nat.succ_lt_succ h4⟩
    have h4 : ∀ F : E → ℝ, ∑ v ∈ (a :: l).toFinset, F v = F a + ∑ v ∈ l.toFinset, F v := by
      intro F
      rw [List.toFinset_cons, sum_insert (by rwa [List.mem_toFinset])]
    rw [lcost, lcost_eq w f g l hl, phi, phi, h4, h2]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    rw [h3 v (List.mem_toFinset.mp hv)]

variable {n : ℕ}

/-- The cost of a tournament with weights `w` for two set functions, one for `N⁺(v)` and one for `N⁺[v]`. -/
theorem phi_univ (T : Fin n → Fin n → Prop) (w : Fin n → ℝ) (f g : Finset (Fin n) → ℝ) :
    phi T w f g univ = ∑ v, w v * (f (out T v) + g (outClosed T v)) := rfl

/-- The permutation that belongs to a list. -/
theorem exists_perm {l : List (Fin n)} (hl : l.Nodup ∧ l.toFinset = univ) : ∃ σ : Equiv.Perm (Fin n),
    (∀ (w : Fin n → ℝ) (f g : Finset (Fin n) → ℝ),
      ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) = lcost w f g l) ∧
      ∀ R : Fin n → Fin n → Prop, (l.Pairwise fun x y => ¬R y x) → ∀ i j, i ≠ j → R i j → σ i < σ j := by
  have hmem : ∀ v, v ∈ l := fun v => List.mem_toFinset.mp (hl.2 ▸ mem_univ v)
  have hlen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hl.1, hl.2, card_univ, Fintype.card_fin]
  let σ : Equiv.Perm (Fin n) := (hl.1.getEquivOfForallMemList l hmem).symm.trans (finCongr hlen)
  have hσ : ∀ v, ((σ v : Fin n) : ℕ) = l.idxOf v := fun v => rfl
  refine ⟨σ, fun w f g => ?_, fun R hR i j hij h => ?_⟩
  · have h1 : order σ = fun v u => l.idxOf v < l.idxOf u := by
      funext v u
      rw [order, Fin.lt_def, hσ, hσ]
    rw [lcost_eq w f g l hl.1, hl.2, ← phi_univ, h1]
  · refine lt_of_not_ge fun h1 => ?_
    have h2 : l.idxOf j < l.idxOf i := by
      rw [← hσ, ← hσ, ← Fin.lt_def]
      exact lt_of_le_of_ne h1 fun h' => hij (σ.injective h').symm
    have h3 := List.pairwise_iff_getElem.mp hR _ _ (List.idxOf_lt_length_iff.mpr (hmem j))
      (List.idxOf_lt_length_iff.mpr (hmem i)) h2
    rw [List.getElem_idxOf, List.getElem_idxOf] at h3
    exact h3 h

/-! ### The main theorem -/

theorem StrictlySubmodular.submodular {E : Type} [DecidableEq E] {f : Finset E → ℝ} (hf : StrictlySubmodular f) :
    Submodular f := by
  intro A B
  by_cases h1 : A ⊆ B
  · rw [union_eq_right.mpr h1, inter_eq_left.mpr h1, add_comm]
  · by_cases h2 : B ⊆ A
    · rw [union_eq_left.mpr h2, inter_eq_right.mpr h2]
    · exact (hf A B h1 h2).le

theorem submodular_zero {E : Type} [DecidableEq E] : Submodular fun _ : Finset E => (0 : ℝ) := fun _ _ => by simp

/-- **Main theorem, for two functions.** -/
theorem exists_distribution₂ {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      (∀ σ, μ σ ≠ 0 → ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j) ∧
      ∀ f g : Finset (Fin n) → ℝ, Submodular f → Submodular g →
        ∑ σ, μ σ * ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) ≤
          ∑ v, w v * (f (out T v) + g (outClosed T v)) := by
  obtain ⟨ι, _, c, l, hc, h1, hl, h⟩ := exists_dist hT.1 hT.2 hw univ
  choose σ hσ hσ' using fun i => exists_perm (hl i).1
  have key : ∀ X : Equiv.Perm (Fin n) → ℝ, ∑ τ, (∑ i, if σ i = τ then c i else 0) * X τ = ∑ i, c i * X (σ i) := by
    intro X
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq univ (σ i), ite_eq_left (mem_univ _)]
  refine ⟨fun τ => ∑ i, if σ i = τ then c i else 0, fun τ => sum_nonneg fun i _ => ?_, ?_, fun τ hτ a b hab h2 => ?_,
    fun f g hf hg => ?_⟩
  · split_ifs
    · exact hc i
    · exact le_rfl
  · have h2 := key fun _ => 1
    simp only [mul_one] at h2
    rw [h2, h1]
  · obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hτ
    have h3 : σ i = τ := by by_contra h4; exact hi (ite_eq_right h4)
    rw [← h3]
    exact hσ' i (Forced T univ) (hl i).2 a b (fun h4 => hT.1 a (by rw [← h4] at hab; exact hab)) ⟨hab, fun k _ => h2 k⟩
  · rw [key, sum_congr rfl fun i _ => by rw [hσ i w f g], ← phi_univ]
    exact h f g hf hg

/-- **`exists_distribution` with prescribed pairs.** In all orders that have a positive probability, `i` stands before `j` if
`i → j` and this arc lies on no directed 3-cycle, that is, there is no `k` with `j → k → i`. -/
theorem exists_distribution_forced {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      (∀ σ, μ σ ≠ 0 → ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j) ∧
      ∀ f : Finset (Fin n) → ℝ, Submodular f →
        ∑ σ, μ σ * ∑ v, w v * f (out (order σ) v) ≤ ∑ v, w v * f (out T v) ∧
        ∑ σ, μ σ * ∑ v, w v * f (outClosed (order σ) v) ≤ ∑ v, w v * f (outClosed T v) := by
  obtain ⟨μ, h0, h1, h2, h⟩ := exists_distribution₂ hT hw
  refine ⟨μ, h0, h1, h2, fun f hf => ⟨?_, ?_⟩⟩
  · simpa using h f (fun _ => 0) hf submodular_zero
  · simpa using h (fun _ => 0) f submodular_zero hf

/-- **Tournaments and orders with submodular costs (KwikSort with weights).** For every tournament `T` and all weights
`w ≥ 0` there is a probability distribution `μ` on the orders such that for **every** submodular function `f` the expected
value of `∑ v, w v * f (N⁺(v))` for the random order is at most the value for `T`, and the same holds with the closed
neighbourhoods `N⁺[v]`. The distribution depends on `T` and `w` only, not on `f`. -/
theorem exists_distribution {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧ ∀ f : Finset (Fin n) → ℝ, Submodular f →
      ∑ σ, μ σ * ∑ v, w v * f (out (order σ) v) ≤ ∑ v, w v * f (out T v) ∧
      ∑ σ, μ σ * ∑ v, w v * f (outClosed (order σ) v) ≤ ∑ v, w v * f (outClosed T v) := by
  obtain ⟨μ, h0, h1, -, h⟩ := exists_distribution_forced hT hw
  exact ⟨μ, h0, h1, h⟩

/-- **An order that is at least as good as the tournament and respects all arcs on no directed 3-cycle**: if `i → j` and there
is no `k` with `j → k → i`, then `i` stands before `j`. -/
theorem exists_order_le_forced {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v)
    {f g : Finset (Fin n) → ℝ} (hf : Submodular f) (hg : Submodular g) : ∃ σ : Equiv.Perm (Fin n),
      ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) ≤ ∑ v, w v * (f (out T v) + g (outClosed T v)) ∧
        ∀ i j, T i j → (∀ k, ¬(T j k ∧ T k i)) → σ i < σ j := by
  obtain ⟨μ, h0, h1, h2, h⟩ := exists_distribution₂ hT hw
  obtain ⟨σ, hσ, hσ'⟩ := exists_le_of_average' h0 h1 (h f g hf hg)
  exact ⟨σ, hσ, h2 σ hσ'⟩

/-- **An order is at least as good as the tournament**, for two submodular functions at the same time, one for `N⁺(v)` and one
for `N⁺[v]`. -/
theorem exists_order_le {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v)
    {f g : Finset (Fin n) → ℝ} (hf : Submodular f) (hg : Submodular g) : ∃ σ : Equiv.Perm (Fin n),
      ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) ≤ ∑ v, w v * (f (out T v) + g (outClosed T v)) := by
  obtain ⟨σ, hσ, -⟩ := exists_order_le_forced hT hw hf hg
  exact ⟨σ, hσ⟩

theorem isTournament_order (σ : Equiv.Perm (Fin n)) : IsTournament (order σ) := by
  refine ⟨fun i => lt_irrefl _, fun i j hij => ?_⟩
  have h : σ i ≠ σ j := fun h' => hij (σ.injective h')
  exact ⟨fun h1 => lt_asymm h1, fun h1 => lt_of_le_of_ne (not_lt.mp h1) h⟩

/-- **The minimum over all tournaments is attained by an order.** -/
theorem exists_best_order {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) {f g : Finset (Fin n) → ℝ} (hf : Submodular f)
    (hg : Submodular g) : ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T →
      ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) ≤ ∑ v, w v * (f (out T v) + g (outClosed T v)) := by
  obtain ⟨σ, -, hσ⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v))) ⟨1, mem_univ 1⟩
  refine ⟨σ, fun T hT => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_order_le hT hw hf hg
  exact (hσ τ (mem_univ τ)).trans hτ

/-! ### Strict inequality -/

/-- If `f` is strictly submodular and all weights are positive, then every tournament that is not transitive costs more than
some order. -/
theorem exists_order_lt {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 < w v)
    {f g : Finset (Fin n) → ℝ} (hf : StrictlySubmodular f) (hg : Submodular g) (hne : ¬∀ i j k, T i j → T j k → T i k) :
    ∃ σ : Equiv.Perm (Fin n), ∑ v, w v * (f (out (order σ) v) + g (outClosed (order σ) v)) <
      ∑ v, w v * (f (out T v) + g (outClosed T v)) := by
  push Not at hne
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hne
  have hbca : b ≠ a := fun h => hT.1 a (by rw [h] at hab; exact hab)
  have hca : a ≠ c := fun h => (hT.2 a b (Ne.symm hbca)).mp hab (by rw [h]; exact hbc)
  obtain ⟨l, hl, h⟩ := exists_list_lt hT.1 hT.2 hw hf.submodular hf hg (S := univ) (mem_univ a) (mem_univ b) hab
    (fun h => hT.1 b (mem_nb.mp (h (mem_nb.mpr ⟨mem_univ b, hab⟩))).2)
    (fun h => hac (mem_nb.mp (h (mem_nb.mpr ⟨mem_univ c, hbc⟩))).2)
  obtain ⟨σ, hσ, -⟩ := exists_perm hl
  exact ⟨σ, by rw [hσ, ← phi_univ]; exact h⟩

/-- **If `f` is strictly submodular and all weights are positive, then every optimal tournament is transitive.** -/
theorem transitive_of_optimal {T : Fin n → Fin n → Prop} (hT : IsTournament T) {w : Fin n → ℝ} (hw : ∀ v, 0 < w v)
    {f g : Finset (Fin n) → ℝ} (hf : StrictlySubmodular f) (hg : Submodular g)
    (hopt : ∀ T' : Fin n → Fin n → Prop, IsTournament T' →
      ∑ v, w v * (f (out T v) + g (outClosed T v)) ≤ ∑ v, w v * (f (out T' v) + g (outClosed T' v))) :
    ∀ i j k, T i j → T j k → T i k := by
  by_contra h
  obtain ⟨σ, hσ⟩ := exists_order_lt hT hw hf hg h
  exact absurd (hopt _ (isTournament_order σ)) (not_le.mpr hσ)

end TournamentOrders
