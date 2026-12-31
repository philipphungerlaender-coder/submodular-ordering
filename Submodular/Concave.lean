import Submodular.Orders
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Concave functions of submodular costs

For one submodular function `f` the objective may be a concave and nondecreasing function of the numbers `f (N⁺(v))` and `f (N⁺[v])`, for example
the sum of the numbers `min r (f (N⁺(v)))`. Then an order is still at least as good as the tournament. The proof uses one step of KwikSort with two
weights for every element, one for `N⁺(v)` and one for `N⁺[v]`, and then a separating hyperplane. The last theorem is a similar result for several
costs with the same weights. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset
open scoped Classical BigOperators

namespace TournamentOrders

namespace KwikSort

variable {E : Type} [DecidableEq E] {T : E → E → Prop} {a c : E → ℝ}

/-- The cost of an element for the two weights. -/
def row (T : E → E → Prop) (a c : E → ℝ) (f : Finset E → ℝ) (S : Finset E) (v : E) : ℝ := a v * f (nb T S v) + c v * f (insert v (nb T S v))

/-- The cost of an element `q` after one step with the pivot `p`. -/
def rowPivot (T : E → E → Prop) (a c : E → ℝ) (f : Finset E → ℝ) (S : Finset E) (p q : E) : ℝ :=
  if q = p then row T a c f S p
  else if T p q then a q * f (nb T S p ∩ nb T S q) + c q * f (insert p (nb T S p) ∩ insert q (nb T S q))
  else a q * f (nb T S p ∪ nb T S q) + c q * f (insert p (nb T S p) ∪ insert q (nb T S q))

theorem phi_two (f : Finset E → ℝ) (S : Finset E) :
    phi T a f (fun _ => 0) S + phi T c (fun _ => 0) f S = ∑ v ∈ S, row T a c f S v := by
  rw [phi, phi, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by rw [row]; ring

theorem psi_two (f : Finset E → ℝ) (S : Finset E) (p : E) :
    psi T a f (fun _ => 0) S p + psi T c (fun _ => 0) f S p = ∑ q ∈ S, rowPivot T a c f S p q := by
  rw [psi, psi, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [rowPivot, row]
  split_ifs <;> ring

/-- The two terms of one step for the ends of an arc `p → q`. -/
theorem pair_nonneg (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (ha : ∀ v, 0 ≤ a v) (hc : ∀ v, 0 ≤ c v) {f : Finset E → ℝ}
    (hf : Submodular f) {S : Finset E} {p q : E} (hq : q ∈ S) (h : T p q) :
    (a p + c p) * rowPivot T a c f S p q + (a q + c q) * rowPivot T a c f S q p ≤
      (a p + c p) * row T a c f S q + (a q + c q) * row T a c f S p := by
  have hpq : p ≠ q := fun h' => hT0 p (by rw [← h'] at h; exact h)
  have h' : ¬T q p := (hT p q hpq).mp h
  have hqN : q ∈ nb T S p := mem_nb.mpr ⟨hq, h⟩
  have hpN : p ∉ nb T S q := fun h1 => h' (mem_nb.mp h1).2
  have e1 : insert p (nb T S p) ∩ nb T S q = nb T S p ∩ nb T S q := by rw [insert_inter_of_notMem hpN]
  have e2 : nb T S p ∩ insert q (nb T S q) = insert p (nb T S p) ∩ insert q (nb T S q) := by
    rw [insert_inter_of_notMem]
    rw [mem_insert]; exact fun h1 => h1.elim hpq hpN
  have e3 : nb T S p ∪ insert q (nb T S q) = nb T S p ∪ nb T S q := by
    rw [union_insert, insert_eq_of_mem (mem_union_left _ hqN)]
  have e4 : insert p (nb T S p) ∪ nb T S q = insert p (nb T S p) ∪ insert q (nb T S q) := by
    rw [union_insert, insert_eq_of_mem (mem_union_left _ (mem_insert_of_mem hqN))]
  have h1 := mul_nonneg (mul_nonneg (ha p) (ha q)) (sub_nonneg.mpr (hf (nb T S p) (nb T S q)))
  have h2 := mul_nonneg (mul_nonneg (ha p) (hc q)) (sub_nonneg.mpr (hf (nb T S p) (insert q (nb T S q))))
  have h3 := mul_nonneg (mul_nonneg (hc p) (ha q)) (sub_nonneg.mpr (hf (insert p (nb T S p)) (nb T S q)))
  have h4 := mul_nonneg (mul_nonneg (hc p) (hc q)) (sub_nonneg.mpr (hf (insert p (nb T S p)) (insert q (nb T S q))))
  rw [e2, e3] at h2
  rw [e1, e4] at h3
  simp only [rowPivot, row, hpq, hpq.symm, h, h', ↓reduceIte]
  rw [union_comm (nb T S q), union_comm (insert q (nb T S q))]
  nlinarith

/-- **One step with two weights does not increase the expected cost.** -/
theorem step_two (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (ha : ∀ v, 0 ≤ a v) (hc : ∀ v, 0 ≤ c v) {f : Finset E → ℝ}
    (hf : Submodular f) (S : Finset E) :
    ∑ p ∈ S, (a p + c p) * ∑ q ∈ S, rowPivot T a c f S p q ≤ (∑ v ∈ S, (a v + c v)) * ∑ v ∈ S, row T a c f S v := by
  have h1 := sum_symm S fun p q => (a p + c p) * rowPivot T a c f S p q
  have h2 := sum_symm S fun p q => (a p + c p) * row T a c f S q
  have h3 : ∑ p ∈ S, ∑ q ∈ S, ((a p + c p) * rowPivot T a c f S p q + (a q + c q) * rowPivot T a c f S q p) ≤
      ∑ p ∈ S, ∑ q ∈ S, ((a p + c p) * row T a c f S q + (a q + c q) * row T a c f S p) := by
    refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
    by_cases hpq : p = q
    · subst hpq
      simp only [rowPivot, ↓reduceIte, le_refl]
    · by_cases h : T p q
      · exact pair_nonneg hT0 hT ha hc hf hq h
      · have h' : T q p := by by_contra h''; exact h ((hT p q hpq).mpr h'')
        have h4 := pair_nonneg hT0 hT ha hc hf hp h'
        linarith
  rw [h1, h2] at h3
  have h4 : (∑ v ∈ S, (a v + c v)) * ∑ v ∈ S, row T a c f S v = ∑ p ∈ S, ∑ q ∈ S, (a p + c p) * row T a c f S q := by
    rw [sum_mul]
    exact sum_congr rfl fun p _ => mul_sum _ _ _
  rw [h4, sum_congr rfl fun p _ => mul_sum S (fun q => rowPivot T a c f S p q) (a p + c p)]
  linarith

/-- One order that costs at most as much as the tournament, for two weights. -/
theorem exists_list_two (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (ha : ∀ v, 0 ≤ a v) (hc : ∀ v, 0 ≤ c v) (S : Finset E) :
    ∀ f : Finset E → ℝ, Submodular f → ∃ l : List E, (l.Nodup ∧ l.toFinset = S) ∧
      lcost a f (fun _ => 0) l + lcost c (fun _ => 0) f l ≤ phi T a f (fun _ => 0) S + phi T c (fun _ => 0) f S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro f hf
    by_cases hW : ∀ v ∈ S, a v + c v = 0
    · have ha0 : ∀ v ∈ S, a v = 0 := fun v hv => le_antisymm (by linarith [hW v hv, hc v]) (ha v)
      have hc0 : ∀ v ∈ S, c v = 0 := fun v hv => le_antisymm (by linarith [hW v hv, ha v]) (hc v)
      refine ⟨S.toList, ⟨S.nodup_toList, S.toList_toFinset⟩, le_of_eq ?_⟩
      rw [lcost_zero _ _ _ fun v hv => ha0 v (mem_toList.mp hv), lcost_zero _ _ _ fun v hv => hc0 v (mem_toList.mp hv), phi_two, add_zero]
      exact (sum_eq_zero fun v hv => by rw [row, ha0 v hv, hc0 v hv]; ring).symm
    · push Not at hW
      obtain ⟨v₀, hv₀, h0⟩ := hW
      have hw : ∀ v, 0 ≤ a v + c v := fun v => add_nonneg (ha v) (hc v)
      -- a pivot that does not increase the cost
      obtain ⟨p, hp, h1⟩ : ∃ p ∈ S, ∑ q ∈ S, rowPivot T a c f S p q ≤ ∑ v ∈ S, row T a c f S v := by
        by_contra h2
        push Not at h2
        have h3 := step_two hT0 hT ha hc hf S
        rw [sum_mul] at h3
        refine absurd h3 (not_le.mpr (sum_lt_sum (fun p hp => mul_le_mul_of_nonneg_left (h2 p hp).le (hw p)) ⟨v₀, hv₀, ?_⟩))
        exact mul_lt_mul_of_pos_left (h2 v₀ hv₀) (lt_of_le_of_ne (hw v₀) (Ne.symm h0))
      rw [← psi_two, ← phi_two, psi_eq hT0 hT f _ hp, psi_eq hT0 hT _ f hp] at h1
      obtain ⟨l₁, hl₁, h6⟩ := ih _ (pre_ssubset (T := T) hp) _ (Submodular.shift hf (insert p (nb T S p)))
      obtain ⟨l₂, hl₂, h7⟩ := ih _ (nb_ssubset hT0 hp) f hf
      have h8 := join (w := a) hT0 hT hp hl₁ hl₂
      have h9 := join (w := c) hT0 hT hp hl₁ hl₂
      refine ⟨_, h8.1, ?_⟩
      rw [h8.2, h9.2]
      linarith

end KwikSort

open KwikSort

variable {n : ℕ}

/-- **An order is at least as good as the tournament, for one submodular function and two weights for every element**, one for `N⁺(v)` and
one for `N⁺[v]`. -/
theorem exists_order_two_weights {T : Fin n → Fin n → Prop} (hT : IsTournament T) {a c : Fin n → ℝ} (ha : ∀ v, 0 ≤ a v) (hc : ∀ v, 0 ≤ c v)
    {f : Finset (Fin n) → ℝ} (hf : Submodular f) : ∃ σ : Equiv.Perm (Fin n),
      ∑ v, (a v * f (out (order σ) v) + c v * f (outClosed (order σ) v)) ≤ ∑ v, (a v * f (out T v) + c v * f (outClosed T v)) := by
  obtain ⟨l, hl, h⟩ := exists_list_two hT.1 hT.2 ha hc univ f hf
  obtain ⟨σ, hσ, -⟩ := exists_perm hl
  refine ⟨σ, ?_⟩
  rw [← hσ, ← hσ, phi_univ, phi_univ, ← sum_add_distrib, ← sum_add_distrib] at h
  simpa only [add_zero, zero_add] using h

/-- The `2n` numbers `f (N⁺(v))` and `f (N⁺[v])` of a tournament. -/
def values (f : Finset (Fin n) → ℝ) (T : Fin n → Fin n → Prop) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun v => f (out T v), fun v => f (outClosed T v))

/-- A linear function on pairs of vectors is given by two weights for every element. -/
theorem apply_pair (l : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    l x = ∑ v, (l (Pi.single v 1, 0) * x.1 v + l (0, Pi.single v 1) * x.2 v) := by
  have h : x = ∑ v, (x.1 v • ((Pi.single v 1, 0) : (Fin n → ℝ) × (Fin n → ℝ)) + x.2 v • ((0, Pi.single v 1) : (Fin n → ℝ) × (Fin n → ℝ))) := by
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_) <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact sum_congr rfl fun v _ => by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- The probability distributions on a finite set. -/
def distributions (ι : Type) [Fintype ι] : Set (ι → ℝ) := {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}

theorem convex_distributions (ι : Type) [Fintype ι] : Convex ℝ (distributions ι) := by
  intro μ hμ ν hν a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hμ.1 i)) (mul_nonneg hb (hν.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hμ.2, hν.2, mul_one, hab]

theorem isCompact_distributions (ι : Type) [Fintype ι] : IsCompact (distributions ι) := by
  have h : distributions ι = (⋂ i, {μ : ι → ℝ | 0 ≤ μ i}) ∩ {μ | ∑ i, μ i = 1} := by ext μ; simp [distributions]
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun μ hμ =>
    ⟨hμ.1, fun i => (single_le_sum (fun j _ => hμ.1 j) (mem_univ i)).trans_eq hμ.2⟩
  rw [h]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- **One distribution for all elements.** For every submodular function `f` and every tournament `T` there is a probability distribution on the
orders such that for every element `v` the expected values of `f (N⁺(v))` and of `f (N⁺[v])` are at most the values for `T`. -/
theorem exists_distribution_elements {T : Fin n → Fin n → Prop} (hT : IsTournament T) {f : Finset (Fin n) → ℝ} (hf : Submodular f) :
    ∃ μ : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      ∀ v, ∑ σ, μ σ * f (out (order σ) v) ≤ f (out T v) ∧ ∑ σ, μ σ * f (outClosed (order σ) v) ≤ f (outClosed T v) := by
  let L : (Equiv.Perm (Fin n) → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) := ∑ σ, (LinearMap.proj σ).smulRight (values f (order σ))
  have hL : ∀ μ, L μ = ∑ σ, μ σ • values f (order σ) := fun μ => by simp [L]
  by_cases h : Disjoint (L '' distributions (Equiv.Perm (Fin n))) (Set.Iic (values f T))
  · -- otherwise a hyperplane separates the two sets, and its normal vector gives weights that contradict `exists_order_two_weights`
    exfalso
    obtain ⟨l, s, t, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed ((convex_distributions _).linear_image L)
      ((isCompact_distributions _).image (LinearMap.continuous_of_finiteDimensional L)) (convex_Iic _) isClosed_Iic h
    have h4 : ∀ e : (Fin n → ℝ) × (Fin n → ℝ), 0 ≤ e → l e ≤ 0 := by
      intro e he
      by_contra h5
      push Not at h5
      have h6 := h3 (values f T - ((l (values f T) - t) / l e) • e) (by
        refine Set.mem_Iic.mpr (sub_le_self _ (smul_nonneg (div_nonneg ?_ h5.le) he))
        exact (sub_pos.mpr (h3 _ (Set.mem_Iic.mpr le_rfl))).le)
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h5.ne'] at h6
      linarith
    have ha : ∀ v, 0 ≤ -l (Pi.single v 1, 0) := fun v =>
      neg_nonneg.mpr (h4 _ ⟨Pi.single_nonneg.mpr zero_le_one, le_rfl⟩)
    have hc : ∀ v, 0 ≤ -l (0, Pi.single v 1) := fun v =>
      neg_nonneg.mpr (h4 _ ⟨le_rfl, Pi.single_nonneg.mpr zero_le_one⟩)
    obtain ⟨σ, h5⟩ := exists_order_two_weights hT ha hc hf
    have h6 := h1 (values f (order σ)) ⟨Pi.single σ 1, ⟨fun τ => (Pi.single_nonneg.mpr zero_le_one : (0 : Equiv.Perm (Fin n) → ℝ) ≤ Pi.single σ 1) τ,
      by simp [Pi.single_apply]⟩, by rw [hL]; simp [Pi.single_apply]⟩
    have h7 := h3 _ (Set.mem_Iic.mpr le_rfl)
    rw [apply_pair] at h6 h7
    simp only [values, neg_mul, ← neg_add, sum_neg_distrib, neg_le_neg_iff] at h5 h6 h7
    linarith
  · obtain ⟨y, ⟨μ, hμ, rfl⟩, h1⟩ := Set.not_disjoint_iff.mp h
    rw [hL] at h1
    refine ⟨μ, hμ.1, hμ.2, fun v => ⟨?_, ?_⟩⟩
    · have := h1.1 v
      simpa [values, Prod.fst_sum, Finset.sum_apply] using this
    · have := h1.2 v
      simpa [values, Prod.snd_sum, Finset.sum_apply] using this

/-- **Concave functions of submodular costs.** Let `f` be submodular with values in `I`, and let `Ψ` be a concave function of the `2n` numbers
`f (N⁺(v))` and `f (N⁺[v])` that is nondecreasing in each of them. Then the minimum over all tournaments is attained by an order. -/
theorem exists_best_order_concave {f : Finset (Fin n) → ℝ} (hf : Submodular f) {I : Set ℝ} (hI : ∀ A, f A ∈ I)
    {Ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hΨ : ConcaveOn ℝ {x | ∀ v, x.1 v ∈ I ∧ x.2 v ∈ I} Ψ)
    (hm : MonotoneOn Ψ {x | ∀ v, x.1 v ∈ I ∧ x.2 v ∈ I}) : ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T →
      Ψ (fun v => f (out (order σ) v), fun v => f (outClosed (order σ) v)) ≤ Ψ (fun v => f (out T v), fun v => f (outClosed T v)) := by
  obtain ⟨σ, -, h⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin n))) (fun σ => Ψ (values f (order σ))) ⟨1, mem_univ _⟩
  refine ⟨σ, fun T hT => ?_⟩
  have hx : ∀ S, values f S ∈ {x : (Fin n → ℝ) × (Fin n → ℝ) | ∀ v, x.1 v ∈ I ∧ x.2 v ∈ I} := fun S v => ⟨hI _, hI _⟩
  obtain ⟨μ, h0, h1, h2⟩ := exists_distribution_elements hT hf
  have h3 := hΨ.le_map_sum (t := univ) (w := μ) (p := fun τ => values f (order τ)) (fun τ _ => h0 τ) h1 fun τ _ => hx _
  have h4 : ∑ τ, μ τ • values f (order τ) ≤ values f T := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    · simpa [values, Prod.fst_sum, Finset.sum_apply] using (h2 v).1
    · simpa [values, Prod.snd_sum, Finset.sum_apply] using (h2 v).2
  have h5 := hm (hΨ.1.sum_mem (fun τ _ => h0 τ) h1 fun τ _ => hx _) (hx T) h4
  have h6 : Ψ (values f (order σ)) ≤ ∑ τ, μ τ • Ψ (values f (order τ)) := by
    calc Ψ (values f (order σ)) = ∑ τ, μ τ • Ψ (values f (order σ)) := by rw [← sum_smul, h1, one_smul]
      _ ≤ _ := sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h τ (mem_univ _)) (h0 τ)
  exact h6.trans (h3.trans h5)

/-- **Concave functions of several costs with the same weights.** For fixed weights, the distribution in `exists_distribution` does not depend on
the submodular function. So let `Ψ` be a concave function of `k` costs with the same weights that is nondecreasing in each of them. Then the
minimum over all tournaments is attained by an order. -/
theorem exists_best_order_concave_costs {k : ℕ} {w : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v) {f g : Fin k → Finset (Fin n) → ℝ}
    (hf : ∀ i, Submodular (f i)) (hg : ∀ i, Submodular (g i)) {I : Set ℝ}
    (hI : ∀ T : Fin n → Fin n → Prop, IsTournament T → ∀ i, ∑ v, w v * (f i (out T v) + g i (outClosed T v)) ∈ I)
    {Ψ : (Fin k → ℝ) → ℝ} (hΨ : ConcaveOn ℝ {x | ∀ i, x i ∈ I} Ψ) (hm : MonotoneOn Ψ {x | ∀ i, x i ∈ I}) :
    ∃ σ : Equiv.Perm (Fin n), ∀ T : Fin n → Fin n → Prop, IsTournament T →
      Ψ (fun i => ∑ v, w v * (f i (out (order σ) v) + g i (outClosed (order σ) v))) ≤
        Ψ (fun i => ∑ v, w v * (f i (out T v) + g i (outClosed T v))) := by
  let x : (Fin n → Fin n → Prop) → Fin k → ℝ := fun T i => ∑ v, w v * (f i (out T v) + g i (outClosed T v))
  obtain ⟨σ, -, h⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin n))) (fun σ => Ψ (x (order σ))) ⟨1, mem_univ _⟩
  refine ⟨σ, fun T hT => ?_⟩
  have hx : ∀ τ : Equiv.Perm (Fin n), x (order τ) ∈ {x : Fin k → ℝ | ∀ i, x i ∈ I} := fun τ => hI _ (isTournament_order τ)
  obtain ⟨μ, h0, h1, h2⟩ := exists_distribution hT hw
  have h3 := hΨ.le_map_sum (t := univ) (w := μ) (p := fun τ => x (order τ)) (fun τ _ => h0 τ) h1 fun τ _ => hx τ
  have h4 : ∑ τ, μ τ • x (order τ) ≤ x T := by
    intro i
    have h5 := (h2 (f i) (hf i)).1
    have h6 := (h2 (g i) (hg i)).2
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    linarith
  have h5 := hm (hΨ.1.sum_mem (fun τ _ => h0 τ) h1 fun τ _ => hx τ) (hI T hT) h4
  have h6 : Ψ (x (order σ)) ≤ ∑ τ, μ τ • Ψ (x (order τ)) := by
    calc Ψ (x (order σ)) = ∑ τ, μ τ • Ψ (x (order σ)) := by rw [← sum_smul, h1, one_smul]
      _ ≤ _ := sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h τ (mem_univ _)) (h0 τ)
  exact h6.trans (h3.trans h5)

end TournamentOrders
