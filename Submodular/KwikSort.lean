import Submodular.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # KwikSort with weights

Choose a pivot `p` with probability proportional to `w p`, put the elements that beat `p` before `p` and the others after
`p`, and go on with both parts. For submodular `f` and `g` the expected value of
`∑ v, w v * (f (N⁺(v)) + g (N⁺[v]))` for the random order is at most the value for the tournament. Here the orders are
lists, on a subset `S` of the elements. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset
open scoped Classical BigOperators

namespace TournamentOrders.KwikSort

variable {E : Type} [DecidableEq E] (T : E → E → Prop) (w : E → ℝ)

/-- The elements of `S` that `v` beats. -/
def nb (S : Finset E) (v : E) : Finset E := {u ∈ S | T v u}

/-- The cost of the tournament on `S`. -/
def phi (f g : Finset E → ℝ) (S : Finset E) : ℝ := ∑ v ∈ S, w v * (f (nb T S v) + g (insert v (nb T S v)))

/-- The cost of an order, given as a list. -/
def lcost (f g : Finset E → ℝ) : List E → ℝ
  | [] => 0
  | v :: l => w v * (f l.toFinset + g (insert v l.toFinset)) + lcost f g l

/-- The cost after one step with the pivot `p`. -/
def psi (f g : Finset E → ℝ) (S : Finset E) (p : E) : ℝ := ∑ q ∈ S,
  if q = p then w p * (f (nb T S p) + g (insert p (nb T S p)))
  else if T p q then w q * (f (nb T S p ∩ nb T S q) + g (insert p (nb T S p) ∩ insert q (nb T S q)))
  else w q * (f (nb T S p ∪ nb T S q) + g (insert p (nb T S p) ∪ insert q (nb T S q)))

variable {T w}

theorem sum_symm (S : Finset E) (G : E → E → ℝ) : ∑ p ∈ S, ∑ q ∈ S, (G p q + G q p) = 2 * ∑ p ∈ S, ∑ q ∈ S, G p q := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun p q => G q p)]; ring

/-- The two terms of one step for the pivots `p` and `q` add up. -/
theorem step_aux (f g : Finset E → ℝ) (S : Finset E) :
    2 * ((∑ v ∈ S, w v) * phi T w f g S - ∑ p ∈ S, w p * psi T w f g S p) = ∑ p ∈ S, ∑ q ∈ S,
      ((w p * w q * (f (nb T S p) + g (insert p (nb T S p)) + (f (nb T S q) + g (insert q (nb T S q))))) -
        (w p * (if q = p then w p * (f (nb T S p) + g (insert p (nb T S p)))
          else if T p q then w q * (f (nb T S p ∩ nb T S q) + g (insert p (nb T S p) ∩ insert q (nb T S q)))
          else w q * (f (nb T S p ∪ nb T S q) + g (insert p (nb T S p) ∪ insert q (nb T S q)))) +
        w q * (if p = q then w q * (f (nb T S q) + g (insert q (nb T S q)))
          else if T q p then w p * (f (nb T S q ∩ nb T S p) + g (insert q (nb T S q) ∩ insert p (nb T S p)))
          else w p * (f (nb T S q ∪ nb T S p) + g (insert q (nb T S q) ∪ insert p (nb T S p)))))) := by
  have h1 := sum_symm S fun p q => w p * (w q * (f (nb T S q) + g (insert q (nb T S q))))
  have h2 := sum_symm S fun p q => w p * (if q = p then w p * (f (nb T S p) + g (insert p (nb T S p)))
          else if T p q then w q * (f (nb T S p ∩ nb T S q) + g (insert p (nb T S p) ∩ insert q (nb T S q)))
          else w q * (f (nb T S p ∪ nb T S q) + g (insert p (nb T S p) ∪ insert q (nb T S q))))
  have h3 : (∑ v ∈ S, w v) * phi T w f g S =
      ∑ p ∈ S, ∑ q ∈ S, w p * (w q * (f (nb T S q) + g (insert q (nb T S q)))) := by
    rw [phi, sum_mul]
    exact sum_congr rfl fun p _ => mul_sum _ _ _
  have h4 : ∑ p ∈ S, w p * psi T w f g S p = ∑ p ∈ S, ∑ q ∈ S,
      w p * (if q = p then w p * (f (nb T S p) + g (insert p (nb T S p)))
          else if T p q then w q * (f (nb T S p ∩ nb T S q) + g (insert p (nb T S p) ∩ insert q (nb T S q)))
          else w q * (f (nb T S p ∪ nb T S q) + g (insert p (nb T S p) ∪ insert q (nb T S q)))) :=
    sum_congr rfl fun p _ => mul_sum _ _ _
  rw [h3, h4, mul_sub, ← h1, ← h2, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  ring

/-- One summand. -/
theorem step_nonneg (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (hw : ∀ v, 0 ≤ w v) {f g : Finset E → ℝ} (hf : Submodular f)
    (hg : Submodular g) (S : Finset E) (p q : E) :
    0 ≤ (w p * w q * (f (nb T S p) + g (insert p (nb T S p)) + (f (nb T S q) + g (insert q (nb T S q))))) -
        (w p * (if q = p then w p * (f (nb T S p) + g (insert p (nb T S p)))
          else if T p q then w q * (f (nb T S p ∩ nb T S q) + g (insert p (nb T S p) ∩ insert q (nb T S q)))
          else w q * (f (nb T S p ∪ nb T S q) + g (insert p (nb T S p) ∪ insert q (nb T S q)))) +
        w q * (if p = q then w q * (f (nb T S q) + g (insert q (nb T S q)))
          else if T q p then w p * (f (nb T S q ∩ nb T S p) + g (insert q (nb T S q) ∩ insert p (nb T S p)))
          else w p * (f (nb T S q ∪ nb T S p) + g (insert q (nb T S q) ∪ insert p (nb T S p))))) := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    exact le_of_eq (by ring)
  · have hqp : q ≠ p := Ne.symm hpq
    have h1 := hf (nb T S p) (nb T S q)
    have h2 := hg (insert p (nb T S p)) (insert q (nb T S q))
    have h3 : 0 ≤ w p * w q := mul_nonneg (hw p) (hw q)
    rw [union_comm (nb T S q), inter_comm (nb T S q), union_comm (insert q (nb T S q)), inter_comm (insert q (nb T S q))]
    have h4 : 0 ≤ w p * w q * ((f (nb T S p) + g (insert p (nb T S p)) + (f (nb T S q) + g (insert q (nb T S q)))) -
        (f (nb T S p ∪ nb T S q) + f (nb T S p ∩ nb T S q) +
          (g (insert p (nb T S p) ∪ insert q (nb T S q)) + g (insert p (nb T S p) ∩ insert q (nb T S q))))) :=
      mul_nonneg h3 (by linarith)
    by_cases h : T p q
    · have h' : ¬T q p := (hT p q hpq).mp h
      simp only [hpq, hqp, h, h', ↓reduceIte]
      refine h4.trans (le_of_eq ?_); ring
    · have h' : T q p := by by_contra h''; exact h ((hT p q hpq).mpr h'')
      simp only [hpq, hqp, h, h', ↓reduceIte]
      refine h4.trans (le_of_eq ?_); ring

/-- **One step does not increase the expected cost.** -/
theorem step (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (hw : ∀ v, 0 ≤ w v) {f g : Finset E → ℝ} (hf : Submodular f)
    (hg : Submodular g) (S : Finset E) : ∑ p ∈ S, w p * psi T w f g S p ≤ (∑ v ∈ S, w v) * phi T w f g S := by
  have h1 := step_aux (T := T) (w := w) f g S
  have h2 := sum_nonneg fun p (_ : p ∈ S) => sum_nonneg fun q (_ : q ∈ S) => step_nonneg hT hw hf hg S p q
  rw [← h1] at h2
  linarith

/-- One step decreases the expected cost if the function `f` is strictly submodular and the successors of the two ends of an
arc are not comparable. -/
theorem step_lt (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (hw : ∀ v, 0 < w v) {f g : Finset E → ℝ} (hf : Submodular f)
    (hf' : StrictlySubmodular f) (hg : Submodular g) {S : Finset E} {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hab : T a b)
    (hne : a ≠ b) (h1 : ¬nb T S a ⊆ nb T S b) (h2 : ¬nb T S b ⊆ nb T S a) :
    ∑ p ∈ S, w p * psi T w f g S p < (∑ v ∈ S, w v) * phi T w f g S := by
  have hw' : ∀ v, 0 ≤ w v := fun v => (hw v).le
  have h3 : 0 < 2 * ((∑ v ∈ S, w v) * phi T w f g S - ∑ p ∈ S, w p * psi T w f g S p) := by
    rw [step_aux]
    refine sum_pos' (fun p _ => sum_nonneg fun q _ => step_nonneg hT hw' hf hg S p q)
      ⟨a, ha, sum_pos' (fun q _ => step_nonneg hT hw' hf hg S a q) ⟨b, hb, ?_⟩⟩
    have hba : ¬T b a := (hT a b hne).mp hab
    simp only [hne, hne.symm, hab, hba, ↓reduceIte]
    have h6 := hf' _ _ h1 h2
    have h7 := hg (insert a (nb T S a)) (insert b (nb T S b))
    have h8 : 0 < w a * w b := mul_pos (hw a) (hw b)
    rw [union_comm (nb T S b), union_comm (insert b (nb T S b))]
    have h9 : 0 < w a * w b * ((f (nb T S a) + g (insert a (nb T S a)) + (f (nb T S b) + g (insert b (nb T S b)))) -
        (f (nb T S a ∪ nb T S b) + f (nb T S a ∩ nb T S b) +
          (g (insert a (nb T S a) ∪ insert b (nb T S b)) + g (insert a (nb T S a) ∩ insert b (nb T S b))))) :=
      mul_pos h8 (by linarith)
    refine lt_of_lt_of_eq h9 ?_; ring
  linarith

/-! ### The two parts -/

/-- The elements of `S` that beat `p`. -/
def pre (T : E → E → Prop) (S : Finset E) (p : E) : Finset E := {u ∈ S | u ≠ p ∧ T u p}

theorem mem_nb {S : Finset E} {u v : E} : u ∈ nb T S v ↔ u ∈ S ∧ T v u := by simp [nb]

theorem mem_pre {S : Finset E} {u p : E} : u ∈ pre T S p ↔ u ∈ S ∧ u ≠ p ∧ T u p := by simp [pre]

/-- The cost after one step is the cost of the pivot and of the two parts. -/
theorem psi_eq (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (f g : Finset E → ℝ) {S : Finset E} {p : E}
    (hp : p ∈ S) : psi T w f g S p =
      phi T w (fun X => f (X ∪ insert p (nb T S p))) (fun X => g (X ∪ insert p (nb T S p))) (pre T S p) +
        (w p * (f (nb T S p) + g (insert p (nb T S p))) + phi T w f g (nb T S p)) := by
  have hS : S = pre T S p ∪ insert p (nb T S p) := by
    ext u
    simp only [mem_union, mem_insert, mem_nb, mem_pre]
    by_cases h : u = p
    · subst h; simp [hp]
    · have := hT u p h; tauto
  have hd1 : Disjoint (pre T S p) (insert p (nb T S p)) := by
    rw [disjoint_left]
    intro u hu
    rw [mem_pre] at hu
    rw [mem_insert, mem_nb]
    rintro (h | h)
    · exact hu.2.1 h
    · exact (hT u p hu.2.1).mp hu.2.2 h.2
  have hd2 : p ∉ nb T S p := fun h => hT0 p (mem_nb.mp h).2
  have key : ∀ h : E → ℝ, ∑ q ∈ S, h q = ∑ q ∈ pre T S p, h q + (h p + ∑ q ∈ nb T S p, h q) := by
    intro h
    conv_lhs => rw [hS]
    rw [sum_union hd1, sum_insert hd2]
  rw [psi, key]
  congr 1
  · rw [phi]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_pre] at hq
    have h1 : ¬T p q := (hT q p hq.2.1).mp hq.2.2
    simp only [hq.2.1, h1, ↓reduceIte]
    have e1 : nb T (pre T S p) q ∪ insert p (nb T S p) = nb T S p ∪ nb T S q := by
      ext u
      simp only [mem_union, mem_insert, mem_nb, mem_pre]
      by_cases h : u = p
      · subst h; simp [hp, hq.2.2]
      · have := hT u p h; tauto
    have e2 : insert q (nb T (pre T S p) q) ∪ insert p (nb T S p) = insert p (nb T S p) ∪ insert q (nb T S q) := by
      rw [insert_union, e1]
      ext u; simp only [mem_insert, mem_union]
      by_cases h : u = p
      · subst h
        have : u ∈ nb T S q := mem_nb.mpr ⟨hp, hq.2.2⟩
        simp [this]
      · tauto
    rw [e1, e2]
  · congr 1
    · simp only [↓reduceIte]
    · rw [phi]
      refine sum_congr rfl fun q hq => ?_
      rw [mem_nb] at hq
      have hqp : q ≠ p := fun h => hT0 p (h ▸ hq.2)
      simp only [hqp, hq.2, ↓reduceIte]
      have e1 : nb T (nb T S p) q = nb T S p ∩ nb T S q := by
        ext u; simp only [mem_inter, mem_nb]; tauto
      have e2 : insert q (nb T (nb T S p) q) = insert p (nb T S p) ∩ insert q (nb T S q) := by
        rw [e1]
        ext u; simp only [mem_insert, mem_inter, mem_nb]
        have h2 : ¬T q p := (hT p q hqp.symm).mp hq.2
        by_cases h : u = p
        · subst h; simp [hqp.symm, h2]
        · by_cases h' : u = q
          · subst h'; simp [hq.1, hq.2, h]
          · tauto
      rw [e2, e1]

theorem lcost_append (f g : Finset E → ℝ) (l₁ l₂ : List E) : lcost w f g (l₁ ++ l₂) =
    lcost w (fun X => f (X ∪ l₂.toFinset)) (fun X => g (X ∪ l₂.toFinset)) l₁ + lcost w f g l₂ := by
  induction l₁ with
  | nil => simp [lcost]
  | cons v l ih =>
    rw [List.cons_append, lcost, lcost, ih, List.toFinset_append, insert_union]
    ring

theorem Submodular.shift {f : Finset E → ℝ} (hf : Submodular f) (B : Finset E) : Submodular fun X => f (X ∪ B) := by
  intro X Y
  have h := hf (X ∪ B) (Y ∪ B)
  rwa [← union_union_distrib_right, ← inter_union_distrib_right] at h

/-! ### The random order -/

theorem pre_ssubset {S : Finset E} {p : E} (hp : p ∈ S) : pre T S p ⊂ S :=
  Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hu => (mem_pre.mp hu).1, fun h => (mem_pre.mp (h.symm ▸ hp : p ∈ pre T S p)).2.1 rfl⟩

theorem nb_ssubset (hT0 : ∀ i, ¬T i i) {S : Finset E} {p : E} (hp : p ∈ S) : nb T S p ⊂ S :=
  Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hu => (mem_nb.mp hu).1, fun h => hT0 p (mem_nb.mp (h.symm ▸ hp : p ∈ nb T S p)).2⟩

/-- Putting the two parts together. -/
theorem join (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) {S : Finset E} {p : E} (hp : p ∈ S)
    {l₁ l₂ : List E} (h₁ : l₁.Nodup ∧ l₁.toFinset = pre T S p) (h₂ : l₂.Nodup ∧ l₂.toFinset = nb T S p) :
    ((l₁ ++ p :: l₂).Nodup ∧ (l₁ ++ p :: l₂).toFinset = S) ∧ ∀ f g, lcost w f g (l₁ ++ p :: l₂) =
      lcost w (fun X => f (X ∪ insert p (nb T S p))) (fun X => g (X ∪ insert p (nb T S p))) l₁ +
        (w p * (f (nb T S p) + g (insert p (nb T S p))) + lcost w f g l₂) := by
  have m₁ : ∀ u, u ∈ l₁ ↔ u ∈ pre T S p := fun u => by rw [← h₁.2, List.mem_toFinset]
  have m₂ : ∀ u, u ∈ l₂ ↔ u ∈ nb T S p := fun u => by rw [← h₂.2, List.mem_toFinset]
  refine ⟨⟨?_, ?_⟩, fun f g => ?_⟩
  · rw [List.nodup_append]
    refine ⟨h₁.1, List.nodup_cons.mpr ⟨fun h => hT0 p (mem_nb.mp ((m₂ p).mp h)).2, h₂.1⟩, ?_⟩
    intro u hu v hv huv
    subst huv
    have h3 := mem_pre.mp ((m₁ u).mp hu)
    rcases List.mem_cons.mp hv with h4 | h4
    · exact h3.2.1 h4
    · exact (hT u p h3.2.1).mp h3.2.2 (mem_nb.mp ((m₂ u).mp h4)).2
  · ext u
    rw [List.mem_toFinset, List.mem_append, List.mem_cons, m₁, m₂, mem_pre, mem_nb]
    by_cases h : u = p
    · subst h; simp [hp]
    · have := hT u p h; tauto
  · rw [lcost_append, List.toFinset_cons, h₂.2, lcost, h₂.2]

/-- The arc `a → b` lies on no directed 3-cycle in `S`. -/
def Forced (T : E → E → Prop) (S : Finset E) (a b : E) : Prop := T a b ∧ ∀ k ∈ S, ¬(T b k ∧ T k a)

/-- In the joined list `a` stands before `b` for all arcs `a → b` that lie on no directed 3-cycle. -/
theorem join_forced (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) {S : Finset E} {p : E} (hp : p ∈ S)
    {l₁ l₂ : List E} (h₁ : l₁.toFinset = pre T S p) (h₂ : l₂.toFinset = nb T S p)
    (h₃ : l₁.Pairwise fun x y => ¬Forced T (pre T S p) y x) (h₄ : l₂.Pairwise fun x y => ¬Forced T (nb T S p) y x) :
    (l₁ ++ p :: l₂).Pairwise fun x y => ¬Forced T S y x := by
  have m₁ : ∀ u ∈ l₁, u ≠ p ∧ T u p := fun u hu => (mem_pre.mp (h₁ ▸ List.mem_toFinset.mpr hu)).2
  have m₂ : ∀ u ∈ l₂, T p u := fun u hu => (mem_nb.mp (h₂ ▸ List.mem_toFinset.mpr hu)).2
  have hsub : ∀ {S' : Finset E}, S' ⊆ S → ∀ {x y : E}, ¬Forced T S' y x → ¬Forced T S y x :=
    fun h _ _ h' h'' => h' ⟨h''.1, fun k hk => h''.2 k (h hk)⟩
  have hasymm : ∀ {x y : E}, T x y → ¬T y x := fun {x y} h =>
    (hT x y fun h' => hT0 x (by rw [← h'] at h; exact h)).mp h
  rw [List.pairwise_append]
  refine ⟨h₃.imp (hsub fun _ hu => (mem_pre.mp hu).1), List.pairwise_cons.mpr ⟨fun u hu h => hasymm (m₂ u hu) h.1,
    h₄.imp (hsub fun _ hu => (mem_nb.mp hu).1)⟩, fun x hx y hy h => ?_⟩
  rcases List.mem_cons.mp hy with h' | h'
  · subst h'; exact hasymm (m₁ x hx).2 h.1
  · exact h.2 p hp ⟨(m₁ x hx).2, m₂ y h'⟩

theorem lcost_zero (f g : Finset E → ℝ) : ∀ l : List E, (∀ v ∈ l, w v = 0) → lcost w f g l = 0
  | [], _ => rfl
  | v :: l, h => by
    rw [lcost, h v (List.mem_cons_self), zero_mul, zero_add]
    exact lcost_zero f g l fun u hu => h u (List.mem_cons_of_mem v hu)

/-- There is an order of `S` with `a` before `b` for all arcs `a → b` that lie on no directed 3-cycle. -/
theorem exists_list_forced (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (S : Finset E) :
    ∃ l : List E, (l.Nodup ∧ l.toFinset = S) ∧ l.Pairwise fun x y => ¬Forced T S y x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · exact ⟨[], ⟨List.nodup_nil, by rw [h]; rfl⟩, List.Pairwise.nil⟩
    · obtain ⟨l₁, h₁, h₃⟩ := ih _ (pre_ssubset (T := T) hp)
      obtain ⟨l₂, h₂, h₄⟩ := ih _ (nb_ssubset hT0 hp)
      exact ⟨_, (join (w := fun _ => 0) hT0 hT hp h₁ h₂).1, join_forced hT0 hT hp h₁.2 h₂.2 h₃ h₄⟩

/-- **KwikSort with weights**: There is a probability distribution on the orders of `S`, which depends only on the tournament
and on the weights, such that for all submodular `f` and `g` the expected cost of the order is at most the cost of the
tournament. In all these orders `a` stands before `b` if the arc `a → b` lies on no directed 3-cycle. -/
theorem exists_dist (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (hw : ∀ v, 0 ≤ w v) (S : Finset E) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (l : ι → List E), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, ((l i).Nodup ∧ (l i).toFinset = S) ∧ (l i).Pairwise fun x y => ¬Forced T S y x) ∧
        ∀ f g : Finset E → ℝ, Submodular f → Submodular g → ∑ i, c i * lcost w f g (l i) ≤ phi T w f g S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases (sum_nonneg fun v (_ : v ∈ S) => hw v).eq_or_lt with hW | hW
    · -- all weights are zero
      have h0 := (sum_eq_zero_iff_of_nonneg fun v (_ : v ∈ S) => hw v).mp hW.symm
      obtain ⟨l, hl, hl'⟩ := exists_list_forced hT0 hT S
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => l, fun _ => zero_le_one, by simp, fun _ => ⟨hl, hl'⟩, fun f g _ _ => ?_⟩
      have h1 : phi T w f g S = 0 := sum_eq_zero fun v hv => by rw [h0 v hv, zero_mul]
      rw [h1, univ_unique, sum_singleton, lcost_zero f g _ fun v hv => h0 v (hl.2 ▸ List.mem_toFinset.mpr hv), mul_zero]
    · -- the pivot
      have h1 := fun p : {p // p ∈ S} => ih _ (pre_ssubset (T := T) p.2)
      have h2 := fun p : {p // p ∈ S} => ih _ (nb_ssubset hT0 p.2)
      choose ι₁ i₁ c₁ l₁ hc₁ hs₁ hl₁ hf₁ using h1
      choose ι₂ i₂ c₂ l₂ hc₂ hs₂ hl₂ hf₂ using h2
      set W := ∑ v ∈ S, w v with hWdef
      have hj := fun (p : {p // p ∈ S}) (i : ι₁ p) (j : ι₂ p) =>
        join (w := w) hT0 hT p.2 (hl₁ p i).1 (hl₂ p j).1
      have key : ∀ (p : {p // p ∈ S}) (F : ι₁ p → ι₂ p → ℝ),
          ∑ x : ι₁ p × ι₂ p, w p.1 / W * (c₁ p x.1 * c₂ p x.2) * F x.1 x.2 =
            w p.1 / W * ∑ i, c₁ p i * ∑ j, c₂ p j * F i j := by
        intro p F
        rw [Fintype.sum_prod_type, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      refine ⟨Σ p : {p // p ∈ S}, ι₁ p × ι₂ p, inferInstance, fun x => w x.1.1 / W * (c₁ x.1 x.2.1 * c₂ x.1 x.2.2),
        fun x => l₁ x.1 x.2.1 ++ x.1.1 :: l₂ x.1 x.2.2, fun x => ?_, ?_, fun x => ⟨(hj x.1 x.2.1 x.2.2).1,
          join_forced hT0 hT x.1.2 (hl₁ _ _).1.2 (hl₂ _ _).1.2 (hl₁ _ _).2 (hl₂ _ _).2⟩,
        fun f g hf hg => ?_⟩
      · exact mul_nonneg (div_nonneg (hw _) hW.le) (mul_nonneg (hc₁ _ _) (hc₂ _ _))
      · rw [Fintype.sum_sigma]
        have h3 : ∀ p : {p // p ∈ S}, ∑ x : ι₁ p × ι₂ p, w p.1 / W * (c₁ p x.1 * c₂ p x.2) = w p.1 / W := by
          intro p
          have h4 := key p fun _ _ => 1
          simp only [mul_one, hs₁, hs₂] at h4
          exact h4
        rw [sum_congr rfl fun p _ => h3 p, ← sum_div, sum_coe_sort S w, div_self hW.ne']
      · rw [Fintype.sum_sigma]
        have h3 : ∀ p : {p // p ∈ S}, ∑ x : ι₁ p × ι₂ p, w p.1 / W * (c₁ p x.1 * c₂ p x.2) *
            lcost w f g (l₁ p x.1 ++ p.1 :: l₂ p x.2) ≤ w p.1 * psi T w f g S p.1 / W := by
          intro p
          have h5 := hf₁ p _ _ (Submodular.shift hf (insert p.1 (nb T S p.1))) (Submodular.shift hg (insert p.1 (nb T S p.1)))
          have h6 := hf₂ p f g hf hg
          have h7 : ∑ i, c₁ p i * ∑ j, c₂ p j * lcost w f g (l₁ p i ++ p.1 :: l₂ p j) ≤ psi T w f g S p.1 := by
            rw [psi_eq hT0 hT f g p.2]
            simp only [(hj p _ _).2, mul_add, sum_add_distrib, ← sum_mul, hs₁, hs₂, one_mul]
            linarith
          rw [key p fun i j => lcost w f g (l₁ p i ++ p.1 :: l₂ p j), mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left h7 (div_nonneg (hw _) hW.le)
        refine (sum_le_sum fun p _ => h3 p).trans ?_
        rw [← sum_div, div_le_iff₀ hW, sum_coe_sort S fun p => w p * psi T w f g S p, mul_comm]
        exact step hT hw hf hg S

/-- Some value with a positive weight is at most the average. -/
theorem exists_le_of_average' {ι : Type} [Fintype ι] {c x : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i = 1) {b : ℝ}
    (h : ∑ i, c i * x i ≤ b) : ∃ i, x i ≤ b ∧ c i ≠ 0 := by
  by_contra h2
  push Not at h2
  have h4 : ∀ i, c i * b ≤ c i * x i := by
    intro i
    by_cases h5 : x i ≤ b
    · rw [h2 i h5, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (not_le.mp h5).le (hc i)
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero : ∑ i, c i ≠ 0)
  have h3 : ∑ i, c i * b < ∑ i, c i * x i := by
    refine sum_lt_sum (fun j _ => h4 j) ⟨i, mem_univ i, mul_lt_mul_of_pos_left ?_ (lt_of_le_of_ne (hc i) hi.symm)⟩
    by_contra h5
    exact hi (h2 i (not_lt.mp h5))
  rw [← sum_mul, h1, one_mul] at h3
  linarith

theorem exists_le_of_average {ι : Type} [Fintype ι] {c x : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (h1 : ∑ i, c i = 1) {b : ℝ}
    (h : ∑ i, c i * x i ≤ b) : ∃ i, x i ≤ b := by
  obtain ⟨i, hi, -⟩ := exists_le_of_average' hc h1 h
  exact ⟨i, hi⟩

/-- One order that costs at most as much as the tournament. -/
theorem exists_list (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (hw : ∀ v, 0 ≤ w v)
    {f g : Finset E → ℝ} (hf : Submodular f) (hg : Submodular g) (S : Finset E) :
    ∃ l : List E, (l.Nodup ∧ l.toFinset = S) ∧ lcost w f g l ≤ phi T w f g S := by
  obtain ⟨ι, _, c, l, hc, h1, hl, h⟩ := exists_dist hT0 hT hw S
  obtain ⟨i, hi⟩ := exists_le_of_average hc h1 (h f g hf hg)
  exact ⟨l i, (hl i).1, hi⟩

/-- One order that costs less than the tournament if the successors of the two ends of an arc are not comparable. -/
theorem exists_list_lt (hT0 : ∀ i, ¬T i i) (hT : ∀ i j, i ≠ j → (T i j ↔ ¬T j i)) (hw : ∀ v, 0 < w v)
    {f g : Finset E → ℝ} (hf : Submodular f) (hf' : StrictlySubmodular f) (hg : Submodular g) {S : Finset E} {a b : E}
    (ha : a ∈ S) (hb : b ∈ S) (hab : T a b) (h1 : ¬nb T S a ⊆ nb T S b) (h2 : ¬nb T S b ⊆ nb T S a) :
    ∃ l : List E, (l.Nodup ∧ l.toFinset = S) ∧ lcost w f g l < phi T w f g S := by
  have hne : a ≠ b := fun h => hT0 a (by rw [h] at hab ⊢; exact hab)
  have h3 := step_lt hT hw hf hf' hg ha hb hab hne h1 h2
  rw [sum_mul] at h3
  obtain ⟨p, hp, h4⟩ := exists_lt_of_sum_lt h3
  have h5 := lt_of_mul_lt_mul_left h4 (hw p).le
  have hw' : ∀ v, 0 ≤ w v := fun v => (hw v).le
  obtain ⟨l₁, hl₁, h6⟩ := exists_list hT0 hT hw' (Submodular.shift hf (insert p (nb T S p)))
    (Submodular.shift hg (insert p (nb T S p))) (pre T S p)
  obtain ⟨l₂, hl₂, h7⟩ := exists_list hT0 hT hw' hf hg (nb T S p)
  obtain ⟨h8, h9⟩ := join (w := w) hT0 hT hp hl₁ hl₂
  refine ⟨_, h8, lt_of_le_of_lt ?_ h5⟩
  rw [h9, psi_eq hT0 hT f g hp]
  linarith

end TournamentOrders.KwikSort
