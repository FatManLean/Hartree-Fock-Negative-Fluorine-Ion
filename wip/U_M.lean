import U_K
open Finset

/-! ### polynomial models of functions on a cell, packed in one integer -/
namespace PU
open PK

/-- `N` packs a polynomial of degree `< q` with coefficient sum at most `B` that approximates `2^s f` on `[-1,1]` up to `δ` -/
structure Mo (w q s : ℕ) (f : ℝ → ℝ) (N : ℤ) (B δ : ℕ) : Prop where
  ex : ∃ P : ℕ → ℤ, N = ∑ i ∈ range q, P i * (2 ^ w) ^ i ∧ ∑ i ∈ range q, (P i).natAbs ≤ B ∧ ∀ x : ℝ, |x| ≤ 1 → |2 ^ s * f x - ∑ i ∈ range q, (P i : ℝ) * x ^ i| ≤ δ

lemma pol_le {q : ℕ} {P : ℕ → ℤ} {B : ℕ} (h : ∑ i ∈ range q, (P i).natAbs ≤ B) {x : ℝ} (hx : |x| ≤ 1) : |∑ i ∈ range q, (P i : ℝ) * x ^ i| ≤ B := by
  calc |∑ i ∈ range q, (P i : ℝ) * x ^ i| ≤ ∑ i ∈ range q, |(P i : ℝ) * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range q, ((P i).natAbs : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)
    _ ≤ B := by exact_mod_cast h

namespace Mo
variable {w q q' s s' : ℕ} {f g : ℝ → ℝ} {N N' : ℤ} {B B' δ δ' : ℕ}

lemma add (h : Mo w q s f N B δ) (h' : Mo w q s g N' B' δ') : Mo w q s (fun x => f x + g x) (N + N') (B + B') (δ + δ') := by
  obtain ⟨P, h1, h2, h3⟩ := h; obtain ⟨P', h1', h2', h3'⟩ := h'
  refine ⟨fun i => P i + P' i, ?_, ?_, fun x hx => ?_⟩
  · rw [h1, h1', ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  · calc _ ≤ ∑ i ∈ range q, ((P i).natAbs + (P' i).natAbs) := Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add h2 h2'
  · have e : 2 ^ s * (f x + g x) - ∑ i ∈ range q, ((P i + P' i : ℤ) : ℝ) * x ^ i = (2 ^ s * f x - ∑ i ∈ range q, (P i : ℝ) * x ^ i) + (2 ^ s * g x - ∑ i ∈ range q, (P' i : ℝ) * x ^ i) := by
      have : ∑ i ∈ range q, ((P i + P' i : ℤ) : ℝ) * x ^ i = ∑ i ∈ range q, (P i : ℝ) * x ^ i + ∑ i ∈ range q, (P' i : ℝ) * x ^ i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [this]; ring
    rw [e, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h3 x hx) (h3' x hx))

lemma smul (c : ℤ) (h : Mo w q s f N B δ) : Mo w q s (fun x => c * f x) (c * N) (c.natAbs * B) (c.natAbs * δ) := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨fun i => c * P i, ?_, ?_, fun x hx => ?_⟩
  · rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_congr rfl fun i _ => Int.natAbs_mul c (P i), ← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h2
  · have e : 2 ^ s * (c * f x) - ∑ i ∈ range q, ((c * P i : ℤ) : ℝ) * x ^ i = c * (2 ^ s * f x - ∑ i ∈ range q, (P i : ℝ) * x ^ i) := by
      rw [mul_sub, Finset.mul_sum]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, abs_mul, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (h3 x hx) (abs_nonneg _)

lemma mono (h : Mo w q s f N B δ) (hB : B ≤ B') (hδ : δ ≤ δ') : Mo w q s f N B' δ' := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact ⟨P, h1, h2.trans hB, fun x hx => (h3 x hx).trans (by exact_mod_cast hδ)⟩

lemma congr (h : Mo w q s f N B δ) (e : ∀ x, |x| ≤ 1 → f x = g x) : Mo w q s g N B δ := by
  obtain ⟨P, h1, h2, h3⟩ := h
  exact ⟨P, h1, h2, fun x hx => by rw [← e x hx]; exact h3 x hx⟩

/-- more slots -/
lemma widen (h : Mo w q s f N B δ) (hq : q ≤ q') : Mo w q' s f N B δ := by
  obtain ⟨P, h1, h2, h3⟩ := h
  have z : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β), ∑ i ∈ range q', (if i < q then F i else 0) = ∑ i ∈ range q, F i := fun F => by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  refine ⟨fun i => if i < q then P i else 0, ?_, ?_, fun x hx => ?_⟩
  · rw [h1]
    refine (z fun i => P i * (2 ^ w : ℤ) ^ i).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    by_cases k : i < q
    · simp only [if_pos k]
    · simp only [if_neg k, zero_mul]
  · refine le_trans (le_of_eq ?_) h2
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (z fun i => (P i).natAbs)
    by_cases k : i < q
    · simp only [if_pos k]
    · simp only [if_neg k, Int.natAbs_zero]
  · have : ∑ i ∈ range q', (((if i < q then P i else 0 : ℤ)) : ℝ) * x ^ i = ∑ i ∈ range q, (P i : ℝ) * x ^ i := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (z fun i => (P i : ℝ) * x ^ i)
      by_cases k : i < q
      · simp only [if_pos k]
      · simp only [if_neg k, Int.cast_zero, zero_mul]
    rw [this]; exact h3 x hx

/-- product without rounding -/
lemma mul (h : Mo w q s f N B δ) (h' : Mo w q' s' g N' B' δ') : Mo w (q + q') (s + s') (fun x => f x * g x) (N * N') (B * B') (B * δ' + B' * δ + δ * δ') := by
  obtain ⟨P, h1, h2, h3⟩ := h; obtain ⟨P', h1', h2', h3'⟩ := h'
  -- product of sums by the total degree
  have key : ∀ {R : Type} [CommRing R] (F G : ℕ → R) (y : R), (∑ i ∈ range q, F i * y ^ i) * (∑ j ∈ range q', G j * y ^ j) = ∑ k ∈ range (q + q'), (∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), F p.1 * G p.2) * y ^ k := by
    intro R _ F G y
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (s := range q ×ˢ range q') (t := range (q + q')) (g := fun p => p.1 + p.2) (fun p hp => by
      have := Finset.mem_product.1 hp; have a := Finset.mem_range.1 this.1; have b := Finset.mem_range.1 this.2; exact Finset.mem_range.2 (by omega))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [← (Finset.mem_filter.1 hp).2, pow_add]; ring
  refine ⟨fun k => ∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), P p.1 * P' p.2, ?_, ?_, fun x hx => ?_⟩
  · rw [h1, h1', key]
  · calc ∑ k ∈ range (q + q'), (∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), P p.1 * P' p.2).natAbs
        ≤ ∑ k ∈ range (q + q'), ∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), (P p.1).natAbs * (P' p.2).natAbs := Finset.sum_le_sum fun k _ => by
          refine (Int.natAbs_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => Int.natAbs_mul _ _))
      _ = ∑ p ∈ range q ×ˢ range q', (P p.1).natAbs * (P' p.2).natAbs := Finset.sum_fiberwise_of_maps_to (fun p hp => by
          have := Finset.mem_product.1 hp; have a := Finset.mem_range.1 this.1; have b := Finset.mem_range.1 this.2; exact Finset.mem_range.2 (by omega)) _
      _ = (∑ i ∈ range q, (P i).natAbs) * ∑ j ∈ range q', (P' j).natAbs := by rw [Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ _ := Nat.mul_le_mul h2 h2'
  · have e1 : ∑ k ∈ range (q + q'), ((∑ p ∈ (range q ×ˢ range q').filter (fun p => p.1 + p.2 = k), P p.1 * P' p.2 : ℤ) : ℝ) * x ^ k = (∑ i ∈ range q, (P i : ℝ) * x ^ i) * ∑ j ∈ range q', (P' j : ℝ) * x ^ j := by
      rw [key]; exact Finset.sum_congr rfl fun k _ => by push_cast; rfl
    rw [e1]
    set p := ∑ i ∈ range q, (P i : ℝ) * x ^ i with hp
    set p' := ∑ j ∈ range q', (P' j : ℝ) * x ^ j with hp'
    have b1 := h3 x hx; have b2 := h3' x hx
    have c1 : |p| ≤ B := pol_le h2 hx
    have c2 : |p'| ≤ B' := pol_le h2' hx
    have e2 : 2 ^ (s + s') * (f x * g x) - p * p' = p * (2 ^ s' * g x - p') + p' * (2 ^ s * f x - p) + (2 ^ s * f x - p) * (2 ^ s' * g x - p') := by rw [pow_add]; ring
    rw [e2]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul c1 b2 (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [abs_mul]; exact mul_le_mul c2 b1 (abs_nonneg _) (Nat.cast_nonneg _)
    · rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) (Nat.cast_nonneg _)
end Mo

/-- constants -/
lemma Mo.const (w s : ℕ) {q : ℕ} (hq : 0 < q) (a : ℤ) : Mo w q s (fun _ => a / 2 ^ s) a a.natAbs 0 := by
  have e : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β), ∑ i ∈ range q, (if i = 0 then F i else 0) = F 0 := fun F => by
    rw [Finset.sum_ite_eq' (range q) 0, if_pos (Finset.mem_range.2 hq)]
  refine ⟨fun i => if i = 0 then a else 0, ?_, ?_, fun x _ => ?_⟩
  · have := e fun i => a * (2 ^ w : ℤ) ^ i
    rw [pow_zero, mul_one] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    by_cases k : i = 0
    · simp only [if_pos k]
    · simp only [if_neg k, zero_mul]
  · have := e fun _ => a.natAbs
    refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this)
    by_cases k : i = 0
    · simp only [if_pos k]
    · simp only [if_neg k, Int.natAbs_zero]
  · have := e fun i => (a : ℝ) * x ^ i
    rw [pow_zero, mul_one] at this
    have h2 : ∑ i ∈ range q, (((if i = 0 then a else 0 : ℤ)) : ℝ) * x ^ i = a := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
      by_cases k : i = 0
      · simp only [if_pos k]
      · simp only [if_neg k, Int.cast_zero, zero_mul]
    rw [h2, mul_div_cancel₀ _ (by positivity)]; simp

end PU

#print axioms PU.Mo.mul
#print axioms PU.Mo.const
