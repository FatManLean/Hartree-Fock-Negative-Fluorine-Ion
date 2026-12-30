import V_M
open Finset

namespace HR

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- a cross term with a weight -/
lemma cross_le (g x y : ℝ) {lam : ℝ} (hl : 0 < lam) : -(|g| * (lam * x ^ 2 + lam⁻¹ * y ^ 2)) ≤ 2 * (g * x * y) := by
  have h1 : 2 * |x * y| ≤ lam * x ^ 2 + lam⁻¹ * y ^ 2 := by
    have := two_mul_le_add_sq (Real.sqrt lam * |x|) (Real.sqrt lam⁻¹ * |y|)
    rw [mul_pow, mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt (inv_nonneg.2 hl.le), sq_abs, sq_abs] at this
    have e : Real.sqrt lam * Real.sqrt lam⁻¹ = 1 := by rw [← Real.sqrt_mul hl.le, mul_inv_cancel₀ hl.ne', Real.sqrt_one]
    calc 2 * |x * y| = 2 * (Real.sqrt lam * |x|) * (Real.sqrt lam⁻¹ * |y|) := by
          rw [abs_mul]; linear_combination (-2 * |x| * |y|) * e
      _ ≤ _ := this
  have h2 : -(|g| * |x * y|) ≤ g * (x * y) := by rw [← abs_mul]; exact neg_abs_le _
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg g)]

/-- diagonally dominant quadratic forms are nonnegative; `d` is a lower bound of the diagonal -/
theorem gersh_one [DecidableEq ι] {D : ι → ι → ℝ} {e : ι → ι → ℝ} {d : ι → ℝ} (hd : ∀ i, d i ≤ D i i) (he : ∀ i j, i ≠ j → |D i j| ≤ e i j) (se : ∀ i j, e i j = e j i)
    (w : ι → ℝ) : ∑ i, (d i - ∑ j ∈ univ.erase i, e i j) * w i ^ 2 ≤ ∑ i, ∑ j, D i j * w i * w j := by
  have a : ∀ i, d i * w i ^ 2 - ∑ j ∈ univ.erase i, e i j * ((w i ^ 2 + w j ^ 2) / 2) ≤ ∑ j, D i j * w i * w j := by
    intro i
    rw [← Finset.add_sum_erase univ _ (mem_univ i), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add (by nlinarith [mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (w i))]) (Finset.sum_le_sum fun j hj => ?_)
    have hj' : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h1 := cross_le (D i j) (w i) (w j) one_pos
    have h2 := mul_le_mul_of_nonneg_right (he i j hj') (by positivity : 0 ≤ (w i ^ 2 + w j ^ 2) / 2)
    rw [inv_one] at h1
    linarith
  have b : ∑ i, ∑ j ∈ univ.erase i, e i j * ((w i ^ 2 + w j ^ 2) / 2) = ∑ i, (∑ j ∈ univ.erase i, e i j) * w i ^ 2 := by
    have c : ∑ i, ∑ j ∈ univ.erase i, e i j * (w j ^ 2 / 2) = ∑ i, ∑ j ∈ univ.erase i, e i j * (w i ^ 2 / 2) := by
      have : ∀ f : ι → ι → ℝ, ∑ i, ∑ j ∈ univ.erase i, f i j = ∑ i, ∑ j, if i = j then 0 else f i j := fun f =>
        Finset.sum_congr rfl fun i _ => by
          rw [← Finset.add_sum_erase univ (fun j => if i = j then 0 else f i j) (mem_univ i), if_pos rfl, zero_add]
          exact Finset.sum_congr rfl fun j hj => (if_neg (Finset.ne_of_mem_erase hj).symm).symm
      rw [this, this, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i = j
        · simp [h]
        · rw [if_neg h, if_neg (Ne.symm h), se j i]
    calc _ = ∑ i, ∑ j ∈ univ.erase i, e i j * (w i ^ 2 / 2) + ∑ i, ∑ j ∈ univ.erase i, e i j * (w j ^ 2 / 2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [c, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  calc _ = ∑ i, (d i * w i ^ 2 - ∑ j ∈ univ.erase i, e i j * ((w i ^ 2 + w j ^ 2) / 2)) := by
        rw [Finset.sum_sub_distrib, b, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => a i

/-- two blocks with a weighted cross term -/
theorem gersh_two [DecidableEq ι] [DecidableEq σ] {D eD : ι → ι → ℝ} {G eG : ι → σ → ℝ} {H eH : σ → σ → ℝ} {d : ι → ℝ} {h : σ → ℝ} {lam : ℝ} (hl : 0 < lam)
    (hd : ∀ i, d i ≤ D i i) (he : ∀ i j, i ≠ j → |D i j| ≤ eD i j) (se : ∀ i j, eD i j = eD j i) (hG : ∀ i a, |G i a| ≤ eG i a)
    (hh : ∀ a, h a ≤ H a a) (he' : ∀ a b, a ≠ b → |H a b| ≤ eH a b) (se' : ∀ a b, eH a b = eH b a)
    (c1 : ∀ i, ∑ j ∈ univ.erase i, eD i j + lam * ∑ a, eG i a ≤ d i) (c2 : ∀ a, ∑ b ∈ univ.erase a, eH a b + lam⁻¹ * ∑ i, eG i a ≤ h a)
    (w : ι → ℝ) (s : σ → ℝ) : 0 ≤ ∑ i, ∑ j, D i j * w i * w j + 2 * ∑ i, ∑ a, G i a * w i * s a + ∑ a, ∑ b, H a b * s a * s b := by
  have k1 := gersh_one hd he se w
  have k2 := gersh_one hh he' se' s
  have k3 : -(∑ i, (lam * ∑ a, eG i a) * w i ^ 2 + ∑ a, (lam⁻¹ * ∑ i, eG i a) * s a ^ 2) ≤ 2 * ∑ i, ∑ a, G i a * w i * s a := by
    have e1 : ∑ a, (lam⁻¹ * ∑ i, eG i a) * s a ^ 2 = ∑ i, ∑ a, eG i a * (lam⁻¹ * s a ^ 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (lam * ∑ a, eG i a) * w i ^ 2 = ∑ i, ∑ a, eG i a * (lam * w i ^ 2) :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have := cross_le (G i a) (w i) (s a) hl
    have q := mul_le_mul_of_nonneg_right (hG i a) (by positivity : 0 ≤ lam * w i ^ 2 + lam⁻¹ * s a ^ 2)
    linarith
  have k4 : 0 ≤ ∑ i, (d i - ∑ j ∈ univ.erase i, eD i j) * w i ^ 2 - ∑ i, (lam * ∑ a, eG i a) * w i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by nlinarith [c1 i, sq_nonneg (w i)]
  have k5 : 0 ≤ ∑ a, (h a - ∑ b ∈ univ.erase a, eH a b) * s a ^ 2 - ∑ a, (lam⁻¹ * ∑ i, eG i a) * s a ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun a _ => by nlinarith [c2 a, sq_nonneg (s a)]
  linarith

end HR

#print axioms HR.gersh_two
