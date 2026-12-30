import V_M
open Finset

namespace HR

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-! ### the quadratic form of the certificate, multiplied by `r^2`, in the scaled variables -/

lemma mul_exp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (κ : γ → ℝ) (A : γ → α → ℝ) (B : γ → β → ℝ) (x : α → ℝ) (y : β → ℝ) :
    ∑ k, (∑ i, A k i * x i) * (∑ j, B k j * y j) / κ k = ∑ i, ∑ j, (∑ k, A k i * B k j / κ k) * x i * y j := by
  have : ∀ k, (∑ i, A k i * x i) * (∑ j, B k j * y j) / κ k = ∑ i, ∑ j, A k i * B k j / κ k * x i * y j := fun k => by
    rw [Finset.sum_mul_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]

/-- blocks of the scaled form -/
noncomputable def Dh (r : ℝ) (κ : ι → ℝ) (M P dP : ι → ι → ℝ) (Q : ι → σ → ℝ) (F : σ → ι → ℝ) (i j : ι) : ℝ :=
  r ^ 2 * M i j + r * dP i j + P i j + r * ∑ a, (Q i a * (r * F a j) + Q j a * (r * F a i)) - ∑ k, P k i * P k j / κ k
noncomputable def Gh (r : ℝ) (κ : ι → ℝ) (P : ι → ι → ℝ) (Q dQ : ι → σ → ℝ) (R : σ → σ → ℝ) (F : σ → ι → ℝ) (i : ι) (a : σ) : ℝ :=
  r * dQ i a + Q i a + ∑ b, R a b * (r * F b i) - ∑ k, P k i * Q k a / κ k
noncomputable def Hh (r : ℝ) (κ : ι → ℝ) (Q : ι → σ → ℝ) (dR : σ → σ → ℝ) (a b : σ) : ℝ := r * dR a b - r * ∑ k, Q k a * Q k b / κ k

theorem Dq_scaled {r : ℝ} (hr : r ≠ 0) (κ : ι → ℝ) (M P dP : ι → ι → ℝ) (Q dQ : ι → σ → ℝ) (R dR : σ → σ → ℝ) (F : σ → ι → ℝ) (w : ι → ℝ) (s : σ → ℝ) :
    r ^ 2 * (∑ i, ∑ j, M i j * w i * w j + r⁻¹ * ∑ i, ∑ j, dP i j * w i * w j + r⁻¹ ^ 2 * ∑ i, ∑ j, P i j * w i * w j +
      2 * ∑ i, ∑ a, dQ i a * w i * s a + 2 * r⁻¹ * ∑ i, ∑ a, Q i a * w i * s a + 2 * ∑ i, ∑ a, Q i a * w i * ∑ j, F a j * w j +
      ∑ a, ∑ b, dR a b * s a * s b + 2 * ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j - ∑ i, (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) ^ 2 / κ i) =
    ∑ i, ∑ j, Dh r κ M P dP Q F i j * w i * w j + 2 * ∑ i, ∑ a, Gh r κ P Q dQ R F i a * w i * (r * s a) +
      ∑ a, ∑ b, (Hh r κ Q dR a b / r) * (r * s a) * (r * s b) := by
  -- the square
  have q1 : r ^ 2 * ∑ i, (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) ^ 2 / κ i =
      ∑ i, ∑ j, (∑ k, P k i * P k j / κ k) * w i * w j + 2 * r * ∑ i, ∑ a, (∑ k, P k i * Q k a / κ k) * w i * s a +
      r ^ 2 * ∑ a, ∑ b, (∑ k, Q k a * Q k b / κ k) * s a * s b := by
    rw [← mul_exp, ← mul_exp, ← mul_exp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by field_simp; ring
  -- the two terms with F
  have q2 : 2 * (r ^ 2 * ∑ i, ∑ a, Q i a * w i * ∑ j, F a j * w j) = ∑ i, ∑ j, (r * ∑ a, (Q i a * (r * F a j) + Q j a * (r * F a i))) * w i * w j := by
    have a1 : ∀ i, ∑ a, Q i a * w i * ∑ j, F a j * w j = ∑ j, (∑ a, Q i a * F a j) * w i * w j := fun i => by
      have : ∀ a, Q i a * w i * ∑ j, F a j * w j = ∑ j, Q i a * F a j * w i * w j := fun a => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
    have a2 : ∑ i, ∑ j, (∑ a, Q j a * F a i) * w i * w j = ∑ i, ∑ j, (∑ a, Q i a * F a j) * w i * w j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => a1 i]
    have a3 : ∑ i, ∑ j, (r * ∑ a, (Q i a * (r * F a j) + Q j a * (r * F a i))) * w i * w j =
        r ^ 2 * (∑ i, ∑ j, (∑ a, Q i a * F a j) * w i * w j + ∑ i, ∑ j, (∑ a, Q j a * F a i) * w i * w j) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∑ a, (Q i a * (r * F a j) + Q j a * (r * F a i)) = r * (∑ a, Q i a * F a j + ∑ a, Q j a * F a i) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    rw [a3, a2]; ring
  have q3 : ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j = ∑ i, ∑ a, (∑ b, R a b * F b i) * w i * s a := by
    have : ∀ a, ∑ b, R a b * s a * ∑ j, F b j * w j = ∑ i, (∑ b, R a b * F b i) * w i * s a := fun a => by
      have : ∀ b, R a b * s a * ∑ j, F b j * w j = ∑ j, R a b * F b j * w j * s a := fun b => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_comm]
  -- the right side term by term
  have r1 : ∑ i, ∑ j, Dh r κ M P dP Q F i j * w i * w j = r ^ 2 * ∑ i, ∑ j, M i j * w i * w j + r * ∑ i, ∑ j, dP i j * w i * w j + ∑ i, ∑ j, P i j * w i * w j +
      ∑ i, ∑ j, (r * ∑ a, (Q i a * (r * F a j) + Q j a * (r * F a i))) * w i * w j - ∑ i, ∑ j, (∑ k, P k i * P k j / κ k) * w i * w j := by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset ι)) (a := r ^ 2), Finset.mul_sum (s := (Finset.univ : Finset ι)) (a := r), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold Dh; ring
  have r2 : ∑ i, ∑ a, Gh r κ P Q dQ R F i a * w i * (r * s a) = r ^ 2 * ∑ i, ∑ a, dQ i a * w i * s a + r * ∑ i, ∑ a, Q i a * w i * s a +
      r ^ 2 * ∑ i, ∑ a, (∑ b, R a b * F b i) * w i * s a - r * ∑ i, ∑ a, (∑ k, P k i * Q k a / κ k) * w i * s a := by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset ι)) (a := r ^ 2), Finset.mul_sum (s := (Finset.univ : Finset ι)) (a := r), Finset.mul_sum (s := (Finset.univ : Finset σ)) (a := r ^ 2), Finset.mul_sum (s := (Finset.univ : Finset σ)) (a := r), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    have : ∑ b, R a b * (r * F b i) = r * ∑ b, R a b * F b i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    unfold Gh; rw [this]; ring
  have r3 : ∑ a, ∑ b, (Hh r κ Q dR a b / r) * (r * s a) * (r * s b) = r ^ 2 * ∑ a, ∑ b, dR a b * s a * s b - r ^ 2 * ∑ a, ∑ b, (∑ k, Q k a * Q k b / κ k) * s a * s b := by
    simp only [Finset.mul_sum (s := (Finset.univ : Finset σ)) (a := r ^ 2), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by unfold Hh; field_simp
  rw [r1, r2, r3, ← q2]
  have e : r ^ 2 * r⁻¹ = r := by field_simp
  have e' : r ^ 2 * r⁻¹ ^ 2 = 1 := by field_simp
  rw [mul_sub, q1, q3]
  linear_combination (∑ i, ∑ j, dP i j * w i * w j + 2 * ∑ i, ∑ a, Q i a * w i * s a) * e + (∑ i, ∑ j, P i j * w i * w j) * e'

end HR

#print axioms HR.Dq_scaled
