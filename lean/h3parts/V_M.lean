import Mathlib
open Finset

namespace HR

/-! ### the pointwise step with different control weights, in the scaled variables `P = r S_ww`, `Q = S_ws`, `R = S_ss` -/

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- completing the square in every control separately -/
lemma ctrl {κ p β : ι → ℝ} (hκ : ∀ i, 0 < κ i) : -∑ i, β i ^ 2 / κ i ≤ ∑ i, κ i * p i ^ 2 + 2 * ∑ i, p i * β i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := hκ i
  have e : κ i * p i ^ 2 + 2 * (p i * β i) + β i ^ 2 / κ i = κ i * (p i + β i / κ i) ^ 2 := by field_simp; ring
  have := mul_nonneg h.le (sq_nonneg (p i + β i / κ i))
  linarith

/-- value function of one sector: `(1/r) wᵀPw + 2 wᵀQs + sᵀRs` -/
noncomputable def vf (r : ℝ) (P : ι → ι → ℝ) (Q : ι → σ → ℝ) (R : σ → σ → ℝ) (w : ι → ℝ) (s : σ → ℝ) : ℝ :=
  r⁻¹ * ∑ i, ∑ j, P i j * w i * w j + 2 * ∑ i, ∑ a, Q i a * w i * s a + ∑ a, ∑ b, R a b * s a * s b

/-- its derivative along `w' = w/r + p`, `s' = F w` -/
noncomputable def dvf (r : ℝ) (P dP : ι → ι → ℝ) (Q dQ : ι → σ → ℝ) (R dR : σ → σ → ℝ) (F : σ → ι → ℝ) (p : ι → ℝ) (w : ι → ℝ) (s : σ → ℝ) : ℝ :=
  r⁻¹ * ∑ i, ∑ j, dP i j * w i * w j + r⁻¹ ^ 2 * ∑ i, ∑ j, P i j * w i * w j + 2 * r⁻¹ * ∑ i, p i * ∑ j, P i j * w j +
  2 * ∑ i, ∑ a, dQ i a * w i * s a + 2 * r⁻¹ * ∑ i, ∑ a, Q i a * w i * s a + 2 * ∑ i, p i * ∑ a, Q i a * s a +
  2 * ∑ i, ∑ a, Q i a * w i * ∑ j, F a j * w j + ∑ a, ∑ b, dR a b * s a * s b + 2 * ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j

theorem vf_deriv {P dP : ℝ → ι → ι → ℝ} {Q dQ : ℝ → ι → σ → ℝ} {R dR : ℝ → σ → σ → ℝ} {F : σ → ι → ℝ} {w : ℝ → ι → ℝ} {s : ℝ → σ → ℝ} {p : ι → ℝ} {r : ℝ}
    (hr : r ≠ 0) (sP : ∀ i j, P r i j = P r j i) (sR : ∀ a b, R r a b = R r b a) (hP : ∀ i j, HasDerivAt (fun r => P r i j) (dP r i j) r)
    (hQ : ∀ i a, HasDerivAt (fun r => Q r i a) (dQ r i a) r) (hR : ∀ a b, HasDerivAt (fun r => R r a b) (dR r a b) r)
    (hw : ∀ i, HasDerivAt (fun r => w r i) (r⁻¹ * w r i + p i) r) (hs : ∀ a, HasDerivAt (fun r => s r a) (∑ j, F a j * w r j) r) :
    HasDerivAt (fun r => vf r (P r) (Q r) (R r) (w r) (s r)) (dvf r (P r) (dP r) (Q r) (dQ r) (R r) (dR r) F p (w r) (s r)) r := by
  have h1 : HasDerivAt (fun r => ∑ i, ∑ j, P r i j * w r i * w r j)
      (∑ i, ∑ j, ((dP r i j * w r i + P r i j * (r⁻¹ * w r i + p i)) * w r j + P r i j * w r i * (r⁻¹ * w r j + p j))) r :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ((hP i j).mul (hw i)).mul (hw j)
  have h2 : HasDerivAt (fun r => ∑ i, ∑ a, Q r i a * w r i * s r a)
      (∑ i, ∑ a, ((dQ r i a * w r i + Q r i a * (r⁻¹ * w r i + p i)) * s r a + Q r i a * w r i * ∑ j, F a j * w r j)) r :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => ((hQ i a).mul (hw i)).mul (hs a)
  have h3 : HasDerivAt (fun r => ∑ a, ∑ b, R r a b * s r a * s r b)
      (∑ a, ∑ b, ((dR r a b * s r a + R r a b * ∑ j, F a j * w r j) * s r b + R r a b * s r a * ∑ j, F b j * w r j)) r :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ((hR a b).mul (hs a)).mul (hs b)
  refine ((((hasDerivAt_inv hr).mul h1).add (h2.const_mul 2)).add h3).congr_deriv ?_
  have e1 : ∑ i, ∑ j, ((dP r i j * w r i + P r i j * (r⁻¹ * w r i + p i)) * w r j + P r i j * w r i * (r⁻¹ * w r j + p j)) =
      ∑ i, ∑ j, dP r i j * w r i * w r j + 2 * r⁻¹ * ∑ i, ∑ j, P r i j * w r i * w r j + 2 * ∑ i, p i * ∑ j, P r i j * w r j := by
    have a : ∑ i, ∑ j, P r i j * w r i * p j = ∑ i, p i * ∑ j, P r i j * w r j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [sP j i]; ring
    have b : ∑ i, ∑ j, P r i j * p i * w r j = ∑ i, p i * ∑ j, P r i j * w r j :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have c : ∑ i, ∑ j, ((dP r i j * w r i + P r i j * (r⁻¹ * w r i + p i)) * w r j + P r i j * w r i * (r⁻¹ * w r j + p j)) =
        ∑ i, ∑ j, dP r i j * w r i * w r j + 2 * r⁻¹ * ∑ i, ∑ j, P r i j * w r i * w r j + ∑ i, ∑ j, P r i j * p i * w r j + ∑ i, ∑ j, P r i j * w r i * p j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [c, a, b]; ring
  have e2 : ∑ i, ∑ a, ((dQ r i a * w r i + Q r i a * (r⁻¹ * w r i + p i)) * s r a + Q r i a * w r i * ∑ j, F a j * w r j) =
      ∑ i, ∑ a, dQ r i a * w r i * s r a + r⁻¹ * ∑ i, ∑ a, Q r i a * w r i * s r a + ∑ i, p i * ∑ a, Q r i a * s r a + ∑ i, ∑ a, Q r i a * w r i * ∑ j, F a j * w r j := by
    have b : ∑ i, p i * ∑ a, Q r i a * s r a = ∑ i, ∑ a, Q r i a * p i * s r a :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [b, Finset.mul_sum (s := (Finset.univ : Finset ι))]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e3 : ∑ a, ∑ b, ((dR r a b * s r a + R r a b * ∑ j, F a j * w r j) * s r b + R r a b * s r a * ∑ j, F b j * w r j) =
      ∑ a, ∑ b, dR r a b * s r a * s r b + 2 * ∑ a, ∑ b, R r a b * s r a * ∑ j, F b j * w r j := by
    have a : ∑ a, ∑ b, R r a b * (∑ j, F a j * w r j) * s r b = ∑ a, ∑ b, R r a b * s r a * ∑ j, F b j * w r j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sR j i]; ring
    have c : ∑ a, ∑ b, ((dR r a b * s r a + R r a b * ∑ j, F a j * w r j) * s r b + R r a b * s r a * ∑ j, F b j * w r j) =
        ∑ a, ∑ b, dR r a b * s r a * s r b + ∑ a, ∑ b, R r a b * (∑ j, F a j * w r j) * s r b + ∑ a, ∑ b, R r a b * s r a * ∑ j, F b j * w r j := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [c, a]; ring
  rw [e1, e2, e3]; unfold dvf; field_simp; ring

/-- **the matrix inequality of one point** gives running cost + derivative of the value function ≥ 0 -/
theorem vf_point {κ : ι → ℝ} (hκ : ∀ i, 0 < κ i) {r : ℝ} {P dP M : ι → ι → ℝ} {Q dQ : ι → σ → ℝ} {R dR : σ → σ → ℝ} {F : σ → ι → ℝ} {p w : ι → ℝ} {s : σ → ℝ}
    (h : 0 ≤ ∑ i, ∑ j, M i j * w i * w j + r⁻¹ * ∑ i, ∑ j, dP i j * w i * w j + r⁻¹ ^ 2 * ∑ i, ∑ j, P i j * w i * w j +
      2 * ∑ i, ∑ a, dQ i a * w i * s a + 2 * r⁻¹ * ∑ i, ∑ a, Q i a * w i * s a + 2 * ∑ i, ∑ a, Q i a * w i * ∑ j, F a j * w j +
      ∑ a, ∑ b, dR a b * s a * s b + 2 * ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j - ∑ i, (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) ^ 2 / κ i) :
    0 ≤ ∑ i, κ i * p i ^ 2 + ∑ i, ∑ j, M i j * w i * w j + dvf r P dP Q dQ R dR F p w s := by
  have k := ctrl (p := p) (β := fun i => r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) hκ
  have e : 2 * ∑ i, p i * (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) = 2 * r⁻¹ * ∑ i, p i * ∑ j, P i j * w j + 2 * ∑ i, p i * ∑ a, Q i a * s a := by
    have a : ∑ i, p i * (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) = r⁻¹ * ∑ i, p i * ∑ j, P i j * w j + ∑ i, p i * ∑ a, Q i a * s a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [a]; ring
  rw [e] at k
  unfold dvf
  linarith

end HR

#print axioms HR.vf_deriv
#print axioms HR.vf_point
