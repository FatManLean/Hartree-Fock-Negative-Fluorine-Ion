import V_N
import V_R
open Finset

namespace HR

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

/-- **one point of one cell**: the scaled blocks are known up to small errors, rows are dominated by their diagonal -/
theorem point_ok [DecidableEq ι] [DecidableEq σ] {r r1 : ℝ} (hr : 0 < r) (hr1 : r ≤ r1) {κ : ι → ℝ} {M P dP : ι → ι → ℝ} {Q dQ : ι → σ → ℝ} {R dR : σ → σ → ℝ} {F : σ → ι → ℝ}
    {D' : ι → ι → ℝ} {G' : ι → σ → ℝ} {H' : σ → σ → ℝ} {eD gD cD : ι → ℝ} {eG gG eH cH : σ → ℝ} {eG' : ι → ℝ} {lam : ℝ} (hl : 0 < lam)
    (sD : ∀ i j, Dh r κ M P dP Q F i j = Dh r κ M P dP Q F j i) (sH : ∀ a b, Hh r κ Q dR a b = Hh r κ Q dR b a)
    (aD : ∀ i, ∑ j, |Dh r κ M P dP Q F i j - D' i j| ≤ eD i) (aG : ∀ i, ∑ a, |Gh r κ P Q dQ R F i a - G' i a| ≤ eG' i)
    (aG2 : ∀ a, ∑ i, |Gh r κ P Q dQ R F i a - G' i a| ≤ eG a) (aH : ∀ a, ∑ b, |Hh r κ Q dR a b - H' a b| ≤ eH a)
    (rD : ∀ i, cD i ≤ D' i i - ∑ j ∈ univ.erase i, |D' i j|) (rG : ∀ i, ∑ a, |G' i a| ≤ gD i) (rG2 : ∀ a, ∑ i, |G' i a| ≤ gG a)
    (rH : ∀ a, cH a ≤ H' a a - ∑ b ∈ univ.erase a, |H' a b|)
    (c1 : ∀ i, eD i + lam * (gD i + eG' i) ≤ cD i) (c2 : ∀ a, eH a + r1 * lam⁻¹ * (gG a + eG a) ≤ cH a) (w : ι → ℝ) (s : σ → ℝ) :
    0 ≤ ∑ i, ∑ j, M i j * w i * w j + r⁻¹ * ∑ i, ∑ j, dP i j * w i * w j + r⁻¹ ^ 2 * ∑ i, ∑ j, P i j * w i * w j +
      2 * ∑ i, ∑ a, dQ i a * w i * s a + 2 * r⁻¹ * ∑ i, ∑ a, Q i a * w i * s a + 2 * ∑ i, ∑ a, Q i a * w i * ∑ j, F a j * w j +
      ∑ a, ∑ b, dR a b * s a * s b + 2 * ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j - ∑ i, (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) ^ 2 / κ i := by
  have key := Dq_scaled hr.ne' κ M P dP Q dQ R dR F w s
  set D := Dh r κ M P dP Q F
  set G := Gh r κ P Q dQ R F
  set H := Hh r κ Q dR
  have r2 : 0 < r ^ 2 := by positivity
  have tri : ∀ x y : ℝ, |x| ≤ |y| + |x - y| := fun x y => by
    have := abs_add_le y (x - y); rwa [add_sub_cancel] at this
  have hG : ∀ i, ∑ a, |G i a| ≤ gD i + eG' i := fun i => by
    calc ∑ a, |G i a| ≤ ∑ a, (|G' i a| + |G i a - G' i a|) := Finset.sum_le_sum fun a _ => tri _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (rG i) (aG i)
  have hG2 : ∀ a, ∑ i, |G i a| ≤ gG a + eG a := fun a => by
    calc ∑ i, |G i a| ≤ ∑ i, (|G' i a| + |G i a - G' i a|) := Finset.sum_le_sum fun i _ => tri _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (rG2 a) (aG2 a)
  have hD : ∀ i, ∑ j ∈ univ.erase i, |D i j| + cD i - eD i ≤ D i i := fun i => by
    have h1 : ∑ j ∈ univ.erase i, |D i j| ≤ ∑ j ∈ univ.erase i, |D' i j| + ∑ j ∈ univ.erase i, |D i j - D' i j| := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => tri _ _
    have h2 := aD i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
    have h3 := neg_abs_le (D i i - D' i i)
    linarith [rD i]
  have hH : ∀ a, ∑ b ∈ univ.erase a, |H a b| + cH a - eH a ≤ H a a := fun i => by
    have h1 : ∑ j ∈ univ.erase i, |H i j| ≤ ∑ j ∈ univ.erase i, |H' i j| + ∑ j ∈ univ.erase i, |H i j - H' i j| := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => tri _ _
    have h2 := aH i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
    have h3 := neg_abs_le (H i i - H' i i)
    linarith [rH i]
  have g := gersh_two (D := D) (eD := fun i j => |D i j|) (G := G) (eG := fun i a => |G i a|) (H := fun a b => H a b / r) (eH := fun a b => |H a b| / r) (d := fun i => D i i)
    (h := fun a => H a a / r) hl (fun i => le_rfl) (fun i j _ => le_rfl) (fun i j => by show |D i j| = |D j i|; rw [sD i j]) (fun i a => le_rfl) (fun a => le_rfl)
    (fun a b _ => by rw [abs_div, abs_of_pos hr]) (fun a b => by show |H a b| / r = |H b a| / r; rw [sH a b])
    (fun i => by
      have := mul_le_mul_of_nonneg_left (hG i) hl.le
      linarith [hD i, c1 i])
    (fun a => by
      have g0 : 0 ≤ ∑ i, |G i a| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h1 : r * (lam⁻¹ * ∑ i, |G i a|) ≤ r1 * lam⁻¹ * (gG a + eG a) := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hr1 (inv_nonneg.2 hl.le)) (hG2 a) g0 (mul_nonneg (hr.le.trans hr1) (inv_nonneg.2 hl.le))
      rw [← Finset.sum_div, le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
      linarith [hH a, c2 a]) w (fun a => r * s a)
  have g' : 0 ≤ r ^ 2 * (∑ i, ∑ j, M i j * w i * w j + r⁻¹ * ∑ i, ∑ j, dP i j * w i * w j + r⁻¹ ^ 2 * ∑ i, ∑ j, P i j * w i * w j +
      2 * ∑ i, ∑ a, dQ i a * w i * s a + 2 * r⁻¹ * ∑ i, ∑ a, Q i a * w i * s a + 2 * ∑ i, ∑ a, Q i a * w i * ∑ j, F a j * w j +
      ∑ a, ∑ b, dR a b * s a * s b + 2 * ∑ a, ∑ b, R a b * s a * ∑ j, F b j * w j - ∑ i, (r⁻¹ * ∑ j, P i j * w j + ∑ a, Q i a * s a) ^ 2 / κ i) := by
    rw [key]; exact g
  exact nonneg_of_mul_nonneg_right g' r2

end HR

#print axioms HR.point_ok
