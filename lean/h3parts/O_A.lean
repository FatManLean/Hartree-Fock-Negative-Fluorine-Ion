import Mathlib
open Finset
open scoped ComplexConjugate

/-! ### the cost for every orientation of the missing orbital
`V i s` are the coefficients of the hole: axis `i`, spin `s`.  A cost that is a combination of the seven invariants of degree (2,2) is determined by its values at three
references, and it is largest at one of two of them. -/
namespace HR
noncomputable section
variable (V : Fin 3 → Fin 2 → ℂ)

lemma n2 (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
lemma n4 (z : ℂ) : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [← n2]; ring
/-- norm squared -/
def oN : ℝ := ∑ i, ∑ s, ‖V i s‖ ^ 2
/-- `x_i conj x_j + y_i conj y_j` -/
def oG (i j : Fin 3) : ℂ := ∑ s, V i s * conj (V j s)
/-- the minors of the coefficient matrix -/
def oM (i j : Fin 3) : ℂ := V i 0 * V j 1 - V j 0 * V i 1
/-- share of the circular orbital -/
def oB : ℝ := 4 * ((oG V 0 1).im ^ 2 + (oG V 0 2).im ^ 2 + (oG V 1 2).im ^ 2)
/-- share of the spin-entangled pair of orbitals -/
def oD : ℝ := 4 * (‖oM V 0 1‖ ^ 2 + ‖oM V 0 2‖ ^ 2 + ‖oM V 1 2‖ ^ 2)

/-- the seven invariants (sums over the orbits of the monomials of degree (2,2)) -/
def oO : Fin 7 → ℝ
  | 0 => ∑ i, ∑ s, ‖V i s‖ ^ 4
  | 1 => ∑ s, 2 * ((V 0 s * conj (V 1 s)) * (V 0 s * conj (V 1 s)) + (V 0 s * conj (V 2 s)) * (V 0 s * conj (V 2 s)) + (V 1 s * conj (V 2 s)) * (V 1 s * conj (V 2 s))).re
  | 2 => ∑ i, ‖V i 0‖ ^ 2 * ‖V i 1‖ ^ 2
  | 3 => 2 * ((V 0 0 * conj (V 1 0)) * (V 0 1 * conj (V 1 1)) + (V 0 0 * conj (V 2 0)) * (V 0 1 * conj (V 2 1)) + (V 1 0 * conj (V 2 0)) * (V 1 1 * conj (V 2 1))).re
  | 4 => ∑ s, (‖V 0 s‖ ^ 2 * ‖V 1 s‖ ^ 2 + ‖V 0 s‖ ^ 2 * ‖V 2 s‖ ^ 2 + ‖V 1 s‖ ^ 2 * ‖V 2 s‖ ^ 2)
  | 5 => ‖V 0 0‖ ^ 2 * ‖V 1 1‖ ^ 2 + ‖V 1 0‖ ^ 2 * ‖V 0 1‖ ^ 2 + (‖V 0 0‖ ^ 2 * ‖V 2 1‖ ^ 2 + ‖V 2 0‖ ^ 2 * ‖V 0 1‖ ^ 2) + (‖V 1 0‖ ^ 2 * ‖V 2 1‖ ^ 2 + ‖V 2 0‖ ^ 2 * ‖V 1 1‖ ^ 2)
  | 6 => 2 * ((V 0 0 * conj (V 1 0)) * conj (V 0 1 * conj (V 1 1)) + (V 0 0 * conj (V 2 0)) * conj (V 0 1 * conj (V 2 1)) + (V 1 0 * conj (V 2 0)) * conj (V 1 1 * conj (V 2 1))).re

lemma o_sq : oN V ^ 2 = oO V 0 + 2 * oO V 2 + 2 * oO V 4 + 2 * oO V 5 := by
  simp only [oN, oO, Fin.sum_univ_three, Fin.sum_univ_two]; ring
lemma o_B : oB V = -oO V 1 - 2 * oO V 3 + 2 * oO V 4 + 2 * oO V 6 := by
  simp only [oB, oG, oO, Fin.sum_univ_two, n2, n4, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
  ring
lemma o_D : oD V = 4 * (oO V 5 - oO V 6) := by
  simp only [oD, oM, oO, n2, n4, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring
lemma o_B0 : 0 ≤ oB V := by unfold oB; positivity
lemma o_D0 : 0 ≤ oD V := by unfold oD; positivity
/-- the share of the entangled pair is at most one: `D = 4 det (V* V)` -/
lemma o_D1 : oD V ≤ oN V ^ 2 := by
  have e : oN V ^ 2 - oD V = ((∑ i, ‖V i 0‖ ^ 2) - ∑ i, ‖V i 1‖ ^ 2) ^ 2 + 4 * ‖∑ i, V i 0 * conj (V i 1)‖ ^ 2 := by
    simp only [oN, oD, oM, Fin.sum_univ_three, Fin.sum_univ_two, n2, n4, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have : 0 ≤ oN V ^ 2 - oD V := by rw [e]; positivity
  linarith
/-- the share of the circular orbital is at most one -/
lemma o_B1 : oB V ≤ oN V ^ 2 := by
  have e : oN V ^ 2 - oB V = ∑ s, ∑ t, ‖∑ i, V i s * V i t‖ ^ 2 + oD V / 2 := by
    simp only [oN, oB, oG, oD, oM, Fin.sum_univ_three, Fin.sum_univ_two, n2, n4, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  have : 0 ≤ oN V ^ 2 - oB V := by rw [e]; have := o_D0 V; positivity
  linarith

/-- matrices with two rows given -/
def oV (a b c d : ℂ) : Fin 3 → Fin 2 → ℂ := ![![a, b], ![c, d], ![0, 0]]
lemma o_val (F : (Fin 3 → Fin 2 → ℂ) → ℝ) (k : Fin 7 → ℝ) (hF : ∀ V, F V = ∑ n, k n * oO V n) :
    F (oV 1 0 0 0) = k 0 ∧ F (oV 1 1 0 0) = 2 * k 0 + k 2 ∧ F (oV 1 0 1 0) = 2 * k 0 + 2 * k 1 + k 4 ∧ F (oV 1 0 Complex.I 0) = 2 * k 0 - 2 * k 1 + k 4 ∧ F (oV 1 0 0 1) = 2 * k 0 + k 5 ∧
      F (oV 1 1 1 (-1)) = 4 * k 0 + 4 * k 1 + 2 * k 2 - 2 * k 3 + 2 * k 4 + 2 * k 5 - 2 * k 6 ∧ F (oV 1 1 Complex.I Complex.I) = 4 * k 0 - 4 * k 1 + 2 * k 2 - 2 * k 3 * (-1) * (-1) + 2 * k 4 + 2 * k 5 + 2 * k 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [hF, Fin.sum_univ_seven]
    simp [oO, oV, Fin.sum_univ_three, Fin.sum_univ_two, pow_two]
    try ring

/-- **every orientation from three.**  A combination of the invariants that has the same value at orientations related by rotations of space and of spin is given by its values
`R` (one real orbital), `C` (circular orbital) and `M` (two real orbitals with opposite spins). -/
theorem orient {F : (Fin 3 → Fin 2 → ℂ) → ℝ} {k : Fin 7 → ℝ} (hF : ∀ V, F V = ∑ n, k n * oO V n) {R C M : ℝ} (h0 : F (oV 1 0 0 0) = R) (h1 : F (oV 1 1 0 0) = 4 * R) (h2 : F (oV 1 0 1 0) = 4 * R)
    (h3 : F (oV 1 0 Complex.I 0) = 4 * C) (h4 : F (oV 1 0 0 1) = 4 * M) (h5 : F (oV 1 1 1 (-1)) = 16 * M) (h6 : F (oV 1 1 Complex.I Complex.I) = 16 * C) :
    F V = R * oN V ^ 2 + (C - R) * oB V + (M - R) * oD V := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := o_val F k hF
  rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3; rw [h4] at e4; rw [h5] at e5; rw [h6] at e6
  have a0 : k 0 = R := e0.symm
  have a1 : k 1 = R - C := by linarith
  have a2 : k 2 = 2 * R := by linarith
  have a4 : k 4 = 2 * C := by linarith
  have a5 : k 5 = 4 * M - 2 * R := by linarith
  have a3 : k 3 = 2 * (R - C) := by linarith
  have a6 : k 6 = 2 * R + 2 * C - 4 * M := by linarith
  rw [hF, Fin.sum_univ_seven, a0, a1, a2, a3, a4, a5, a6, o_sq, o_B, o_D]; ring
/-- the largest cost, with an allowance `E` if `C` is not known to lie below `R` -/
theorem orient_le {R C M U E : ℝ} (hN : oN V = 1) (hR : R ≤ U) (hM : M ≤ U) (hE : 0 ≤ E) (hC : C - R ≤ E) : R * oN V ^ 2 + (C - R) * oB V + (M - R) * oD V ≤ U + E := by
  have b0 := o_B0 V; have b1 := o_B1 V; have d0 := o_D0 V; have d1 := o_D1 V
  rw [hN, one_pow] at b1 d1 ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hC) b0, mul_nonneg hE (sub_nonneg.2 b1), mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 d1), mul_nonneg (sub_nonneg.2 hM) d0]
end
end HR
#print axioms HR.orient
#print axioms HR.orient_le
