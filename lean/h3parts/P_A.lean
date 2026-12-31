import Q_K
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### dilation of the wave function -/
namespace HR
open HE (pd e)
noncomputable section

/-- the function `x ↦ u (l x)` -/
def dlt (u : E3 → ℂ) (l : ℝ) : E3 → ℂ := fun x => u (l • x)

lemma dlt_c1 {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (l : ℝ) : ContDiff ℝ 1 (dlt u l) := cu.comp (contDiff_const_smul l)
lemma dlt_out {u : E3 → ℂ} {R0 l : ℝ} (hl : 0 < l) (zu : ∀ x, R0 ≤ ‖x‖ → u x = 0) : ∀ x, R0 / l ≤ ‖x‖ → dlt u l x = 0 := fun x hx => zu _ (by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]; rw [div_le_iff₀ hl] at hx; linarith)
lemma fr3 : Module.finrank ℝ E3 = 3 := by simp

/-- substitution in an integral over space -/
lemma int_dl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F) {l : ℝ} (hl : 0 < l) : ∫ x, f (l • x) = (l⁻¹ ^ 3) • ∫ x, f x := by
  rw [Measure.integral_comp_smul, fr3, abs_of_pos (by positivity), inv_pow]
lemma int_dl2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F) {g : E3 → F} {l : ℝ} (hl : 0 < l) (c : ℝ) (h : ∀ x, g x = c • f (l • x)) : ∫ x, g x = (c * l⁻¹ ^ 3) • ∫ x, f x := by
  rw [integral_congr_ae (Eventually.of_forall h), integral_smul, int_dl f hl, smul_smul]
lemma smul_inv_norm {l : ℝ} (hl : 0 < l) (x : E3) : ‖l • x‖ / l = ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]; field_simp

lemma kin_dl {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {l : ℝ} (hl : 0 < l) : ∫ x, ∑ α, ‖pd (dlt u l) α x‖ ^ 2 = l⁻¹ * ∫ x, ∑ α, ‖pd u α x‖ ^ 2 := by
  rw [int_dl2 (fun x => ∑ α, ‖pd u α x‖ ^ 2) hl (l ^ 2) fun x => ?_, smul_eq_mul]
  · field_simp
  · rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold dlt; rw [pd_dil cu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma pot_dl (W : ℝ → ℝ) (u : E3 → ℂ) {l : ℝ} (hl : 0 < l) : ∫ x, W ‖x‖ * ‖dlt u l x‖ ^ 2 = l⁻¹ ^ 3 * ∫ x, W (‖x‖ / l) * ‖u x‖ ^ 2 := by
  rw [int_dl2 (fun x => W (‖x‖ / l) * ‖u x‖ ^ 2) hl 1 fun x => ?_, smul_eq_mul, one_mul]
  rw [smul_inv_norm hl, one_smul]; rfl
lemma pot_dl_int {W : ℝ → ℝ} {u : E3 → ℂ} {l : ℝ} (hl : 0 < l) (h : Integrable fun x => W (‖x‖ / l) * ‖u x‖ ^ 2) : Integrable fun x => W ‖x‖ * ‖dlt u l x‖ ^ 2 := by
  have e : (fun x => W ‖x‖ * ‖dlt u l x‖ ^ 2) = fun x => (fun x => W (‖x‖ / l) * ‖u x‖ ^ 2) (l • x) := by
    funext x
    show _ = W (‖l • x‖ / l) * ‖u (l • x)‖ ^ 2
    rw [smul_inv_norm hl]; rfl
  rw [e]; exact h.comp_smul hl.ne'

lemma pz_smul (l y : ℝ) : l • pz y = pz (l * y) := by
  unfold pz; ext i; fin_cases i <;> simp

lemma near_dl (u : E3 → ℂ) (y : ℝ) {l : ℝ} (hl : 0 < l) : ∫ x, ‖x - pz y‖⁻¹ * ‖dlt u l x‖ ^ 2 = l⁻¹ ^ 2 * ∫ x, ‖x - pz (l * y)‖⁻¹ * ‖u x‖ ^ 2 := by
  rw [int_dl2 (fun x => ‖x - pz (l * y)‖⁻¹ * ‖u x‖ ^ 2) hl l fun x => ?_, smul_eq_mul]
  · field_simp
  · rw [← pz_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_inv, smul_eq_mul]
    unfold dlt; field_simp

lemma ph_dl (f : E3 → ℂ) {l : ℝ} (hl : 0 < l) (x : E3) : Ph (dlt f l) x = (l⁻¹ ^ 2 : ℝ) • Ph f (l • x) := by
  have h : ∀ (g : E3 → ℂ) (x : E3), Ph g x = ∫ t, ‖x - t‖⁻¹ • g t := fun g x => cv_eq' _ g x
  rw [h, h, int_dl2 (fun t => ‖l • x - t‖⁻¹ • f t) hl l fun t => ?_]
  · congr 1; field_simp
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_inv, smul_smul]
    unfold dlt; congr 1; field_simp

lemma cb_dl (f g : E3 → ℂ) {l : ℝ} (hl : 0 < l) : Cb (dlt f l) (dlt g l) = (l⁻¹ ^ 5 : ℝ) • Cb f g := by
  unfold Cb
  rw [int_dl2 (fun x => conj (f x) * Ph g x) hl (l⁻¹ ^ 2) fun x => ?_]
  · congr 1; ring
  · rw [ph_dl g hl]; unfold dlt; rw [mul_smul_comm]

/-- exchange energy of a dilated function -/
lemma exq_dl (A : E3 → ℝ) (u : E3 → ℂ) {l : ℝ} (hl : 0 < l) : Exq A (dlt u l) = l⁻¹ ^ 5 * Exq (fun x => A (l⁻¹ • x)) u := by
  unfold Exq
  have e : (fun x => (A x : ℂ) * dlt u l x) = dlt (fun x => ((A (l⁻¹ • x) : ℝ) : ℂ) * u x) l := by
    funext x; unfold dlt; dsimp only; rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  rw [e, cb_dl _ _ hl, Complex.smul_re, smul_eq_mul]
end
end HR
#print axioms HR.near_dl
#print axioms HR.exq_dl
