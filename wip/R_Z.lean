import R_Y
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-! ### Coulomb forms of continuous functions with compact support -/
namespace HR
open HE (pd e)
noncomputable section

/-- Coulomb form -/
def Cb (f g : E3 → ℂ) : ℂ := ∫ x, conj (f x) * Ph g x

section
variable {f g : E3 → ℂ} (cf : Continuous f) (sf : HasCompactSupport f) (cg : Continuous g) (sg' : HasCompactSupport g)

include cg sg' in
lemma ph_int (x : E3) : Integrable fun t => ‖x - t‖⁻¹ • g t := by
  have := sg'.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) li_inv cg x
  exact (this.comp_sub_left x).congr (Eventually.of_forall fun t => by simp)
include cg sg' in
lemma ph_cont : Continuous (Ph g) := sg'.continuous_convolution_right _ li_inv cg
include cf sf cg sg' in
lemma ph_sub : Ph (fun x => f x - g x) = fun x => Ph f x - Ph g x := by
  funext x
  have e : ∀ h : E3 → ℂ, Ph h x = ∫ t, ‖x - t‖⁻¹ • h t := fun h => cv_eq' _ h x
  rw [e, e, e, ← integral_sub (ph_int cf sf x) (ph_int cg sg' x)]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [smul_sub])
include cf sf cg sg' in
lemma cb_int : Integrable fun x => conj (f x) * Ph g x :=
  ((Complex.continuous_conj.comp cf).mul (ph_cont cg sg')).integrable_of_hasCompactSupport (sf.comp_left (g := conj) (map_zero _)).mul_right
include cf sf cg sg' in
lemma cb_prod : Integrable (fun p : E3 × E3 => conj (f p.1) * (‖p.1 - p.2‖⁻¹ • g p.2)) (volume.prod volume) := by
  obtain ⟨R1, h1⟩ := sf.isCompact.isBounded.subset_closedBall (0 : E3)
  obtain ⟨R2, h2⟩ := sg'.isCompact.isBounded.subset_closedBall (0 : E3)
  let k' : E3 → ℝ := (closedBall (0 : E3) (R1 + R2)).indicator fun x => ‖x‖⁻¹
  have ik : Integrable k' := (integrable_indicator_iff measurableSet_closedBall).2 (li_inv.integrableOn_isCompact (isCompact_closedBall _ _))
  have ig : Integrable g := cg.integrable_of_hasCompactSupport sg'
  have c := MeasureTheory.Integrable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip ig ik
  obtain ⟨B, hB⟩ := cf.bounded_above_of_compact_support sf
  have m := c.bdd_mul (c := B) (f := fun p : E3 × E3 => conj (f p.1)) ((Complex.continuous_conj.comp (cf.comp continuous_fst)).aestronglyMeasurable) (Eventually.of_forall fun p => by rw [RCLike.norm_conj]; exact hB _)
  refine m.congr (Eventually.of_forall fun p => ?_)
  show conj (f p.1) * (k' (p.1 - p.2) • g p.2) = conj (f p.1) * (‖p.1 - p.2‖⁻¹ • g p.2)
  by_cases q1 : f p.1 = 0
  · rw [q1]; simp
  by_cases q2 : g p.2 = 0
  · rw [q2]; simp
  have a1 := h1 (subset_tsupport _ q1)
  have a2 := h2 (subset_tsupport _ q2)
  rw [mem_closedBall_zero_iff] at a1 a2
  have : k' (p.1 - p.2) = ‖p.1 - p.2‖⁻¹ := indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact (norm_sub_le _ _).trans (add_le_add a1 a2)) _
  rw [this]
lemma cb_dbl (f g : E3 → ℂ) : Cb f g = ∫ x, ∫ t, conj (f x) * (‖x - t‖⁻¹ • g t) := by
  unfold Cb
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : Ph g x = ∫ t, ‖x - t‖⁻¹ • g t := cv_eq' _ g x
  simp only
  rw [e, integral_const_mul]
include cf sf cg sg' in
/-- symmetry -/
lemma cb_symm : Cb f g = conj (Cb g f) := by
  rw [cb_dbl, cb_dbl, integral_integral_swap (cb_prod cf sf cg sg'), ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_mul, Complex.conj_conj, Complex.real_smul, Complex.conj_ofReal]
  rw [norm_sub_rev]; ring
include cf sf cg sg' in
/-- completing the square -/
lemma cb_sq : (Cb g g).re - 2 * (Cb f g).re = -(Cb f f).re + (Cb (fun x => g x - f x) fun x => g x - f x).re := by
  have cd : Continuous fun x => g x - f x := cg.sub cf
  have sd : HasCompactSupport fun x => g x - f x := sg'.sub sf
  have e : Cb (fun x => g x - f x) (fun x => g x - f x) = Cb g g - Cb g f - Cb f g + Cb f f := by
    have i1 := cb_int cg sg' cg sg'
    have i2 := cb_int cg sg' cf sf
    have i3 := cb_int cf sf cg sg'
    have i4 := cb_int cf sf cf sf
    have h : Cb (fun x => g x - f x) (fun x => g x - f x) = ∫ x, (conj (g x) * Ph g x - conj (g x) * Ph f x - conj (f x) * Ph g x + conj (f x) * Ph f x) := by
      unfold Cb
      rw [ph_sub cg sg' cf sf]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [map_sub]; ring)
    rw [h, integral_add (f := fun x => conj (g x) * Ph g x - conj (g x) * Ph f x - conj (f x) * Ph g x) ((i1.sub i2).sub i3) i4, integral_sub (f := fun x => conj (g x) * Ph g x - conj (g x) * Ph f x) (i1.sub i2) i3, integral_sub i1 i2]
    rfl
  have s := cb_symm cg sg' cf sf
  rw [e]
  simp only [Complex.add_re, Complex.sub_re]
  rw [s, Complex.conj_re]; ring
end

/-- small functions have a small Coulomb energy -/
lemma cb_small (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : E3 → ℂ} {η : ℝ}, Continuous f → (∀ x, R < ‖x‖ → f x = 0) → (∀ x, ‖f x‖ ≤ η) → (Cb f f).re ≤ C * η ^ 2 := by
  let K := closedBall (0 : E3) (2 * R)
  set I := ∫ x in K, ‖x‖⁻¹ with hI
  have iI : IntegrableOn (fun x : E3 => ‖x‖⁻¹) K := li_inv.integrableOn_isCompact (isCompact_closedBall _ _)
  have I0 : 0 ≤ I := integral_nonneg fun x => by positivity
  set v := volume.real (closedBall (0 : E3) R) with hv
  refine ⟨v * I, mul_nonneg measureReal_nonneg I0, fun {f η} cf z hη => ?_⟩
  have η0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have sf : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x hx => by
    rw [mem_closedBall_zero_iff]; by_contra h; exact hx (z x (not_le.1 h))
  have b : ∀ x ∈ closedBall (0 : E3) R, ‖Ph f x‖ ≤ I * η := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    show ‖∫ t, ‖t‖⁻¹ • f (x - t)‖ ≤ _
    have e : ∫ t, ‖t‖⁻¹ • f (x - t) = ∫ t in K, ‖t‖⁻¹ • f (x - t) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      have : 2 * R < ‖t‖ := by have h : ¬ ‖t‖ ≤ 2 * R := fun h => ht (mem_closedBall_zero_iff.2 h)
                               exact not_le.1 h
      rw [z (x - t) (by have := norm_sub_norm_le t x; rw [norm_sub_rev] at this; linarith), smul_zero]
    rw [e, hI, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (iI.mul_const η) (Eventually.of_forall fun t => ?_)
    rw [norm_smul, norm_inv, norm_norm]
    exact mul_le_mul_of_nonneg_left (hη _) (by positivity)
  have e : Cb f f = ∫ x in closedBall (0 : E3) R, conj (f x) * Ph f x := by
    unfold Cb
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [z x (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h))]; simp
  refine (Complex.re_le_norm _).trans ?_
  rw [e]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := closedBall (0 : E3) R) (f := fun x => conj (f x) * Ph f x) (C := η * (I * η)) (isCompact_closedBall _ _).measure_lt_top fun x hx => by
    rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hη x) (b x hx) (norm_nonneg _) η0
  refine this.trans (le_of_eq ?_)
  rw [← hv]; ring
end
end HR
#print axioms HR.cb_sq
#print axioms HR.cb_small
