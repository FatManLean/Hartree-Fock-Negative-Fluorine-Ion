import W_O
import Z_B
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e hardy)

/-! ### a vector field that points away from the charge -/

lemma e_apply (α i : Fin 3) : (e α : E3) i = if i = α then 1 else 0 := by simp [e, Pi.single_apply]
lemma inner_e (x : E3) (α : Fin 3) : inner ℝ x (e α) = x α := by simp [e, PiLp.inner_apply, Pi.single_apply]
lemma sum_sq_co (x : E3) : ∑ α, x α ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

lemma norm_fd {x : E3} (hx : x ≠ 0) : HasFDerivAt (fun x : E3 => ‖x‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 n0)
  have e1 : (fun x : E3 => √(‖x‖ ^ 2)) = fun x => ‖x‖ := by funext z; exact Real.sqrt_sq (norm_nonneg z)
  rw [e1, Real.sqrt_sq (norm_nonneg x)] at h
  refine h.congr_fderiv ?_
  ext v; simp; field_simp

/-- radial cutoff functions as functions on space -/
lemma rad_c1 {al : ℝ → ℝ} (cal : ContDiff ℝ 1 al) {t1 : ℝ} (h1 : 0 < t1) (z : ∀ r ≤ t1, al r = 0) :
    ContDiff ℝ 1 (fun x : E3 => al ‖x‖) ∧ ∀ x α, fderiv ℝ (fun x : E3 => al ‖x‖) x (e α) = deriv al ‖x‖ * (x α / ‖x‖) := by
  have loc : ∀ x : E3, ‖x‖ < t1 → (fun x : E3 => al ‖x‖) =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with w hw
    exact z _ (le_of_lt hw)
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < t1
    · exact contDiffAt_const.congr_of_eventuallyEq (loc x hx)
    · have x0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; exact hx h1
      exact cal.contDiffAt.comp x (contDiffAt_norm ℝ x0)
  · intro x α
    by_cases hx : ‖x‖ < t1
    · rw [(loc x hx).fderiv_eq]
      have : deriv al ‖x‖ = 0 := by
        have : al =ᶠ[𝓝 ‖x‖] fun _ => 0 := by filter_upwards [Iio_mem_nhds hx] with r hr; exact z r (le_of_lt hr)
        rw [this.deriv_eq]; simp
      rw [this]; simp
    · have x0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; exact hx h1
      have h := ((cal.differentiable one_ne_zero ‖x‖).hasDerivAt.comp_hasFDerivAt x (norm_fd x0)).fderiv
      have h' : fderiv ℝ (fun x : E3 => al ‖x‖) x = deriv al ‖x‖ • ‖x‖⁻¹ • innerSL ℝ x := h
      rw [h']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, inner_e]
      ring

/-- regularised distance -/
noncomputable def rh (p : E3) (ε : ℝ) (x : E3) : ℝ := √(‖x - p‖ ^ 2 + ε ^ 2)

section
variable (p : E3) {ε : ℝ} (hε : 0 < ε)
include hε

lemma rh_pos (x : E3) : 0 < rh p ε x := Real.sqrt_pos.2 (by positivity)
lemma rh_sq (x : E3) : rh p ε x ^ 2 = ‖x - p‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
lemma rh_fd (x : E3) : HasFDerivAt (rh p ε) ((rh p ε x)⁻¹ • innerSL ℝ (x - p)) x := by
  have h1 : HasFDerivAt (fun x : E3 => ‖x - p‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ (x - p)) x := by
    have := ((hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)).add_const (ε ^ 2)
    simpa using this
  have h := h1.sqrt (by positivity)
  refine h.congr_fderiv ?_
  ext v; simp [rh]; field_simp

lemma rh_c1 : ContDiff ℝ 1 (rh p ε) := by
  unfold rh
  exact ((contDiff_id.sub contDiff_const).norm_sq ℝ |>.add contDiff_const).sqrt fun x => by positivity

/-- components of the unit field -/
lemma nf_c1 (α : Fin 3) : ContDiff ℝ 1 fun x : E3 => (x α - p α) / rh p ε x :=
  (((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff).sub contDiff_const).div (rh_c1 p hε) fun x => (rh_pos p hε x).ne'

lemma nf_fd (α : Fin 3) (x : E3) : fderiv ℝ (fun x : E3 => (x α - p α) / rh p ε x) x (e α) = 1 / rh p ε x - (x α - p α) ^ 2 / rh p ε x ^ 3 := by
  have r0 := (rh_pos p hε x).ne'
  have h1 : HasFDerivAt (fun x : E3 => x α - p α) (EuclideanSpace.proj (𝕜 := ℝ) α : E3 →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.sub_const _
  have h := (h1.mul ((hasDerivAt_inv r0).comp_hasFDerivAt x (rh_fd p hε x))).fderiv
  have e1 : (fun x : E3 => (x α - p α) / rh p ε x) = fun x => (x α - p α) * (rh p ε x)⁻¹ := by funext x; rw [div_eq_mul_inv]
  rw [e1]
  have h' : fderiv ℝ (fun x : E3 => (x α - p α) * (rh p ε x)⁻¹) x = _ := h
  rw [h']
  have i1 : inner ℝ (x - p) (e α) = x α - p α := by rw [inner_e]; simp
  have p1 : (EuclideanSpace.proj (𝕜 := ℝ) α : E3 →L[ℝ] ℝ) (e α) = 1 := by show (e α : E3) α = 1; rw [e_apply, if_pos rfl]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply, i1, p1, Function.comp_apply]
  field_simp; ring

lemma nf_le (α : Fin 3) (x : E3) : |(x α - p α) / rh p ε x| ≤ 1 := by
  have r0 := rh_pos p hε x
  rw [abs_div, abs_of_pos r0, div_le_one r0]
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun α => (x - p) α ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ α)
  rw [sum_sq_co] at this
  have e2 : (x - p) α = x α - p α := by simp
  rw [e2] at this
  nlinarith [sq_nonneg ε]

lemma nf_sum (x : E3) : ∑ α, ((x α - p α) / rh p ε x) ^ 2 ≤ 1 ∧ ∑ α, (1 / rh p ε x - (x α - p α) ^ 2 / rh p ε x ^ 3) ≥ 2 / rh p ε x := by
  have r0 := rh_pos p hε x
  have s : ∑ α, (x α - p α) ^ 2 = ‖x - p‖ ^ 2 := by rw [← sum_sq_co]; exact Finset.sum_congr rfl fun i _ => by simp
  have q := rh_sq p hε x
  constructor
  · simp only [div_pow]
    rw [← Finset.sum_div, s, div_le_one (by positivity), q]; nlinarith [sq_nonneg ε]
  · have s' : ∑ α, (x α - p α) ^ 2 / rh p ε x ^ 3 = ‖x - p‖ ^ 2 / rh p ε x ^ 3 := by rw [← Finset.sum_div, s]
    rw [Finset.sum_sub_distrib, s']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ‖x - p‖ ^ 2 / rh p ε x ^ 3 ≤ 1 / rh p ε x := by
      rw [div_le_div_iff₀ (by positivity) r0]
      have : ‖x - p‖ ^ 2 ≤ rh p ε x ^ 2 := by rw [q]; nlinarith [sq_nonneg ε]
      nlinarith
    push_cast
    have e3 : (3 : ℝ) * (1 / rh p ε x) - 2 / rh p ε x = 1 / rh p ε x := by ring
    linarith
end

end HR

namespace HR
open HE (pd e hardy)

lemma inv_int {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) (p : E3) : Integrable fun x : E3 => ‖u x‖ ^ 2 / ‖x - p‖ := by
  have H := c1_h1 cu su
  have h1 := HE.sq_int H.1
  have h2 := (hardy H p).1
  refine (h1.add h2).mono ?_ (Eventually.of_forall fun x => ?_)
  · exact ((cu.continuous.norm.pow 2).measurable.div (by fun_prop : Measurable fun x : E3 => ‖x - p‖)).aestronglyMeasurable
  · simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    rcases (norm_nonneg (x - p)).eq_or_lt with h | h
    · rw [← h]; simp
    · have : ‖u x‖ ^ 2 / ‖x - p‖ = ‖u x‖ ^ 2 * (1 / ‖x - p‖) := by ring
      have h3 : ‖u x‖ ^ 2 + ‖u x‖ ^ 2 / ‖x - p‖ ^ 2 = ‖u x‖ ^ 2 * (1 + (1 / ‖x - p‖) ^ 2) := by field_simp
      rw [this, h3]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 / ‖x - p‖ - 1), sq_nonneg (1 / ‖x - p‖)]) (by positivity)

/-- **the vector-field inequality for a point charge** -/
theorem field_point {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) (p : E3) {al : ℝ → ℝ} (cal : ContDiff ℝ 1 al) {t1 B : ℝ} (h1 : 0 < t1) (z : ∀ r ≤ t1, al r = 0)
    (b0 : ∀ r, 0 ≤ al r ∧ al r ≤ 1) (bd : ∀ r, |deriv al r| ≤ B) {a : ℝ → ℝ} (ma : Measurable a) {a0 a1 : ℝ} (h : 0 < a0) (ha : ∀ r, a0 ≤ a r ∧ a r ≤ a1) :
    ∫ x, (al ‖x‖ / (2 * ‖x - p‖) + 1 / 4 * (deriv al ‖x‖ * ∑ α, x α / ‖x‖ * ((x α - p α) / ‖x - p‖)) - al ‖x‖ ^ 2 / (8 * a ‖x‖)) * ‖u x‖ ^ 2 ≤
      ∫ x, a ‖x‖ / 2 * ∑ α, ‖pd u α x‖ ^ 2 := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bd 0)
  obtain ⟨c1, fd⟩ := rad_c1 cal h1 z
  have H := c1_h1 cu su
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ep : ∀ n, 0 < ε n := fun n => by positivity
  have e0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the regularised lower potential
  let low : ℕ → E3 → ℝ := fun n x => al ‖x‖ / (2 * rh p (ε n) x) + 1 / 4 * (deriv al ‖x‖ * ∑ α, x α / ‖x‖ * ((x α - p α) / rh p (ε n) x)) - al ‖x‖ ^ 2 / (8 * a ‖x‖)
  have xb : ∀ (x : E3) α, |x α / ‖x‖| ≤ 1 := fun x α => by
    rw [abs_div, abs_norm]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    have := Finset.single_le_sum (f := fun α => x α ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ α)
    rw [sum_sq_co] at this
    exact Real.sqrt_sq (norm_nonneg x) ▸ Real.abs_le_sqrt this
  have iu := HE.sq_int H.1
  have ap : ∀ r, 0 < a r := fun r => h.trans_le (ha r).1
  have mx : ∀ α : Fin 3, Measurable fun x : E3 => x α := fun α => (EuclideanSpace.proj (𝕜 := ℝ) α : E3 →L[ℝ] ℝ).continuous.measurable
  have mal : Measurable fun x : E3 => al ‖x‖ := c1.continuous.measurable
  have mda : Measurable fun x : E3 => deriv al ‖x‖ := (cal.continuous_deriv le_rfl).measurable.comp measurable_norm
  have maa : Measurable fun x : E3 => a ‖x‖ := ma.comp measurable_norm
  have q0 : ∀ x : E3, 0 ≤ al ‖x‖ ^ 2 / (8 * a ‖x‖) ∧ al ‖x‖ ^ 2 / (8 * a ‖x‖) ≤ 1 / (8 * a0) := fun x => by
    have := b0 ‖x‖
    exact ⟨div_nonneg (sq_nonneg _) (by linarith [ap ‖x‖]), div_le_div₀ zero_le_one (pow_le_one₀ this.1 this.2) (by positivity) (by linarith [(ha ‖x‖).1])⟩
  have mlow : ∀ n, Measurable (low n) := fun n => by
    have mr : Measurable (rh p (ε n)) := (rh_c1 p (ep n)).continuous.measurable
    exact ((mal.div (mr.const_mul 2)).add ((mda.mul (Finset.measurable_fun_sum _ fun α _ => ((mx α).div measurable_norm).mul (((mx α).sub_const _).div mr))).const_mul _)).sub
      ((mal.pow_const 2).div (maa.const_mul 8))
  have sb : ∀ (x : E3) (v : Fin 3 → ℝ), (∀ α, |v α| ≤ 1) → |deriv al ‖x‖ * ∑ α, x α / ‖x‖ * v α| ≤ 3 * B := fun x v hv => by
    rw [abs_mul]
    have : |∑ α, x α / ‖x‖ * v α| ≤ 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ α, |x α / ‖x‖ * v α| ≤ ∑ _α : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun α _ => by
            rw [abs_mul]; exact mul_le_one₀ (xb x α) (abs_nonneg _) (hv α)
        _ = 3 := by simp
    calc |deriv al ‖x‖| * |∑ α, x α / ‖x‖ * v α| ≤ B * 3 := mul_le_mul (bd _) this (abs_nonneg _) B0
      _ = 3 * B := by ring
  -- one regularisation
  have step : ∀ n, ∫ x, low n x * ‖u x‖ ^ 2 ≤ ∫ x, a ‖x‖ / 2 * ∑ α, ‖pd u α x‖ ^ 2 := by
    intro n
    let A : Fin 3 → E3 → ℝ := fun α x => al ‖x‖ * ((x α - p α) / rh p (ε n) x) * (1 / 2)
    have cA : ∀ α, ContDiff ℝ 1 (A α) := fun α => (c1.mul (nf_c1 p (ep n) α)).mul contDiff_const
    have dA : ∀ α x, fderiv ℝ (A α) x (e α) = (deriv al ‖x‖ * (x α / ‖x‖) * ((x α - p α) / rh p (ε n) x) + al ‖x‖ * (1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3)) * (1 / 2) := fun α x => by
      have g1 := (c1.differentiable one_ne_zero x).hasFDerivAt
      have g2 := ((nf_c1 p (ep n) α).differentiable one_ne_zero x).hasFDerivAt
      have g := ((g1.mul g2).mul_const (1 / 2 : ℝ)).fderiv
      have g' : fderiv ℝ (A α) x = _ := g
      rw [g']
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, fd, nf_fd p (ep n)]
      ring
    have ri : ∀ x, 1 / rh p (ε n) x ≤ 1 / ε n := fun x => by
      refine one_div_le_one_div_of_le (ep n) ?_
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x - p‖])
    have d3 : ∀ x α, |1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3| ≤ 1 / ε n := fun x α => by
      have r0 := rh_pos p (ep n) x
      have t : (x α - p α) ^ 2 / rh p (ε n) x ^ 3 = ((x α - p α) / rh p (ε n) x) ^ 2 * (1 / rh p (ε n) x) := by field_simp
      have t1 : ((x α - p α) / rh p (ε n) x) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (nf_le p (ep n) α x)
      have t0 : 0 ≤ ((x α - p α) / rh p (ε n) x) ^ 2 := sq_nonneg _
      have t2 : 0 < 1 / rh p (ε n) x := by positivity
      rw [t, abs_le]
      constructor <;> nlinarith [ri x]
    have sdD : ∀ α x, |fderiv ℝ (A α) x (e α)| ≤ 1 + B + 1 / ε n := fun α x => by
      rw [dA]
      have h0 := b0 ‖x‖
      have k1 : |deriv al ‖x‖ * (x α / ‖x‖) * ((x α - p α) / rh p (ε n) x)| ≤ B := by
        rw [abs_mul, abs_mul]
        calc |deriv al ‖x‖| * |x α / ‖x‖| * |(x α - p α) / rh p (ε n) x| ≤ B * 1 * 1 :=
              mul_le_mul (mul_le_mul (bd _) (xb x α) (abs_nonneg _) B0) (nf_le p (ep n) α x) (abs_nonneg _) (by linarith)
          _ = B := by ring
      have k2 : |al ‖x‖ * (1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3)| ≤ 1 / ε n := by
        rw [abs_mul, abs_of_nonneg h0.1]
        calc al ‖x‖ * |1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3| ≤ 1 * (1 / ε n) := mul_le_mul h0.2 (d3 x α) (abs_nonneg _) zero_le_one
          _ = 1 / ε n := one_mul _
      have q : 0 < 1 / ε n := by have := ep n; positivity
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := abs_add_le (deriv al ‖x‖ * (x α / ‖x‖) * ((x α - p α) / rh p (ε n) x)) (al ‖x‖ * (1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3))
      linarith
    have F := field (A := A) (B := 1 + B + 1 / ε n) (a := fun x => a ‖x‖) (a0 := a0) (a1 := a1) H cA (fun α x => ?_) (fun α x => ?_) maa h (fun x => ha ‖x‖)
    · refine le_trans ?_ F
      -- compare the potentials
      have lp : ∀ x, low n x ≤ pot A (fun x => a ‖x‖) x := fun x => by
        have r0 := rh_pos p (ep n) x
        obtain ⟨s1, s2⟩ := nf_sum p (ep n) x
        have al0 := (b0 ‖x‖).1
        unfold pot
        simp only [dA]
        have e1 : (∑ α, (deriv al ‖x‖ * (x α / ‖x‖) * ((x α - p α) / rh p (ε n) x) + al ‖x‖ * (1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3)) * (1 / 2)) / 2 =
            1 / 4 * (deriv al ‖x‖ * ∑ α, x α / ‖x‖ * ((x α - p α) / rh p (ε n) x)) + 1 / 4 * (al ‖x‖ * ∑ α, (1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3)) := by
          have h1 : ∑ α, deriv al ‖x‖ * (x α / ‖x‖) * ((x α - p α) / rh p (ε n) x) = deriv al ‖x‖ * ∑ α, x α / ‖x‖ * ((x α - p α) / rh p (ε n) x) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
          have h2 : ∑ α, al ‖x‖ * (1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3) = al ‖x‖ * ∑ α, (1 / rh p (ε n) x - (x α - p α) ^ 2 / rh p (ε n) x ^ 3) := by rw [Finset.mul_sum]
          rw [← Finset.sum_mul, Finset.sum_add_distrib, h1, h2]; ring
        have e2 : (∑ α, A α x ^ 2) / (2 * a ‖x‖) = al ‖x‖ ^ 2 / (8 * a ‖x‖) * ∑ α, ((x α - p α) / rh p (ε n) x) ^ 2 := by
          simp only [A]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun α _ => ?_
          have := (ap ‖x‖).ne'
          field_simp; ring
        rw [e1, e2]
        have k1 : al ‖x‖ / (2 * rh p (ε n) x) = 1 / 4 * (al ‖x‖ * (2 / rh p (ε n) x)) := by field_simp; ring
        have k2 := mul_le_mul_of_nonneg_left s2 al0
        have k3 := mul_le_mul_of_nonneg_left s1 (q0 x).1
        simp only [low]
        rw [k1]; linarith
      have cD : ∀ α, Measurable fun x => fderiv ℝ (A α) x (e α) := fun α => (((cA α).continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
      have mp : Measurable (pot A fun x => a ‖x‖) :=
        ((Finset.measurable_fun_sum _ fun α _ => cD α).div_const 2).sub ((Finset.measurable_fun_sum _ fun α _ => (cA α).continuous.measurable.pow_const 2).div (maa.const_mul 2))
      have np : ∀ α x, |A α x| ≤ 1 := fun α x => by
        have h0 := b0 ‖x‖
        simp only [A]
        rw [abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := nf_le p (ep n) α x
        nlinarith [mul_le_one₀ h0.2 (abs_nonneg _) this]
      have dD : ∀ α x, |fderiv ℝ (A α) x (e α)| ≤ 1 + B + 1 / ε n := fun α x => sdD α x
      have bp : ∀ x, |pot A (fun x => a ‖x‖) x| ≤ 3 * (1 + B + 1 / ε n) + 3 / (2 * a0) := fun x => by
        unfold pot
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_div, abs_two]
          have : |∑ α, fderiv ℝ (A α) x (e α)| ≤ 3 * (1 + B + 1 / ε n) := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => dD α x).trans (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; exact le_rfl))
          linarith [abs_nonneg (∑ α, fderiv ℝ (A α) x (e α))]
        · have s3 : ∑ α, A α x ^ 2 ≤ 3 := (Finset.sum_le_sum fun α _ => (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (np α x) : A α x ^ 2 ≤ 1)).trans (by simp)
          have s0 : 0 ≤ ∑ α, A α x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have a2 : 0 < 2 * a ‖x‖ := by linarith [ap ‖x‖]
          rw [abs_of_nonneg (div_nonneg s0 a2.le)]
          exact div_le_div₀ (by norm_num) s3 (by positivity) (by linarith [(ha ‖x‖).1])
      have bl : ∀ x, |low n x| ≤ 1 / ε n + 3 * B + 1 / (8 * a0) := fun x => by
        have r0 := rh_pos p (ep n) x
        have h0 := b0 ‖x‖
        have k1 : 0 ≤ al ‖x‖ / (2 * rh p (ε n) x) ∧ al ‖x‖ / (2 * rh p (ε n) x) ≤ 1 / ε n := by
          refine ⟨div_nonneg h0.1 (by positivity), le_trans ?_ (ri x)⟩
          exact div_le_div₀ zero_le_one h0.2 r0 (by linarith)
        have k2 := abs_le.1 (sb x (fun α => (x α - p α) / rh p (ε n) x) fun α => nf_le p (ep n) α x)
        have k3 := q0 x
        simp only [low]
        rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
      exact integral_mono (bmul iu (mlow n).aestronglyMeasurable bl) (bmul iu mp.aestronglyMeasurable bp) fun x => mul_le_mul_of_nonneg_right (lp x) (by positivity)
    · have h0 := b0 ‖x‖
      simp only [A]
      rw [abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := nf_le p (ep n) α x
      have q : 0 < 1 / ε n := by have := ep n; positivity
      nlinarith [mul_le_one₀ h0.2 (abs_nonneg _) this]
    · exact sdD α x
  -- the limit
  have lim : Tendsto (fun n => ∫ x, low n x * ‖u x‖ ^ 2) atTop (𝓝 (∫ x, (al ‖x‖ / (2 * ‖x - p‖) + 1 / 4 * (deriv al ‖x‖ * ∑ α, x α / ‖x‖ * ((x α - p α) / ‖x - p‖)) - al ‖x‖ ^ 2 / (8 * a ‖x‖)) * ‖u x‖ ^ 2)) := by
    have ne : ∀ᵐ x : E3, x ≠ p := by simp [ae_iff, measure_singleton]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ ^ 2 / ‖x - p‖ + (3 * B + 1 / (8 * a0)) * ‖u x‖ ^ 2) (fun n => ((mlow n).mul (cu.continuous.norm.pow 2).measurable).aestronglyMeasurable)
      ((inv_int cu su p).add (iu.const_mul _)) (fun n => ?_) ?_
    · filter_upwards [ne] with x hx
      have d0 : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
      have r1 : ‖x - p‖ ≤ rh p (ε n) x := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ε n)])
      have h0 := b0 ‖x‖
      have k1 : 0 ≤ al ‖x‖ / (2 * rh p (ε n) x) ∧ al ‖x‖ / (2 * rh p (ε n) x) ≤ 1 / ‖x - p‖ :=
        ⟨div_nonneg h0.1 (by linarith), div_le_div₀ zero_le_one h0.2 d0 (by linarith)⟩
      have k2 := abs_le.1 (sb x (fun α => (x α - p α) / rh p (ε n) x) fun α => nf_le p (ep n) α x)
      have k3 := q0 x
      have U : 0 ≤ ‖u x‖ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg U]
      have : |low n x| ≤ 1 / ‖x - p‖ + (3 * B + 1 / (8 * a0)) := by
        simp only [low]; rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]
      calc |low n x| * ‖u x‖ ^ 2 ≤ (1 / ‖x - p‖ + (3 * B + 1 / (8 * a0))) * ‖u x‖ ^ 2 := mul_le_mul_of_nonneg_right this U
        _ = _ := by ring
    · filter_upwards [ne] with x hx
      have d0 : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
      have tr : Tendsto (fun n => rh p (ε n) x) atTop (𝓝 ‖x - p‖) := by
        have : Tendsto (fun n => √(‖x - p‖ ^ 2 + ε n ^ 2)) atTop (𝓝 (√(‖x - p‖ ^ 2 + 0 ^ 2))) := (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.add (e0.pow 2))
        have e3 : √(‖x - p‖ ^ 2 + 0 ^ 2) = ‖x - p‖ := by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
        rw [e3] at this; exact this
      refine Tendsto.mul_const _ (Tendsto.sub_const (Tendsto.add (tendsto_const_nhds.div (tr.const_mul 2) (by positivity)) (Tendsto.const_mul _ (Tendsto.const_mul _ ?_))) _)
      exact tendsto_finsetSum _ fun α _ => Tendsto.const_mul _ (tendsto_const_nhds.div tr d0.ne')
  exact le_of_tendsto' lim step

end HR

#print axioms HR.field_point
