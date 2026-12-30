import W_N
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### interpolation of the integrated energy, of rank-one terms and of linear terms -/

/-- **integrated energy at a distance between two others** -/
theorem int_interp {D D1 D2 : RD} {F : Fs} (h : F.C1) {y y1 y2 θ T : ℝ} (hy : 0 < y) (h1 : 0 < y1) (h2 : 0 < y2) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (hT : 0 ≤ T)
    (B : ∀ s ∈ Ioo 0 T, Btw D D1 D2 y y1 y2 θ s) (cg1 : ∀ᵐ s, s ∈ Ioo 0 T → Continuous (D1.g (y1 * s)) ∧ Continuous (D2.g (y2 * s)))
    (i0 : IntervalIntegrable (D.den F) volume 0 (y * T)) (i1 : IntervalIntegrable (D1.den (F.dil (y / y1))) volume 0 (y1 * T))
    (i2 : IntervalIntegrable (D2.den (F.dil (y / y2))) volume 0 (y2 * T)) :
    (1 - θ) * (y1⁻¹ * ∫ r in (0 : ℝ)..(y1 * T), D1.den (F.dil (y / y1)) r) + θ * (y2⁻¹ * ∫ r in (0 : ℝ)..(y2 * T), D2.den (F.dil (y / y2)) r) ≤ y⁻¹ * ∫ r in (0 : ℝ)..(y * T), D.den F r := by
  have cv : ∀ {f : ℝ → ℝ} {c : ℝ}, 0 < c → c⁻¹ * ∫ r in (0 : ℝ)..(c * T), f r = ∫ s in (0 : ℝ)..T, f (c * s) := fun {f c} hc => by
    rw [intervalIntegral.integral_comp_mul_left _ hc.ne', mul_zero, smul_eq_mul]
  have ci : ∀ {f : ℝ → ℝ} {c : ℝ}, 0 < c → IntervalIntegrable f volume 0 (c * T) → IntervalIntegrable (fun s => f (c * s)) volume 0 T := fun {f c} hc hf => by
    have := hf.comp_mul_left (c := c)
    simpa [mul_div_cancel_left₀ _ hc.ne'] using this
  rw [cv hy, cv h1, cv h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((ci h1 i1).const_mul _) ((ci h2 i2).const_mul _)]
  refine intervalIntegral.integral_mono_ae_restrict hT (((ci h1 i1).const_mul _).add ((ci h2 i2).const_mul _)) (ci hy i0) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have n0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
  have nT : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [cg1, n0, nT] with s hs a0 aT hI
  have hs' : s ∈ Ioo 0 T := ⟨lt_of_le_of_ne hI.1 (Ne.symm a0), lt_of_le_of_ne hI.2 aT⟩
  exact den_interp h hy h1 h2 hs'.1 t0 t1 (B s hs') (hs hs').1 (hs hs').2

/-- bilinear terms: loss of the interpolation, with the errors `d` (first difference) and `e` (second order) -/
lemma form_interp {K : Type*} [Fintype K] (β : K → K → ℝ) {b : ℝ} (hb : ∀ z : K → ℂ, |∑ i, ∑ j, β i j * (conj (z i) * z j).re| ≤ b * ∑ i, ‖z i‖ ^ 2) (sβ : ∀ i j, β i j = β j i) (b0 : 0 ≤ b)
    {θ η : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (hη : 0 < η) (l l1 l2 : K → ℂ) :
    (1 - θ) * (∑ i, ∑ j, β i j * (conj (l1 i) * l1 j).re) + θ * (∑ i, ∑ j, β i j * (conj (l2 i) * l2 j).re) -
        (b / 4 * ∑ i, ‖l1 i - l2 i‖ ^ 2 + b * η * ∑ i, ‖(1 - θ) * l1 i + θ * l2 i‖ ^ 2 + b * (1 + η⁻¹) * ∑ i, ‖l i - ((1 - θ) * l1 i + θ * l2 i)‖ ^ 2) ≤
      ∑ i, ∑ j, β i j * (conj (l i) * l j).re := by
  set m : K → ℂ := fun i => (1 - θ) * l1 i + θ * l2 i with hm
  set q : (K → ℂ) → ℝ := fun z => ∑ i, ∑ j, β i j * (conj (z i) * z j).re with hq
  -- the exact identity for the mean value
  have e1 : (1 - θ) * q l1 + θ * q l2 - θ * (1 - θ) * q (fun i => l1 i - l2 i) = q m := by
    simp only [hq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    -- symmetric double sums
    have sw : ∑ i, ∑ j, β i j * (conj (l1 i) * l2 j).re = ∑ i, ∑ j, β i j * (conj (l2 i) * l1 j).re := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [sβ j i]; congr 1; simp [Complex.mul_re]; ring
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hm, map_add, map_sub, map_mul, map_one, Complex.conj_ofReal]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  -- error of second order
  set d : K → ℂ := fun i => l i - m i with hd
  have e2 : ∀ i, l i = m i + d i := fun i => by simp only [hd]; ring
  set t := √η with ht
  have tp : 0 < t := Real.sqrt_pos.2 hη
  have t2 : t ^ 2 = η := Real.sq_sqrt hη.le
  have tr : t * t⁻¹ = 1 := mul_inv_cancel₀ tp.ne'
  have ti : t⁻¹ ^ 2 = η⁻¹ := by rw [inv_pow, t2]
  have pol : q l = q m + 1 / 2 * (q (fun i => (t : ℂ) * m i + ((t⁻¹ : ℝ) : ℂ) * d i) - q (fun i => (t : ℂ) * m i - ((t⁻¹ : ℝ) : ℂ) * d i)) + q d := by
    simp only [hq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [e2 i, e2 j]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-β i j * ((m i).re * (d j).re + (d i).re * (m j).re + (m i).im * (d j).im + (d i).im * (m j).im)) * tr
  have b1 := (abs_le.1 (hb fun i => l1 i - l2 i)).2
  have b2 := (abs_le.1 (hb fun i => (t : ℂ) * m i + ((t⁻¹ : ℝ) : ℂ) * d i)).1
  have b3 := (abs_le.1 (hb fun i => (t : ℂ) * m i - ((t⁻¹ : ℝ) : ℂ) * d i)).2
  have b4 := (abs_le.1 (hb d)).1
  have nn : ∑ i, ‖(t : ℂ) * m i + ((t⁻¹ : ℝ) : ℂ) * d i‖ ^ 2 + ∑ i, ‖(t : ℂ) * m i - ((t⁻¹ : ℝ) : ℂ) * d i‖ ^ 2 = 2 * (η * ∑ i, ‖m i‖ ^ 2 + η⁻¹ * ∑ i, ‖d i‖ ^ 2) := by
    rw [← ti, ← t2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  set nd := ∑ i, ‖d i‖ ^ 2 with hnd
  set nm := ∑ i, ‖m i‖ ^ 2 with hnm
  set n12 := ∑ i, ‖l1 i - l2 i‖ ^ 2 with hn
  have p12 : 0 ≤ n12 := Finset.sum_nonneg fun i _ => by positivity
  have th : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have th0 : 0 ≤ θ * (1 - θ) := mul_nonneg t0 (by linarith)
  have a1 : θ * (1 - θ) * q (fun i => l1 i - l2 i) ≤ b / 4 * n12 := by
    calc θ * (1 - θ) * q (fun i => l1 i - l2 i) ≤ θ * (1 - θ) * (b * n12) := mul_le_mul_of_nonneg_left b1 th0
      _ ≤ 1 / 4 * (b * n12) := mul_le_mul_of_nonneg_right th (mul_nonneg b0 p12)
      _ = b / 4 * n12 := by ring
  have a2 := congrArg (fun z => b * z) nn
  simp only [mul_add] at a2
  show (1 - θ) * q l1 + θ * q l2 - (b / 4 * n12 + b * η * nm + b * (1 + η⁻¹) * nd) ≤ q l
  rw [pol]
  have a3 : (1 - θ) * q l1 + θ * q l2 ≤ q m + b / 4 * n12 := by linarith
  have a4 : b * (1 + η⁻¹) * nd = b * nd + b * (η⁻¹ * nd) := by ring
  have a5 : b * η * nm = b * (η * nm) := by ring
  rw [a4, a5]
  simp only [hq] at b2 b3 b4 a3 ⊢
  linarith


end HR

#print axioms HR.int_interp
#print axioms HR.form_interp
