import W_P
import V_I
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e hardy)

/-! ### the vector-field step in radial form -/

/-- position of the charge on the third axis -/
noncomputable def pz (y : ℝ) : E3 := y • e 2

lemma dist_pz {y r : ℝ} (ω : sphere (0 : E3) 1) : ‖r • ω.1 - pz y‖ ^ 2 = r ^ 2 + y ^ 2 - 2 * r * y * ω.1 2 := by
  have h1 : ‖ω.1‖ = 1 := sph_norm ω
  have h2 : ‖(e 2 : E3)‖ = 1 := by simp [e]
  rw [pz, norm_sub_sq_real, norm_smul, norm_smul, h1, h2, inner_smul_left, inner_smul_right, inner_e]
  simp only [Real.norm_eq_abs, mul_one, sq_abs, conj_trivial]; ring

/-- kinetic energy with a bounded measurable radial weight -/
lemma kin_meas {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (su : HasCompactSupport u) {R : ℝ} (hR : 0 < R) (zu : ∀ x, R ≤ ‖x‖ → u x = 0) {a : ℝ → ℝ} (ma : Measurable a) {a1 : ℝ} (ba : ∀ r, |a r| ≤ a1) :
    IntervalIntegrable (fun r => a r * (nq (pD u r) + ad (uR u r))) volume 0 R ∧ ∫ x, a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 = ∫ r in (0 : ℝ)..R, a r * (nq (pD u r) + ad (uR u r)) := by
  have H := c1_h1 cu su
  have i1 : Integrable fun x : E3 => ∑ α, ‖pd u α x‖ ^ 2 := integrable_finsetSum _ fun α _ => HE.sq_int (H.2.1 α)
  have ia : Integrable fun x : E3 => a ‖x‖ * ∑ α, ‖pd u α x‖ ^ 2 := bmul i1 (ma.comp measurable_norm).aestronglyMeasurable fun x => ba _
  obtain ⟨k1, k2⟩ := kin_polar cu ia
  have e : ∀ r, a r * (r ^ 2 * nq (dR u r) + ad (uR u r)) = a r * (nq (pD u r) + ad (uR u r)) := fun r => by rw [nq_pD]
  simp only [e] at k1 k2
  have zd : ∀ r ∈ Ioi R, a r * (nq (pD u r) + ad (uR u r)) = 0 := fun r hr => by
    have r0 : R < r := hr
    -- the function vanishes near the sphere of radius `r`
    have zz : ∀ x : E3, R < ‖x‖ → ∀ α, pd u α x = 0 := fun x hx α => by
      have : u =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with w hw; exact zu w (le_of_lt hw)
      unfold pd; rw [this.fderiv_eq]; simp
    have nr : ∀ ω : sphere (0 : E3) 1, R < ‖r • ω.1‖ := fun ω => by rw [norm_smul, sph_norm ω, mul_one, Real.norm_of_nonneg (by linarith)]; exact r0
    have n1 : nq (pD u r) = 0 := by
      unfold nq pD dR
      simp only [zz _ (nr _), mul_zero, Finset.sum_const_zero, norm_zero]; simp
    have n2 : ad (uR u r) = 0 := by
      unfold ad La Lo
      simp only [pd_uR cu, zz _ (nr _), mul_zero, sub_zero, norm_zero]; simp
    rw [n1, n2]; ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 (k1.mono_set Ioc_subset_Ioi_self), ?_⟩
  rw [k2, intervalIntegral.integral_of_le hR.le, ← Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (k1.mono_set Ioc_subset_Ioi_self)
    (k1.mono_set (Ioi_subset_Ioi hR.le)), setIntegral_congr_fun measurableSet_Ioi zd]
  simp

/-- the potential created by the field, as a function of the radius and of the height -/
noncomputable def g1f (al a : ℝ → ℝ) (y r z : ℝ) : ℝ := al r / 2 * Kc r y z + 1 / 4 * (deriv al r * ((r - y * z) * Kc r y z)) - al r ^ 2 / (8 * a r)

/-- data after the field step -/
noncomputable def RD.fld (D : RD) (al a : ℝ → ℝ) (y : ℝ) : RD :=
  { D with ka := fun r => D.ka r - a r, W := fun r => D.W r - al r ^ 2 / (8 * a r), g := fun r z => D.g r z - (al r / 2 * Kc r y z + 1 / 4 * (deriv al r * ((r - y * z) * Kc r y z))) }

lemma Kc_cts {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) : Continuous (Kc r y) := by
  have pos : ∀ z : ℝ, 0 < Leg.R r y (max (-1) (min z 1)) := fun z => by
    unfold Leg.R
    have z1 : max (-1) (min z 1) ≤ 1 := max_le (by norm_num) (min_le_right _ _)
    refine Real.sqrt_pos.2 ?_
    have : 0 < (r - y) ^ 2 := by have := sub_ne_zero.2 h; positivity
    nlinarith [mul_pos hr hy]
  unfold Kc
  refine Continuous.inv₀ ?_ fun z => (pos z).ne'
  unfold Leg.R
  exact (Continuous.sub continuous_const (continuous_const.mul (continuous_const.max (continuous_id.min continuous_const)))).sqrt

lemma Kc_sph {r y : ℝ} (hr : 0 < r) (ω : sphere (0 : E3) 1) : Kc r y (ω.1 2) = ‖r • ω.1 - pz y‖⁻¹ := by
  have hz : |ω.1 2| ≤ 1 := by have := co_le ω 2; rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hz' := abs_le.1 hz
  unfold Kc
  rw [min_eq_left hz'.2, max_eq_right hz'.1]
  congr 1
  unfold Leg.R
  rw [← Real.sqrt_sq (norm_nonneg (r • ω.1 - pz y)), dist_pz]

/-- **the field step**: the energy density before the step dominates the density after the step -/
theorem node_field {D : RD} {F : Fs} (h : F.C1) {R T : ℝ} (hR : 0 < R) (hT : R ≤ T) (zu : ∀ x, R ≤ ‖x‖ → F.u x = 0) {y : ℝ} (hy : 0 < y) {al : ℝ → ℝ} (cal : ContDiff ℝ 1 al) {t1 B : ℝ} (h1 : 0 < t1)
    (z : ∀ r ≤ t1, al r = 0) (b0 : ∀ r, 0 ≤ al r ∧ al r ≤ 1) (bd : ∀ r, |deriv al r| ≤ B) {a : ℝ → ℝ} (ma : Measurable a) {a0 a1 : ℝ} (ha0 : 0 < a0) (ha : ∀ r, a0 ≤ a r ∧ a r ≤ a1)
    (cg : ∀ r, 0 < r → r ≠ y → Continuous (D.g r)) (i0 : IntervalIntegrable (D.den F) volume 0 T) :
    IntervalIntegrable ((D.fld al a y).den F) volume 0 T ∧ ∫ r in (0 : ℝ)..T, (D.fld al a y).den F r ≤ ∫ r in (0 : ℝ)..T, D.den F r := by
  have su := zsupp h.u hR zu
  have ap : ∀ r, 0 < a r := fun r => ha0.trans_le (ha r).1
  have T0 : 0 < T := hR.trans_le hT
  have zu' : ∀ x, T ≤ ‖x‖ → F.u x = 0 := fun x hx => zu x (hT.trans hx)
  -- the field inequality in space
  have FP := field_point h.u su (pz y) cal h1 z b0 bd ma ha0 ha
  obtain ⟨k1, k2⟩ := kin_meas h.u su T0 zu' (a := fun r => a r / 2) (ma.div_const 2) (a1 := a1 / 2) (fun r => by rw [abs_of_pos (by linarith [ap r])]; linarith [(ha r).2])
  rw [k2] at FP
  set G : E3 → ℝ := fun x => al ‖x‖ / (2 * ‖x - pz y‖) + 1 / 4 * (deriv al ‖x‖ * ∑ α, x α / ‖x‖ * ((x α - pz y α) / ‖x - pz y‖)) - al ‖x‖ ^ 2 / (8 * a ‖x‖) with hG
  have pzc : ∀ α, pz y α = if α = 2 then y else 0 := fun α => by
    have : pz y α = y * (e 2 : E3) α := by simp [pz]
    rw [this, e_apply]; split_ifs <;> simp
  have hGr : ∀ r, 0 < r → ∀ ω : sphere (0 : E3) 1, G (r • ω.1) = g1f al a y r (ω.1 2) := fun r hr ω => by
    have n1 : ‖r • ω.1‖ = r := by rw [norm_smul, sph_norm ω, mul_one, Real.norm_of_nonneg hr.le]
    simp only [hG, g1f, n1, Kc_sph hr ω]
    have s1 : ∑ α, (r • ω.1) α / r * (((r • ω.1) α - pz y α) / ‖r • ω.1 - pz y‖) = (r - y * ω.1 2) * ‖r • ω.1 - pz y‖⁻¹ := by
      have s2 : ∑ α, ω.1 α ^ 2 = 1 := by rw [sum_sq_co, sph_norm ω]; norm_num
      have t : ∀ α, (r • ω.1) α / r * (((r • ω.1) α - pz y α) / ‖r • ω.1 - pz y‖) = (r * ω.1 α ^ 2 - pz y α * ω.1 α) * ‖r • ω.1 - pz y‖⁻¹ := fun α => by
        have : (r • ω.1) α = r * ω.1 α := by simp
        rw [this]; field_simp
      rw [Finset.sum_congr rfl fun α _ => t α, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, s2]
      simp only [pzc]
      simp
    rw [s1]
    have : al r / (2 * ‖r • ω.1 - pz y‖) = al r / 2 * ‖r • ω.1 - pz y‖⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
    rw [this]
  -- integrability of the potential
  have iG : Integrable fun x => G x * ‖F.u x‖ ^ 2 := by
    obtain ⟨c1, _⟩ := rad_c1 cal h1 z
    have iu := HE.sq_int (c1_h1 h.u su).1
    have mx : ∀ α : Fin 3, Measurable fun x : E3 => x α := fun α => (EuclideanSpace.proj (𝕜 := ℝ) α : E3 →L[ℝ] ℝ).continuous.measurable
    have mal : Measurable fun x : E3 => al ‖x‖ := c1.continuous.measurable
    have mda : Measurable fun x : E3 => deriv al ‖x‖ := (cal.continuous_deriv le_rfl).measurable.comp measurable_norm
    have maa : Measurable fun x : E3 => a ‖x‖ := ma.comp measurable_norm
    have md : Measurable fun x : E3 => ‖x - pz y‖ := by fun_prop
    have B0 : 0 ≤ B := (abs_nonneg _).trans (bd 0)
    have i1 := bmul (inv_int h.u su (pz y)) (b := fun x => al ‖x‖ / 2) (mal.div_const 2).aestronglyMeasurable (B := 1) fun x => by
      have := b0 ‖x‖; rw [abs_of_nonneg (by linarith)]; linarith
    have qb : ∀ (x p : E3) α, |(x α - p α) / ‖x - p‖| ≤ 1 := fun x p α => by
      rw [abs_div, abs_norm]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      have := Finset.single_le_sum (f := fun α => (x - p) α ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ α)
      rw [sum_sq_co] at this
      have e2 : (x - p) α = x α - p α := by simp
      rw [e2] at this
      exact Real.sqrt_sq (norm_nonneg (x - p)) ▸ Real.abs_le_sqrt this
    have i2 := bmul iu (b := fun x => 1 / 4 * (deriv al ‖x‖ * ∑ α, x α / ‖x‖ * ((x α - pz y α) / ‖x - pz y‖)) - al ‖x‖ ^ 2 / (8 * a ‖x‖))
      (((mda.mul (Finset.measurable_fun_sum _ fun α _ => ((mx α).div measurable_norm).mul (((mx α).sub_const _).div md))).const_mul _).sub ((mal.pow_const 2).div (maa.const_mul 8))).aestronglyMeasurable
      (B := 1 / 4 * (B * 3) + 1 / (8 * a0)) fun x => by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul (bd _) ?_ (abs_nonneg _) B0) (by norm_num)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ α, |x α / ‖x‖ * ((x α - pz y α) / ‖x - pz y‖)| ≤ ∑ _α : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun α _ => by
                rw [abs_mul]; exact mul_le_one₀ (by have := qb x 0 α; simpa using this) (abs_nonneg _) (qb x _ α)
            _ = 3 := by simp
        · have h0 := b0 ‖x‖
          rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [ap ‖x‖]))]
          exact div_le_div₀ zero_le_one (pow_le_one₀ h0.1 h0.2) (by positivity) (by linarith [(ha ‖x‖).1])
    refine (i1.add i2).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hG]
    rw [div_mul_eq_div_div]; ring
  obtain ⟨p1, p2⟩ := pot_rad h.u T0 zu' iG hGr
  rw [p2] at FP
  -- the difference of the densities
  have df : ∀ r, 0 < r → r ≠ y → (D.fld al a y).den F r = D.den F r - (a r / 2 * (nq (pD F.u r) + ad (uR F.u r)) - nw (g1f al a y r) (wR F.u r)) := fun r hr hne => by
    have cu : Continuous (wR F.u r) := (wR_c1 h.u r).continuous
    have ig : ∀ {g : ℝ → ℝ}, Continuous g → Integrable (fun ω : sphere (0 : E3) 1 => g (ω.1 2) * ‖wR F.u r ω.1‖ ^ 2) sg := fun cg =>
      sg_int' ((cg.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mul (cu.norm.pow 2))
    have ck := Kc_cts hr hy hne
    have c2 : Continuous fun z => al r / 2 * Kc r y z + 1 / 4 * (deriv al r * ((r - y * z) * Kc r y z)) :=
      (continuous_const.mul ck).add (continuous_const.mul (continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).mul ck)))
    have n1 : nw (g1f al a y r) (wR F.u r) = nw (fun z => al r / 2 * Kc r y z + 1 / 4 * (deriv al r * ((r - y * z) * Kc r y z))) (wR F.u r) - al r ^ 2 / (8 * a r) * nq (wR F.u r) := by
      unfold nw nq g1f
      rw [← integral_const_mul]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) (integral_sub (ig c2) ((sg_int' (cu.norm.pow 2)).const_mul (al r ^ 2 / (8 * a r))))
      simp only; ring
    have n2 : nw (fun z => D.g r z - (al r / 2 * Kc r y z + 1 / 4 * (deriv al r * ((r - y * z) * Kc r y z)))) (wR F.u r) =
        nw (D.g r) (wR F.u r) - nw (fun z => al r / 2 * Kc r y z + 1 / 4 * (deriv al r * ((r - y * z) * Kc r y z))) (wR F.u r) := by
      unfold nw
      rw [← integral_sub (ig (cg r hr hne)) (ig c2)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
    have n3 : ad (wR F.u r) / r ^ 2 = ad (uR F.u r) := by
      have : wR F.u r = fun x => (r : ℂ) * uR F.u r x := rfl
      rw [this, ad_smul (uR_c1 h.u r)]; field_simp
    unfold RD.den RD.fld
    simp only
    rw [n1, n2, n3]; ring
  have ne : ∀ᵐ r : ℝ, r ≠ y := by simp [ae_iff, measure_singleton]
  have i2 : IntervalIntegrable (fun r => a r / 2 * (nq (pD F.u r) + ad (uR F.u r)) - nw (g1f al a y r) (wR F.u r)) volume 0 T := k1.sub p1
  have ae : ∀ᵐ r, r ∈ uIoc (0 : ℝ) T → D.den F r - (a r / 2 * (nq (pD F.u r) + ad (uR F.u r)) - nw (g1f al a y r) (wR F.u r)) = (D.fld al a y).den F r := by
    filter_upwards [ne] with r hr hI
    rw [uIoc_of_le T0.le] at hI
    exact (df r hI.1 hr).symm
  refine ⟨(i0.sub i2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 ae), ?_⟩
  rw [← intervalIntegral.integral_congr_ae ae, intervalIntegral.integral_sub i0 i2, intervalIntegral.integral_sub k1 p1]
  linarith

end HR

#print axioms HR.node_field
