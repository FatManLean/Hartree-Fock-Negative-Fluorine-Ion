import P_G
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### moving the point charge
`|∫ |f|²/|x-a| - ∫ |f|²/|x-b|| ≤ |a-b| ∫ |∇f|²`, from the vector-field inequality with an explicit field. -/
namespace HR
open HE (e)
noncomputable section

/-- smoothed `1/|x-p|` -/
def gs (ε : ℝ) (p x : E3) : ℝ := (√(‖x - p‖ ^ 2 + ε ^ 2))⁻¹
section
variable {ε : ℝ} (hε : 0 < ε) (p : E3)
include hε
lemma gs_N (x : E3) : 0 < ‖x - p‖ ^ 2 + ε ^ 2 := by positivity
lemma gs_pos (x : E3) : 0 < gs ε p x := inv_pos.2 (Real.sqrt_pos.2 (gs_N hε p x))
lemma gs_sq (x : E3) : gs ε p x ^ 2 * (‖x - p‖ ^ 2 + ε ^ 2) = 1 := by
  unfold gs; rw [inv_pow, Real.sq_sqrt (gs_N hε p x).le]; exact inv_mul_cancel₀ (gs_N hε p x).ne'
lemma gs_c1 : ContDiff ℝ 1 (gs ε p) := by
  unfold gs
  exact (ContDiff.sqrt (((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const) fun x => (gs_N hε p x).ne').inv fun x => (Real.sqrt_pos.2 (gs_N hε p x)).ne'
/-- derivative along a line -/
lemma gs_line (x v : E3) (t : ℝ) : HasDerivAt (fun t : ℝ => gs ε p (x + t • v)) (-(inner ℝ (x + t • v - p) v) * gs ε p (x + t • v) ^ 3) t := by
  have h0 : HasDerivAt (fun t : ℝ => x + t • v - p) v t := by simpa using (((hasDerivAt_id t).smul_const v).const_add x).sub_const p
  have h1 := (h0.norm_sq.add_const (ε ^ 2)).sqrt (gs_N hε p _).ne'
  have s := Real.sqrt_pos.2 (gs_N hε p (x + t • v))
  refine (h1.inv s.ne').congr_deriv ?_
  unfold gs; field_simp
lemma gs_le (x : E3) : gs ε p x ≤ ε⁻¹ := by
  unfold gs
  refine inv_anti₀ hε (Real.le_sqrt_of_sq_le ?_); have := sq_nonneg ‖x - p‖; linarith
lemma gs_nz (x : E3) : ‖x - p‖ * gs ε p x ≤ 1 := by
  have g0 := gs_pos hε p x
  have h := gs_sq hε p x
  refine (sq_le_one_iff₀ (by positivity)).1 ?_
  have := mul_nonneg (sq_nonneg (gs ε p x)) (sq_nonneg ε)
  rw [mul_pow]; linarith
end

/-- the polynomial inequality behind the field -/
lemma mv_poly {q s : ℝ} (h1 : q ≤ 1) (h2 : s ^ 2 ≤ q) : 0 ≤ (1 - q) * (5 + 8 * s) + s ^ 2 * (2 - q) := by
  have s1 : -1 ≤ s := by nlinarith
  by_cases c : 0 ≤ 5 + 8 * s
  · have := mul_nonneg (sub_nonneg.2 h1) c; nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 h1)]
  · have c' : 5 + 8 * s < 0 := not_le.1 c
    have k : 0 ≤ (1 - s ^ 2) * (5 + 8 * s) + s ^ 2 * (2 - s ^ 2) + 0 := by
      obtain ⟨t, rfl⟩ : ∃ t, s = -(4 / 5) + t := ⟨s + 4 / 5, by ring⟩
      have t1 : t < 7 / 40 := by linarith
      have t2 : -(1 / 5) ≤ t := by linarith
      nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 t2), mul_nonneg (sq_nonneg t) (sub_nonneg.2 t1.le), mul_nonneg (sq_nonneg t) (sub_nonneg.2 t2), sq_nonneg (t ^ 2)]
    have e : (1 - q) * (5 + 8 * s) + s ^ 2 * (2 - q) = (1 - s ^ 2) * (5 + 8 * s) + s ^ 2 * (2 - s ^ 2) + 0 + (q - s ^ 2) * (-(5 + 8 * s + s ^ 2)) := by ring
    rw [e]
    by_cases d : 5 + 8 * s + s ^ 2 ≤ 0
    · have := mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 d); linarith
    · have := mul_nonneg (sub_nonneg.2 h1) (not_le.1 d).le
      nlinarith [sq_nonneg s]

/-- component of `x - p` -/
def zc (p x : E3) (α : Fin 3) : ℝ := x α - p α
/-- the field -/
def Fm (ε : ℝ) (p w : E3) (α : Fin 3) (x : E3) : ℝ :=
  (zc p x α * gs ε p x ^ 2 - (w α * gs ε p x - (∑ β, w β * zc p x β) * zc p x α * gs ε p x ^ 3)) / 2
lemma zc_c1 (p : E3) (α : Fin 3) : ContDiff ℝ 1 fun x : E3 => zc p x α := ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff).sub contDiff_const
section
variable {ε : ℝ} (hε : 0 < ε) (p w : E3)
include hε
lemma Fm_c1 (α : Fin 3) : ContDiff ℝ 1 (Fm ε p w α) := by
  have g := gs_c1 hε p
  have s : ContDiff ℝ 1 fun x : E3 => ∑ β, w β * zc p x β := ContDiff.sum fun β _ => contDiff_const.mul (zc_c1 p β)
  exact (((zc_c1 p α).mul (g.pow 2)).sub ((contDiff_const.mul g).sub ((s.mul (zc_c1 p α)).mul (g.pow 3)))).div_const 2
/-- derivative of a component along its axis -/
lemma Fm_d (α : Fin 3) (x : E3) : fderiv ℝ (Fm ε p w α) x (e α) =
    gs ε p x ^ 2 / 2 * (1 - 2 * (zc p x α * gs ε p x) ^ 2 + 2 * (w α * (zc p x α * gs ε p x)) + (∑ β, w β * zc p x β) * gs ε p x - 3 * ((∑ β, w β * zc p x β) * gs ε p x) * (zc p x α * gs ε p x) ^ 2) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • e α) (e α) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e α)).const_add x
  have h1 : HasDerivAt (fun t : ℝ => Fm ε p w α (x + t • e α)) (fderiv ℝ (Fm ε p w α) x (e α)) 0 := by
    have := ((Fm_c1 hε p w α).differentiable one_ne_zero (x + (0 : ℝ) • e α)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [zero_smul, add_zero] at this; exact this
  have hz : ∀ β, HasDerivAt (fun t : ℝ => zc p (x + t • e α) β) (e α β) 0 := fun β => by
    have : (fun t : ℝ => zc p (x + t • e α) β) = fun t => zc p x β + t * e α β := by funext t; unfold zc; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e α β)).const_add (zc p x β)
  have ea : e α α = 1 := by simp [e]
  have hza := hz α; rw [ea] at hza
  have hs : HasDerivAt (fun t : ℝ => ∑ β, w β * zc p (x + t • e α) β) (w α) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun β _ => (hz β).const_mul (w β)
    refine this.congr_deriv ?_
    rw [Finset.sum_eq_single α (fun β _ hb => by simp [e, hb]) (fun h => absurd (Finset.mem_univ α) h), ea, mul_one]
  have hg : HasDerivAt (fun t : ℝ => gs ε p (x + t • e α)) (-(zc p x α) * gs ε p x ^ 3) 0 := by
    have := gs_line hε p x (e α) 0
    have i : inner ℝ (x + (0 : ℝ) • e α - p) (e α) = zc p x α := by unfold zc; simp [e, EuclideanSpace.inner_single_right]
    rw [i] at this; simpa using this
  have k := ((hza.mul (hg.pow 2)).sub ((hg.const_mul (w α)).sub ((hs.mul hza).mul (hg.pow 3)))).div_const 2
  have := h1.unique k
  rw [this]
  simp only [zero_smul, add_zero, Pi.pow_apply, Pi.mul_apply]
  push_cast; ring

variable (hw : ∑ β, w β ^ 2 = 1)
omit hε in
lemma zc_sq (x : E3) : ∑ β, zc p x β ^ 2 = ‖x - p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun β _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
lemma q_le (x : E3) : ∑ β, (zc p x β * gs ε p x) ^ 2 ≤ 1 := by
  have h := gs_sq hε p x
  simp only [mul_pow, ← Finset.sum_mul, zc_sq]
  have := mul_nonneg (sq_nonneg (gs ε p x)) (sq_nonneg ε); linarith
include hw
lemma s_le (x : E3) : ((∑ β, w β * zc p x β) * gs ε p x) ^ 2 ≤ ∑ β, (zc p x β * gs ε p x) ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun β => w β) fun β => zc p x β * gs ε p x
  rw [hw, one_mul] at this
  refine le_trans (le_of_eq ?_) this
  rw [Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun β _ => by ring
/-- the potential of the field is at least the dipole term -/
lemma Fm_pot (x : E3) : (∑ β, w β * zc p x β) * gs ε p x ^ 3 / 2 ≤ pot (Fm ε p w) (fun _ => 1) x := by
  have h1 := q_le hε p x
  have h2 := s_le hε p w hw x
  have k := mv_poly h1 h2
  unfold pot
  simp only [Fm_d hε p w]
  set g := gs ε p x
  have hF : ∀ α, Fm ε p w α x = g / 2 * (zc p x α * g * (1 + (∑ β, w β * zc p x β) * g) - w α) := fun α => by unfold Fm; ring
  simp only [hF]
  simp only [Fin.sum_univ_three] at hw k ⊢
  set a := zc p x 0; set b := zc p x 1; set c := zc p x 2; set u := w 0; set v := w 1; set t := w 2
  have g2 : 0 ≤ g ^ 2 := sq_nonneg g
  have := mul_nonneg g2 k
  have w2 : t ^ 2 = 1 - u ^ 2 - v ^ 2 := by linarith
  have key : (g ^ 2 / 2 * (1 - 2 * (a * g) ^ 2 + 2 * (u * (a * g)) + (u * a + v * b + t * c) * g - 3 * ((u * a + v * b + t * c) * g) * (a * g) ^ 2) + g ^ 2 / 2 * (1 - 2 * (b * g) ^ 2 + 2 * (v * (b * g)) + (u * a + v * b + t * c) * g - 3 * ((u * a + v * b + t * c) * g) * (b * g) ^ 2) + g ^ 2 / 2 * (1 - 2 * (c * g) ^ 2 + 2 * (t * (c * g)) + (u * a + v * b + t * c) * g - 3 * ((u * a + v * b + t * c) * g) * (c * g) ^ 2)) / 2 -
      ((g / 2 * (a * g * (1 + (u * a + v * b + t * c) * g) - u)) ^ 2 + (g / 2 * (b * g * (1 + (u * a + v * b + t * c) * g) - v)) ^ 2 + (g / 2 * (c * g * (1 + (u * a + v * b + t * c) * g) - t)) ^ 2) / (2 * 1) - (u * a + v * b + t * c) * g ^ 3 / 2 =
      g ^ 2 * ((1 - ((a * g) ^ 2 + (b * g) ^ 2 + (c * g) ^ 2)) * (5 + 8 * ((u * a + v * b + t * c) * g)) + ((u * a + v * b + t * c) * g) ^ 2 * (2 - ((a * g) ^ 2 + (b * g) ^ 2 + (c * g) ^ 2))) / 8 := by
    linear_combination (-(g ^ 2) / 8) * hw
  linarith
lemma w_le (β : Fin 3) : |w β| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  have := Finset.single_le_sum (f := fun β => w β ^ 2) (fun β _ => sq_nonneg _) (Finset.mem_univ β)
  rw [hw] at this; rw [← pow_two]; exact this
lemma a_le (x : E3) (β : Fin 3) : |zc p x β * gs ε p x| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  have := (Finset.single_le_sum (f := fun β => (zc p x β * gs ε p x) ^ 2) (fun β _ => sq_nonneg _) (Finset.mem_univ β)).trans (q_le hε p x)
  rw [← pow_two]; exact this
lemma s1_le (x : E3) : |(∑ β, w β * zc p x β) * gs ε p x| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  have := (s_le hε p w hw x).trans (q_le hε p x)
  rw [← pow_two]; exact this
lemma Fm_b (α : Fin 3) (x : E3) : |Fm ε p w α x| ≤ 2 * ε⁻¹ + 5 * ε⁻¹ ^ 2 ∧ |fderiv ℝ (Fm ε p w α) x (e α)| ≤ 2 * ε⁻¹ + 5 * ε⁻¹ ^ 2 := by
  have g0 := gs_pos hε p x
  have g1 := gs_le hε p x
  have a1 := a_le hε p w hw x α
  have b1 := w_le hε w hw α
  have c1 := s1_le hε p w hw x
  have G0 : 0 < ε⁻¹ := inv_pos.2 hε
  rw [Fm_d hε p w]
  have hF : Fm ε p w α x = gs ε p x / 2 * (zc p x α * gs ε p x * (1 + (∑ β, w β * zc p x β) * gs ε p x) - w α) := by unfold Fm; ring
  rw [hF]
  set g := gs ε p x; set a := zc p x α * g; set b := w α; set c := (∑ β, w β * zc p x β) * g
  have m : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun {x y} h1 h2 => by rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
  have ac := abs_le.1 (m a1 c1); have ba := abs_le.1 (m b1 a1); have aa := abs_le.1 (m a1 a1); have caa := abs_le.1 (m c1 (m a1 a1))
  have a' := abs_le.1 a1; have b' := abs_le.1 b1; have c' := abs_le.1 c1
  have g2 : g ^ 2 ≤ ε⁻¹ ^ 2 := pow_le_pow_left₀ g0.le g1 2
  constructor
  · rw [abs_mul, abs_of_pos (half_pos g0)]
    have : |a * (1 + c) - b| ≤ 3 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have := mul_le_mul (div_le_div_of_nonneg_right g1 (by norm_num : (0 : ℝ) ≤ 2)) this (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg ε⁻¹]
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g ^ 2 / 2)]
    have : |1 - 2 * a ^ 2 + 2 * (b * a) + c - 3 * c * a ^ 2| ≤ 9 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have := mul_le_mul (div_le_div_of_nonneg_right g2 (by norm_num : (0 : ℝ) ≤ 2)) this (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg ε⁻¹]

/-- the dipole term of an `H¹` function is at most its kinetic energy -/
lemma dip {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : OMA.S_hartree_fock_binds_a_negative_atomic_ion.IsH1 f g) :
    ∫ x, (∑ β, w β * zc p x β) * gs ε p x ^ 3 * ‖f x‖ ^ 2 ≤ ∫ x, ∑ α, ‖g α x‖ ^ 2 := by
  have F := field (B := 2 * ε⁻¹ + 5 * ε⁻¹ ^ 2) (a := fun _ => 1) (a0 := 1) (a1 := 1) hf (fun α => Fm_c1 hε p w α) (fun α x => (Fm_b hε p w hw α x).1) (fun α x => (Fm_b hε p w hw α x).2) measurable_const one_pos fun x => ⟨le_rfl, le_rfl⟩
  rw [integral_const_mul] at F
  have i0 := HE.sq_int hf.1
  have cg := (gs_c1 hε p).continuous
  have cs : Continuous fun x : E3 => ∑ β, w β * zc p x β := continuous_finsetSum _ fun β _ => continuous_const.mul (zc_c1 p β).continuous
  have G0 : 0 < ε⁻¹ := inv_pos.2 hε
  have il : Integrable fun x => (∑ β, w β * zc p x β) * gs ε p x ^ 3 * ‖f x‖ ^ 2 := i0.bdd_mul (c := ε⁻¹ ^ 2) (cs.mul (cg.pow 3)).aestronglyMeasurable (Eventually.of_forall fun x => by
    have e : (∑ β, w β * zc p x β) * gs ε p x ^ 3 = (∑ β, w β * zc p x β) * gs ε p x * gs ε p x ^ 2 := by ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_nonneg (sq_nonneg (gs ε p x))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (s1_le hε p w hw x)).trans (pow_le_pow_left₀ (gs_pos hε p x).le (gs_le hε p x) 2))
  have cp : Continuous (pot (Fm ε p w) fun _ => 1) := by
    unfold pot
    exact ((continuous_finsetSum _ fun α _ => ((Fm_c1 hε p w α).continuous_fderiv one_ne_zero).clm_apply continuous_const).div_const 2).sub ((continuous_finsetSum _ fun α _ => (Fm_c1 hε p w α).continuous.pow 2).div_const _)
  set B := 2 * ε⁻¹ + 5 * ε⁻¹ ^ 2 with hB
  have B0 : 0 ≤ B := by positivity
  have ip : Integrable fun x => pot (Fm ε p w) (fun _ => 1) x * ‖f x‖ ^ 2 := i0.bdd_mul (c := 3 * B / 2 + 3 * B ^ 2 / 2) cp.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; unfold pot
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_two]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => (Fm_b hε p w hw α x).2).trans ?_)) (by norm_num)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; exact le_rfl
    · rw [mul_one, abs_div, abs_two, abs_of_nonneg (Finset.sum_nonneg fun α _ => sq_nonneg _)]
      refine div_le_div_of_nonneg_right ((Finset.sum_le_sum fun α _ => sq_le_sq' (by linarith [(abs_le.1 (Fm_b hε p w hw α x).1).1]) (abs_le.1 (Fm_b hε p w hw α x).1).2).trans ?_) (by norm_num)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; exact le_rfl)
  have k := integral_mono (il.div_const 2) ip fun x => by
    have := mul_le_mul_of_nonneg_right (Fm_pot hε p w hw x) (sq_nonneg ‖f x‖)
    simp only; linarith
  rw [integral_div] at k
  linarith
end

/-- **moving the point charge** costs at most the kinetic energy times the distance -/
theorem move {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ} (hf : OMA.S_hartree_fock_binds_a_negative_atomic_ion.IsH1 f g) (a b : E3) :
    ∫ x, ‖x - a‖⁻¹ * ‖f x‖ ^ 2 ≤ (∫ x, ‖x - b‖⁻¹ * ‖f x‖ ^ 2) + ‖a - b‖ * ∫ x, ∑ α, ‖g α x‖ ^ 2 := by
  rcases eq_or_ne a b with rfl | ne
  · simp
  have d0 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 ne)
  set d := ‖a - b‖ with hd
  let w : E3 := d⁻¹ • (a - b)
  have hw : ∑ β, w β ^ 2 = 1 := by
    have : ‖w‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 d0), ← hd, inv_mul_cancel₀ d0.ne']
    have h := EuclideanSpace.norm_sq_eq w
    rw [this, one_pow] at h; rw [h]; exact Finset.sum_congr rfl fun β _ => by rw [Real.norm_eq_abs, sq_abs]
  have i0 := HE.sq_int hf.1
  set T := ∫ x, ∑ α, ‖g α x‖ ^ 2
  -- the smoothed charges
  have sm : ∀ ε : ℝ, 0 < ε → ∫ x, gs ε a x * ‖f x‖ ^ 2 ≤ (∫ x, gs ε b x * ‖f x‖ ^ 2) + d * T := fun ε hε => by
    let φ : ℝ → ℝ := fun s => ∫ x, gs ε (b + s • w) x * ‖f x‖ ^ 2
    have gb : ∀ p x, ‖gs ε p x‖ ≤ ε⁻¹ := fun p x => by rw [Real.norm_eq_abs, abs_of_pos (gs_pos hε p x)]; exact gs_le hε p x
    have ig : ∀ p, Integrable fun x => gs ε p x * ‖f x‖ ^ 2 := fun p => i0.bdd_mul (gs_c1 hε p).continuous.aestronglyMeasurable (Eventually.of_forall fun x => gb p x)
    have dx : ∀ x s, HasDerivAt (fun s : ℝ => gs ε (b + s • w) x * ‖f x‖ ^ 2) ((∑ β, w β * zc (b + s • w) x β) * gs ε (b + s • w) x ^ 3 * ‖f x‖ ^ 2) s := fun x s => by
      have h := (gs_line hε b x (-w) s).mul_const (‖f x‖ ^ 2)
      have e1 : ∀ s : ℝ, gs ε b (x + s • -w) = gs ε (b + s • w) x := fun s => by unfold gs; rw [show x + s • -w - b = x - (b + s • w) by module]
      have e2 : -(inner ℝ (x + s • -w - b) (-w)) = ∑ β, w β * zc (b + s • w) x β := by
        rw [inner_neg_right, neg_neg, show x + s • -w - b = x - (b + s • w) by module, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun β _ => by simp [zc]
      simp only [e1] at h; rwa [e2] at h
    have dφ : ∀ s, HasDerivAt φ (∫ x, (∑ β, w β * zc (b + s • w) x β) * gs ε (b + s • w) x ^ 3 * ‖f x‖ ^ 2) s := fun s => by
      have cs : Continuous fun x : E3 => ∑ β, w β * zc (b + s • w) x β := continuous_finsetSum _ fun β _ => continuous_const.mul (zc_c1 _ β).continuous
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s x => gs ε (b + s • w) x * ‖f x‖ ^ 2) (F' := fun s x => (∑ β, w β * zc (b + s • w) x β) * gs ε (b + s • w) x ^ 3 * ‖f x‖ ^ 2) (x₀ := s) (s := Set.univ) (bound := fun x => ε⁻¹ ^ 2 * ‖f x‖ ^ 2) (Filter.univ_mem) (Eventually.of_forall fun s => (ig _).aestronglyMeasurable) (ig _) ((cs.mul ((gs_c1 hε _).continuous.pow 3)).aestronglyMeasurable.mul i0.aestronglyMeasurable) (Eventually.of_forall fun x s _ => ?_) (i0.const_mul _) (Eventually.of_forall fun x s _ => dx x s)).2
      have e : (∑ β, w β * zc (b + s • w) x β) * gs ε (b + s • w) x ^ 3 = (∑ β, w β * zc (b + s • w) x β) * gs ε (b + s • w) x * gs ε (b + s • w) x ^ 2 := by ring
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f x‖), e, abs_mul, abs_of_nonneg (sq_nonneg (gs ε (b + s • w) x))]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (sq_nonneg _) (s1_le hε _ w hw x)).trans (pow_le_pow_left₀ (gs_pos hε _ x).le (gs_le hε _ x) 2)) (sq_nonneg _)
    have mv := Convex.image_sub_le_mul_sub_of_deriv_le (D := Set.Icc 0 d) (convex_Icc 0 d) (f := φ) (C := T) (fun s _ => (dφ s).continuousAt.continuousWithinAt) (fun s _ => (dφ s).differentiableAt.differentiableWithinAt) (fun s _ => by rw [(dφ s).deriv]; exact dip hε _ w hw hf) 0 ⟨le_rfl, d0.le⟩ d ⟨d0.le, le_rfl⟩ d0.le
    have e0 : φ 0 = ∫ x, gs ε b x * ‖f x‖ ^ 2 := by simp only [φ, zero_smul, add_zero]
    have e1 : φ d = ∫ x, gs ε a x * ‖f x‖ ^ 2 := by simp only [φ, w, smul_smul, mul_inv_cancel₀ d0.ne', one_smul]; rw [show b + (a - b) = a by abel]
    rw [e0, e1, sub_zero] at mv; linarith
  -- the limit
  have lim : ∀ p : E3, Tendsto (fun n : ℕ => ∫ x, gs (1 / ((n : ℝ) + 1)) p x * ‖f x‖ ^ 2) atTop (𝓝 (∫ x, ‖x - p‖⁻¹ * ‖f x‖ ^ 2)) := fun p => by
    have en : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have ne : ∀ᵐ x : E3, x ≠ p := by simp [ae_iff, measure_singleton]
    have ih : Integrable fun x => ‖x - p‖⁻¹ * ‖f x‖ ^ 2 := by
      refine (i0.add (HE.hardy hf p).1).mono (((continuous_norm.measurable.comp (measurable_id.sub_const p)).inv).aestronglyMeasurable.mul i0.aestronglyMeasurable) ?_
      filter_upwards [ne] with x hx
      have hp : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
      have k : ‖x - p‖⁻¹ ≤ 1 + (‖x - p‖ ^ 2)⁻¹ := by rw [← inv_pow]; nlinarith [sq_nonneg (‖x - p‖⁻¹ - 1), inv_pos.2 hp]
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ (1 + (‖x - p‖ ^ 2)⁻¹) * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right k (sq_nonneg _)
        _ = _ := by rw [div_eq_mul_inv]; ring
    refine tendsto_integral_of_dominated_convergence (fun x => ‖x - p‖⁻¹ * ‖f x‖ ^ 2) (fun n => ((gs_c1 (en n) p).continuous.aestronglyMeasurable.mul i0.aestronglyMeasurable)) ih (fun n => ?_) ?_
    · filter_upwards [ne] with x hx
      have hp : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
      rw [Real.norm_of_nonneg (mul_nonneg (gs_pos (en n) p x).le (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have := gs_nz (en n) p x
      rw [← one_div, le_div_iff₀ hp]; linarith
    · filter_upwards [ne] with x hx
      have hp : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
      refine Tendsto.mul_const _ ?_
      have t0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have t1 : Tendsto (fun n : ℕ => ‖x - p‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (‖x - p‖ ^ 2)) := by simpa using (t0.pow 2).const_add (‖x - p‖ ^ 2)
      have t2 := ((Real.continuous_sqrt.tendsto _).comp t1).inv₀ (by rw [Real.sqrt_sq hp.le]; exact hp.ne')
      rw [Real.sqrt_sq hp.le] at t2; exact t2
  exact le_of_tendsto_of_tendsto (lim a) ((lim b).add_const _) (Eventually.of_forall fun n => sm _ (by positivity))
end
end HR
#print axioms HR.move
