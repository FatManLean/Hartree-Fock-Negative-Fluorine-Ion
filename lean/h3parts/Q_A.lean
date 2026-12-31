import R_Z
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-! ### the radial energy at one distance is the energy in space -/
namespace HR
open HE (pd e)
noncomputable section

lemma ioi_cut {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (i : IntervalIntegrable f volume 0 T) (z : ∀ r, T < r → f r = 0) : IntegrableOn f (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), f r = ∫ r in (0 : ℝ)..T, f r := by
  have i1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 i
  have i2 : IntegrableOn f (Set.Ioi T) := (integrableOn_congr_fun (f := fun _ => 0) (fun r hr => (z r hr).symm) measurableSet_Ioi).1 integrableOn_zero
  have u : Set.Ioc 0 T ∪ Set.Ioi T = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hT.le
  refine ⟨by rw [← u]; exact i1.union i2, ?_⟩
  rw [← u, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2, intervalIntegral.integral_of_le hT.le, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun r hr => z r hr]
  simp

section
variable {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R0 : ℝ} (hR : 0 < R0) (zu : ∀ x, R0 ≤ ‖x‖ → u x = 0)
include cu hR zu

lemma wR_out {r : ℝ} (hr : R0 < r) (ω : sphere (0 : E3) 1) : wR u r ω.1 = 0 := by
  unfold wR uR
  rw [zu _ (by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos (hR.trans hr)]; exact hr.le), mul_zero]

/-- kinetic energy of the wave -/
lemma kin_ioi : IntegrableOn (fun r => 1 / 2 * (nq (pD u r) + ad (wR u r) / r ^ 2)) (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), 1 / 2 * (nq (pD u r) + ad (wR u r) / r ^ 2) = 1 / 2 * ∫ x, ∑ α, ‖pd u α x‖ ^ 2 := by
  have k := kin_rad cu hR zu (a := fun _ => 1 / 2) continuous_const
  have c : Continuous fun r => 1 / 2 * (nq (pD u r) + ad (uR u r)) := (kd_cont cu).const_mul _
  have z : ∀ r, R0 < r → 1 / 2 * (nq (pD u r) + ad (uR u r)) = 0 := fun r hr => by
    have r0 := hR.trans hr
    have p0 : ∀ ω : sphere (0 : E3) 1, ∀ α, pd u α (r • ω.1) = 0 := fun ω α => zpd cu hR zu (by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos r0]; exact hr) α
    have a1 : nq (pD u r) = 0 := by
      unfold nq; rw [integral_eq_zero_of_ae]
      refine Eventually.of_forall fun ω => ?_
      show ‖(r : ℂ) * dR u r ω.1‖ ^ 2 = 0
      unfold dR; simp [p0 ω]
    have a2 : ad (uR u r) = 0 := by
      unfold ad La Lo
      simp only [pd_uR cu, p0, mul_zero, sub_zero, norm_zero]; simp
    rw [a1, a2]; simp
  obtain ⟨i1, i2⟩ := ioi_cut hR (c.intervalIntegrable 0 R0) z
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), 1 / 2 * (nq (pD u r) + ad (uR u r)) = 1 / 2 * (nq (pD u r) + ad (wR u r) / r ^ 2) := fun r hr => by rw [ad_wR cu (ne_of_gt hr)]
  refine ⟨(integrableOn_congr_fun e measurableSet_Ioi).1 i1, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, i2, ← k, ← integral_const_mul]

/-- potential energy of the wave -/
lemma pot_ioi {W : ℝ → ℝ} (iW : Integrable fun x : E3 => W ‖x‖ * ‖u x‖ ^ 2) : IntegrableOn (fun r => W r * nq (wR u r)) (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), W r * nq (wR u r) = ∫ x, W ‖x‖ * ‖u x‖ ^ 2 := by
  obtain ⟨p1, p2⟩ := pot_rad cu hR zu (g := fun r _ => W r) iW fun r hr ω => by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have e : ∀ r, nw (fun _ => W r) (wR u r) = W r * nq (wR u r) := fun r => by unfold nw nq; exact integral_const_mul _ _
  simp only [e] at p1 p2
  obtain ⟨i1, i2⟩ := ioi_cut hR p1 fun r hr => by
    have : nq (wR u r) = 0 := by unfold nq; simp [wR_out cu hR zu hr]
    rw [this, mul_zero]
  exact ⟨i1, by rw [i2, p2]⟩

/-- energy with the point charge -/
lemma chg_ioi {y : ℝ} (hy : 0 < y) (L : ℕ) : IntegrableOn (fun r => nw (gp L r y) (wR u r)) (Set.Ioi 0) ∧ ∫ r in Set.Ioi (0 : ℝ), nw (gp L r y) (wR u r) = 1 / 2 * ∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2 := by
  have su := zsupp cu hR zu
  have iG : Integrable fun x => 1 / 2 * ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2 := by
    have c : Continuous fun x => (‖u x‖ ^ 2 : ℂ) := by
      have := (Complex.continuous_ofReal.comp cu.continuous.norm).pow 2; exact this
    have s : HasCompactSupport fun x => (‖u x‖ ^ 2 : ℂ) := su.comp_left (g := fun z : ℂ => ((‖z‖ : ℂ) ^ 2)) (by simp)
    have := (ph_int c s (pz y)).norm.const_mul (1 / 2)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [norm_smul, norm_inv, norm_norm, norm_pow, Complex.norm_real]
    rw [norm_sub_rev]; ring
  have K : ∀ r, 0 < r → r ≠ y → ∀ ω : sphere (0 : E3) 1, 1 / 2 * ‖r • ω.1 - pz y‖⁻¹ = gp L r y (ω.1 2) := fun r hr h ω => by
    unfold gp; rw [if_neg h]
    have hz : ω.1 2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 (by have := co_le ω 2; rwa [Complex.norm_real, Real.norm_eq_abs] at this)
    simp only
    rw [Kc_eq hz]
    congr 2
    have := dist_pz (y := y) (r := r) ω
    unfold Leg.R
    rw [← Real.sqrt_sq (norm_nonneg (r • ω.1 - pz y)), this]
  -- the kernel is changed on one sphere only
  let g : ℝ → ℝ → ℝ := fun r z => 1 / 2 * (Real.sqrt (r ^ 2 + y ^ 2 - 2 * r * y * z))⁻¹
  have hG : ∀ r, 0 < r → ∀ ω : sphere (0 : E3) 1, 1 / 2 * ‖r • ω.1 - pz y‖⁻¹ = g r (ω.1 2) := fun r hr ω => by
    show _ = 1 / 2 * (Real.sqrt _)⁻¹
    rw [← dist_pz ω, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨p1, p2⟩ := pot_rad cu hR zu (g := g) iG hG
  obtain ⟨i1, i2⟩ := ioi_cut hR p1 fun r hr => by unfold nw; simp [wR_out cu hR zu hr]
  have e : ∀ᵐ r, r ∈ Set.Ioi (0 : ℝ) → nw (g r) (wR u r) = nw (gp L r y) (wR u r) := by
    have ny : ∀ᵐ r : ℝ, r ≠ y := by simp [ae_iff, measure_singleton]
    filter_upwards [ny] with r hr r0
    unfold nw
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← hG r r0 ω, K r r0 hr ω]
  refine ⟨i1.congr_fun_ae ((ae_restrict_iff' measurableSet_Ioi).2 e), ?_⟩
  rw [← setIntegral_congr_ae measurableSet_Ioi e, i2, ← p2, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

/-- one field: its energy and its coupling to a multiple of the wave -/
lemma fld_ioi {A : E3 → ℝ} (cA : Continuous A) {g : E3 → ℂ} (cg : ContDiff ℝ 1 g) (sg' : HasCompactSupport g) :
    IntegrableOn (fun r => fe (Ph g) r - 2 * (ip (wR (fun x => (A x : ℂ) * u x) r) (wR (Ph g) r)).re) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0 : ℝ), (fe (Ph g) r - 2 * (ip (wR (fun x => (A x : ℂ) * u x) r) (wR (Ph g) r)).re) ≤ (Cb g g).re - 2 * (Cb (fun x => (A x : ℂ) * u x) g).re := by
  have cf : Continuous fun x => (A x : ℂ) * u x := (Complex.continuous_ofReal.comp cA).mul cu.continuous
  have zf : ∀ x, R0 ≤ ‖x‖ → (A x : ℂ) * u x = 0 := fun x hx => by rw [zu x hx, mul_zero]
  obtain ⟨p1, p2⟩ := pair_rad cf (Ph_c1 cg sg').continuous hR zf
  obtain ⟨i1, i2⟩ := ioi_cut hR p1 fun r hr => by
    have : ∀ ω : sphere (0 : E3) 1, wR (fun x => (A x : ℂ) * u x) r ω.1 = 0 := fun ω => by
      unfold wR uR; simp only; rw [zf _ (by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos (hR.trans hr)]; exact hr.le), mul_zero]
    unfold ip; simp [this]
  obtain ⟨f1, f2⟩ := fe_int cg sg'
  refine ⟨f1.sub (i1.const_mul 2), ?_⟩
  rw [integral_sub f1 (i1.const_mul 2), integral_const_mul, i2, ← p2]
  have s : (∫ x, conj (Ph g x) * g x).re = (Cb g g).re := by
    have : ∫ x, conj (Ph g x) * g x = conj (Cb g g) := by
      unfold Cb; rw [← integral_conj]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only [map_mul, Complex.conj_conj]; ring)
    rw [this, Complex.conj_re]
  rw [s] at f2
  have : (∫ x, conj ((A x : ℂ) * u x) * Ph g x).re = (Cb (fun x => (A x : ℂ) * u x) g).re := rfl
  rw [this]; linarith
end

/-- multiplication by a radial function can be done smoothly -/
lemma smooth_mul {φ : ℝ → ℝ} (cφ : ContDiff ℝ 1 φ) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R0 : ℝ} (zu : ∀ x, R0 ≤ ‖x‖ → u x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ (∀ x, R0 ≤ ‖x‖ → g x = 0) ∧ ∀ x, ‖g x - (φ ‖x‖ : ℂ) * u x‖ ≤ η := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E3) R0).exists_bound_of_continuousOn cu.continuous.continuousOn
  have B0 : ∀ x, ‖u x‖ ≤ |B| := fun x => by
    rcases le_or_gt ‖x‖ R0 with q | q
    · exact (hB x (mem_closedBall_zero_iff.2 q)).trans (le_abs_self _)
    · rw [zu x q.le, norm_zero]; exact abs_nonneg _
  -- uniform continuity of the radial function
  have uc := (isCompact_Icc (a := (0 : ℝ)) (b := R0 + 1)).uniformContinuousOn_of_continuous cφ.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at uc
  obtain ⟨δ, δ0, hδ⟩ := uc (η / (|B| + 1)) (by positivity)
  set κ : ℝ := min δ 1 with hκ
  have κ0 : 0 < κ := lt_min δ0 one_pos
  let ψ : E3 → ℝ := fun x => √(‖x‖ ^ 2 + κ ^ 2)
  have pos : ∀ x : E3, 0 < ‖x‖ ^ 2 + κ ^ 2 := fun x => by positivity
  have cψ : ContDiff ℝ 1 ψ := ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x => (pos x).ne'
  have b1 : ∀ x, ‖x‖ ≤ ψ x ∧ ψ x ≤ ‖x‖ + κ := fun x => ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg κ]), by
    rw [show ψ x = √(‖x‖ ^ 2 + κ ^ 2) from rfl, Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg x]⟩
  refine ⟨fun x => (φ (ψ x) : ℂ) * u x, (Complex.ofRealCLM.contDiff.comp (cφ.comp cψ)).mul cu, fun x hx => by simp only; rw [zu x hx, mul_zero], fun x => ?_⟩
  show ‖(φ (ψ x) : ℂ) * u x - (φ ‖x‖ : ℂ) * u x‖ ≤ η
  rcases le_or_gt R0 ‖x‖ with q | q
  · rw [zu x q, mul_zero, mul_zero, sub_zero, norm_zero]; exact hη.le
  · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    have d := hδ (ψ x) ⟨(norm_nonneg x).trans (b1 x).1, (b1 x).2.trans (add_le_add q.le (min_le_right _ _))⟩ ‖x‖ ⟨norm_nonneg x, by linarith⟩
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (b1 x).1)]; have := (b1 x).2; have := min_le_left δ 1; linarith)
    rw [Real.dist_eq] at d
    rw [Real.norm_eq_abs]
    calc |φ (ψ x) - φ ‖x‖| * ‖u x‖ ≤ η / (|B| + 1) * |B| := mul_le_mul d (B0 x) (norm_nonneg _) (by positivity)
      _ ≤ η := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg B]
end
end HR
#print axioms HR.smooth_mul
#print axioms HR.chg_ioi
#print axioms HR.fld_ioi
