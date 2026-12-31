import P_A
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### potential of a radial density and a bound for the Coulomb form -/
namespace HR
open HE (pd e)
noncomputable section

lemma pz_zero : pz 0 = 0 := by unfold pz; simp
lemma pz_norm {y : ℝ} (hy : 0 ≤ y) : ‖pz y‖ = y := by unfold pz; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy]; simp [e]

/-- mean of the Coulomb potential over a sphere -/
lemma ang_inv {r y : ℝ} (hr : 0 < r) (hy : 0 ≤ y) (h : r ≠ y) : ∫ ω : sphere (0 : E3) 1, ‖pz y - r • ω.1‖⁻¹ ∂sg = 4 * Real.pi / max r y := by
  rcases hy.eq_or_lt with q | q
  · subst q
    have e1 : ∀ ω : sphere (0 : E3) 1, ‖pz 0 - r • ω.1‖⁻¹ = r⁻¹ := fun ω => by rw [pz_zero, zero_sub, norm_neg, norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have one := int_gz (g := fun _ => (1 : ℝ)) continuous_const
    have o2 : ∫ ω : sphere (0 : E3) 1, (1 : ℝ) ∂sg = 4 * Real.pi := by
      have : ∫ ω : sphere (0 : E3) 1, ((1 : ℝ) : ℂ) ∂sg = ((2 * Real.pi * ∫ z in (-1 : ℝ)..1, (1 : ℝ) : ℝ) : ℂ) := one
      rw [integral_complex_ofReal] at this
      have := Complex.ofReal_injective this
      rw [this]; simp; ring
    simp only [e1]
    rw [show (fun _ : sphere (0 : E3) 1 => r⁻¹) = fun _ => r⁻¹ * 1 by simp, integral_const_mul, o2, max_eq_left hr.le]; field_simp
  · have e1 : ∀ ω : sphere (0 : E3) 1, ‖pz y - r • ω.1‖⁻¹ = Kc r y (ω.1 2) := fun ω => by rw [Kc_sph hr, norm_sub_rev]
    simp only [e1]
    have k := int_gz (Kc_cont hr q h)
    have k' : ∫ ω : sphere (0 : E3) 1, ((Kc r y (ω.1 2) : ℝ) : ℂ) ∂sg = ((2 * Real.pi * ∫ z in (-1 : ℝ)..1, Kc r y z : ℝ) : ℂ) := k
    rw [integral_complex_ofReal] at k'
    rw [Complex.ofReal_injective k']
    have m := Kc_mom hr q h 0
    have p0 : Leg.P 0 = 1 := by simp [Leg.P]
    simp only [p0, Polynomial.eval_one, one_mul] at m
    rw [m]; unfold mu; simp; ring

/-- an isometry that moves a point to the third axis -/
lemma to_axis (x : E3) : ∃ T : E3 ≃ₗᵢ[ℝ] E3, T x = pz ‖x‖ :=
  ⟨Submodule.reflection (Submodule.span ℝ {x - pz ‖x‖})ᗮ, Submodule.reflection_sub (by rw [pz_norm (norm_nonneg x)])⟩

lemma int_iso {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E3 ≃ₗᵢ[ℝ] E3) (f : E3 → F) : ∫ x, f (T x) = ∫ x, f x :=
  T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding f

variable {β : ℝ → ℝ}
lemma pot_loc (cβ : Continuous β) (R : ℝ) (x : E3) : Integrable fun t => ‖x - t‖⁻¹ * (if ‖t‖ ≤ R then β ‖t‖ else 0) := by
  have h1 : IntegrableOn (fun t : E3 => ‖x - t‖⁻¹) (closedBall 0 R) := by
    have : LocallyIntegrable fun t : E3 => ‖x - t‖⁻¹ := by
      have k := li_inv
      intro t
      obtain ⟨U, hU, iU⟩ := k (x - t)
      refine ⟨(fun s => x - s) ⁻¹' U, (continuous_const.sub continuous_id).continuousAt hU, ?_⟩
      exact ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).2 iU
    exact this.integrableOn_isCompact (isCompact_closedBall _ _)
  have h2 : IntegrableOn (fun t : E3 => ‖x - t‖⁻¹ * β ‖t‖) (closedBall 0 R) := h1.mul_continuousOn (cβ.comp continuous_norm).continuousOn (isCompact_closedBall _ _)
  refine (h2.integrable_indicator measurableSet_closedBall).congr (Eventually.of_forall fun t => ?_)
  by_cases q : ‖t‖ ≤ R
  · rw [indicator_of_mem (by simpa using q)]; simp only [if_pos q]
  · rw [indicator_of_notMem (by simpa using q)]; simp only [if_neg q, mul_zero]

/-- **potential of a radial density**, bounded by its value at the centre -/
theorem pot_le (cβ : Continuous β) (b0 : ∀ r, 0 ≤ β r) {R Y : ℝ} (hR : 0 < R) (hY : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * β r ≤ Y) (x : E3) : ∫ t, ‖x - t‖⁻¹ * (if ‖t‖ ≤ R then β ‖t‖ else 0) ≤ Y := by
  obtain ⟨T, hT⟩ := to_axis x
  have e : ∫ t, ‖x - t‖⁻¹ * (if ‖t‖ ≤ R then β ‖t‖ else 0) = ∫ t, ‖pz ‖x‖ - t‖⁻¹ * (if ‖t‖ ≤ R then β ‖t‖ else 0) := by
    rw [← int_iso T fun t => ‖pz ‖x‖ - t‖⁻¹ * (if ‖t‖ ≤ R then β ‖t‖ else 0)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [← hT, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [e]
  have I := pot_loc cβ R (pz ‖x‖)
  obtain ⟨p1, p2⟩ := polarR I
  rw [p2]
  refine le_trans ?_ hY
  set y := ‖x‖
  have g : ∀ r, r ≠ y → 0 < r → r ^ 2 * ∫ ω : sphere (0 : E3) 1, ‖pz y - r • ω.1‖⁻¹ * (if ‖r • ω.1‖ ≤ R then β ‖r • ω.1‖ else 0) ∂sg ≤ (Set.Ioc 0 R).indicator (fun r => 4 * Real.pi * (r * β r)) r := fun r hr r0 => by
    have n : ∀ ω : sphere (0 : E3) 1, ‖r • ω.1‖ = r := fun ω => by rw [norm_smul, sph_norm, mul_one, Real.norm_eq_abs, abs_of_pos r0]
    simp only [n]
    rw [integral_mul_const, ang_inv r0 (norm_nonneg x) hr]
    by_cases q : r ≤ R
    · rw [if_pos q, indicator_of_mem (show r ∈ Set.Ioc 0 R from ⟨r0, q⟩)]
      have m : r ≤ max r y := le_max_left _ _
      have m0 : 0 < max r y := r0.trans_le m
      have : r ^ 2 * (4 * Real.pi / max r y * β r) = 4 * Real.pi * (r * β r) * (r / max r y) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (mul_nonneg r0.le (b0 r))) ((div_le_one m0).2 m)
    · rw [if_neg q, indicator_of_notMem (show r ∉ Set.Ioc 0 R from fun h => q h.2)]; simp
  have i2 : IntegrableOn (fun r => 4 * Real.pi * (r * β r)) (Set.Ioc 0 R) := ((continuous_const.mul (continuous_id.mul cβ)).integrableOn_Icc (a := 0) (b := R)).mono_set Ioc_subset_Icc_self
  have i3 : Integrable ((Set.Ioc 0 R).indicator fun r => 4 * Real.pi * (r * β r)) := i2.integrable_indicator measurableSet_Ioc
  calc ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * ∫ ω : sphere (0 : E3) 1, ‖pz y - r • ω.1‖⁻¹ * (if ‖r • ω.1‖ ≤ R then β ‖r • ω.1‖ else 0) ∂sg ≤ ∫ r in Set.Ioi (0 : ℝ), (Set.Ioc 0 R).indicator (fun r => 4 * Real.pi * (r * β r)) r := by
        refine integral_mono_ae p1 i3.integrableOn ?_
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
        have ne : ∀ᵐ r : ℝ, r ≠ y := by simp [ae_iff, measure_singleton]
        filter_upwards [ne] with r hr r0
        exact g r hr r0
    _ = 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * β r := by
        rw [setIntegral_indicator measurableSet_Ioc, show Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 R = Set.Ioc 0 R from inter_eq_right.2 Ioc_subset_Ioi_self, integral_const_mul, intervalIntegral.integral_of_le hR.le]
/-! ### Schur bound for the Coulomb form -/
variable {a b : ℝ → ℝ} {u : E3 → ℂ}
/-- one half of the bound -/
lemma sch1 (ca : Continuous a) (cb : Continuous b) (a0 : ∀ r, 0 ≤ a r) (b0 : ∀ r, 0 ≤ b r) (cu : Continuous u) (su : HasCompactSupport u) {R Y : ℝ} (hR : 0 < R) (hY : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * b r ≤ Y) :
    Integrable (fun p : E3 × E3 => a ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then b ‖p.2‖ else 0))) (volume.prod volume) ∧
      ∫ p : E3 × E3, a ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then b ‖p.2‖ else 0)) ∂(volume.prod volume) ≤ ∫ x, a ‖x‖ * Y * ‖u x‖ ^ 2 := by
  have ci : Continuous fun x : E3 => a ‖x‖ * ‖u x‖ ^ 2 := (ca.comp continuous_norm).mul (cu.norm.pow 2)
  have cs : HasCompactSupport fun x : E3 => a ‖x‖ * ‖u x‖ ^ 2 := by
    refine su.mono fun x hx => ?_
    intro h; exact hx (by simp [h])
  have ii : Integrable fun x : E3 => a ‖x‖ * ‖u x‖ ^ 2 := ci.integrable_of_hasCompactSupport cs
  have nn : ∀ p : E3 × E3, 0 ≤ a ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then b ‖p.2‖ else 0)) := fun p => by
    have := a0 ‖p.1‖; have := b0 ‖p.2‖
    split_ifs <;> positivity
  have ms : AEStronglyMeasurable (fun p : E3 × E3 => a ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then b ‖p.2‖ else 0))) (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (ci.measurable.comp measurable_fst).mul ((measurable_fst.sub measurable_snd).norm.inv.mul ?_)
    exact Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) (cb.measurable.comp measurable_snd.norm) measurable_const
  have inn : ∀ x : E3, ∫ t, a ‖x‖ * ‖u x‖ ^ 2 * (‖x - t‖⁻¹ * (if ‖t‖ ≤ R then b ‖t‖ else 0)) ≤ a ‖x‖ * ‖u x‖ ^ 2 * Y := fun x => by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (pot_le cb b0 hR hY x) (mul_nonneg (a0 _) (sq_nonneg _))
  have I : Integrable (fun p : E3 × E3 => a ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then b ‖p.2‖ else 0))) (volume.prod volume) := by
    refine (integrable_prod_iff ms).2 ⟨Eventually.of_forall fun x => (pot_loc cb R x).const_mul (a ‖x‖ * ‖u x‖ ^ 2), ?_⟩
    refine (ii.mul_const Y).mono' ms.norm.integral_prod_right' (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
    refine le_trans (le_of_eq ?_) (inn x)
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only; rw [Real.norm_eq_abs, abs_of_nonneg (nn (x, t))])
  refine ⟨I, ?_⟩
  rw [integral_prod _ I]
  refine integral_mono I.integral_prod_left (by simpa only [mul_right_comm] using ii.mul_const Y) fun x => ?_
  show _ ≤ a ‖x‖ * Y * ‖u x‖ ^ 2
  have := inn x
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **Schur bound** -/
theorem schur {f g : E3 → ℂ} (cf : Continuous f) (cg : Continuous g) (ca : Continuous a) (cb : Continuous b) (a0 : ∀ r, 0 ≤ a r) (b0 : ∀ r, 0 ≤ b r) (cu : Continuous u) {R : ℝ} (hR : 0 < R) (zu : ∀ x, R < ‖x‖ → u x = 0)
    (hf : ∀ x, ‖f x‖ ≤ a ‖x‖ * ‖u x‖) (hg : ∀ x, ‖g x‖ ≤ b ‖x‖ * ‖u x‖) {Ya Yb : ℝ} (hYa : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * a r ≤ Ya) (hYb : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * b r ≤ Yb) :
    ‖Cb f g‖ ≤ 1 / 2 * ∫ x, (a ‖x‖ * Yb + b ‖x‖ * Ya) * ‖u x‖ ^ 2 := by
  have cs : ∀ {h : E3 → ℂ}, (∀ x, R < ‖x‖ → h x = 0) → HasCompactSupport h := fun {h} z => HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x hx => by
    rw [mem_closedBall_zero_iff]; by_contra q; exact hx (z x (not_le.1 q))
  have su := cs zu
  have zf : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => norm_le_zero_iff.1 ((hf x).trans (by rw [zu x hx]; simp))
  have zg : ∀ x, R < ‖x‖ → g x = 0 := fun x hx => norm_le_zero_iff.1 ((hg x).trans (by rw [zu x hx]; simp))
  have P := cb_prod cf (cs zf) cg (cs zg)
  obtain ⟨i1, h1⟩ := sch1 ca cb a0 b0 cu su hR hYb
  obtain ⟨i2, h2⟩ := sch1 cb ca b0 a0 cu su hR hYa
  have i2' := i2.swap
  have e2 : ∫ p : E3 × E3, (fun p : E3 × E3 => b ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then a ‖p.2‖ else 0))) p.swap ∂(volume.prod volume) = ∫ p : E3 × E3, b ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then a ‖p.2‖ else 0)) ∂(volume.prod volume) := integral_prod_swap (μ := (volume : Measure E3)) (ν := (volume : Measure E3)) fun p : E3 × E3 => b ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then a ‖p.2‖ else 0))
  rw [cb_dbl, ← integral_prod _ P]
  refine (norm_integral_le_integral_norm _).trans ?_
  have key : ∀ p : E3 × E3, ‖conj (f p.1) * (‖p.1 - p.2‖⁻¹ • g p.2)‖ ≤ 1 / 2 * (a ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then b ‖p.2‖ else 0)) +
      (fun p : E3 × E3 => b ‖p.1‖ * ‖u p.1‖ ^ 2 * (‖p.1 - p.2‖⁻¹ * (if ‖p.2‖ ≤ R then a ‖p.2‖ else 0))) p.swap) := fun p => by
    have n0 : 0 ≤ ‖p.1 - p.2‖⁻¹ := by positivity
    have e : ‖conj (f p.1) * (‖p.1 - p.2‖⁻¹ • g p.2)‖ = ‖p.1 - p.2‖⁻¹ * (‖f p.1‖ * ‖g p.2‖) := by
      rw [norm_mul, norm_smul, RCLike.norm_conj, Real.norm_eq_abs, abs_of_nonneg n0]; ring
    rw [e]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [norm_sub_rev p.2 p.1]
    by_cases q1 : ‖p.1‖ ≤ R
    · by_cases q2 : ‖p.2‖ ≤ R
      · rw [if_pos q1, if_pos q2]
        have m := mul_le_mul (hf p.1) (hg p.2) (norm_nonneg _) (mul_nonneg (a0 _) (norm_nonneg _))
        have s : a ‖p.1‖ * ‖u p.1‖ * (b ‖p.2‖ * ‖u p.2‖) ≤ 1 / 2 * (a ‖p.1‖ * b ‖p.2‖ * (‖u p.1‖ ^ 2 + ‖u p.2‖ ^ 2)) := by
          have := mul_nonneg (mul_nonneg (a0 ‖p.1‖) (b0 ‖p.2‖)) (sq_nonneg (‖u p.1‖ - ‖u p.2‖))
          nlinarith
        have := mul_le_mul_of_nonneg_left (m.trans s) n0
        refine this.trans (le_of_eq (by ring))
      · rw [zg p.2 (not_le.1 q2), norm_zero, mul_zero, mul_zero]
        have := a0 ‖p.1‖; have := b0 ‖p.2‖
        split_ifs <;> positivity
    · rw [zf p.1 (not_le.1 q1), norm_zero, zero_mul, mul_zero]
      have := a0 ‖p.1‖; have := b0 ‖p.2‖; have := b0 ‖p.1‖; have := a0 ‖p.2‖
      split_ifs <;> positivity
  refine (integral_mono P.norm ((i1.add i2').const_mul (1 / 2)) key).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have ad := integral_add i1 i2'
  simp only [Function.comp_def] at ad e2
  refine (le_of_eq ad).trans ?_
  rw [e2]
  have j1 : Integrable fun x : E3 => a ‖x‖ * Yb * ‖u x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (((ca.comp continuous_norm).mul continuous_const).mul (cu.norm.pow 2)) (su.mono fun x hx h => hx (by simp [h]))
  have j2 : Integrable fun x : E3 => b ‖x‖ * Ya * ‖u x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (((cb.comp continuous_norm).mul continuous_const).mul (cu.norm.pow 2)) (su.mono fun x hx h => hx (by simp [h]))
  have e3 : ∫ x, (a ‖x‖ * Yb + b ‖x‖ * Ya) * ‖u x‖ ^ 2 = (∫ x, a ‖x‖ * Yb * ‖u x‖ ^ 2) + ∫ x, b ‖x‖ * Ya * ‖u x‖ ^ 2 := by
    rw [← integral_add j1 j2]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e3]; exact add_le_add h1 h2
end
end HR
#print axioms HR.schur
#print axioms HR.ang_inv
#print axioms HR.pot_le
