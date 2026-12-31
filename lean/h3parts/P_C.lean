import P_B
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### the exchange energy at a distance between two others -/
namespace HR
open HE (pd e)
noncomputable section

section
variable {f g h : E3 → ℂ} (cf : Continuous f) (sf : HasCompactSupport f) (cg : Continuous g) (sg' : HasCompactSupport g) (ch : Continuous h) (sh : HasCompactSupport h)

include cg sg' in
/-- the Coulomb energy is not negative -/
lemma cb_nn : 0 ≤ (Cb g g).re := by
  have P := cb_prod cg sg' cg sg'
  have k := coulomb_pd (F := fun x => conj (g x)) (Complex.continuous_conj.comp cg).aestronglyMeasurable (by
    refine P.congr (Eventually.of_forall fun p => ?_)
    simp only [dist_eq_norm, Complex.real_smul, Complex.conj_conj]; push_cast; ring)
  rw [cb_dbl, ← integral_prod _ P]
  refine k.trans (le_of_eq ?_)
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only [dist_eq_norm, Complex.real_smul, Complex.conj_conj]; push_cast; ring)

/-- real multiples -/
lemma ph_rs (c : ℝ) (g : E3 → ℂ) : Ph (fun x => (c : ℂ) * g x) = fun x => (c : ℂ) * Ph g x := by
  funext x
  have e : ∀ h : E3 → ℂ, Ph h x = ∫ t, ‖x - t‖⁻¹ • h t := fun h => cv_eq' _ h x
  rw [e, e, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [Complex.real_smul]; ring)
lemma cb_rs (c : ℝ) (g : E3 → ℂ) : (Cb (fun x => (c : ℂ) * g x) fun x => (c : ℂ) * g x).re = c ^ 2 * (Cb g g).re := by
  unfold Cb
  rw [ph_rs]
  have : ∫ x, conj ((c : ℂ) * g x) * ((c : ℂ) * Ph g x) = ((c ^ 2 : ℝ) : ℂ) * ∫ x, conj (g x) * Ph g x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [map_mul, Complex.conj_ofReal]; push_cast; ring)
  rw [this, Complex.re_ofReal_mul]

include cf sf cg sg' in
/-- convexity -/
lemma cb_conv {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : (Cb (fun x => ((1 - t : ℝ) : ℂ) * f x + (t : ℂ) * g x) fun x => ((1 - t : ℝ) : ℂ) * f x + (t : ℂ) * g x).re ≤ (1 - t) * (Cb f f).re + t * (Cb g g).re := by
  -- with `a = (1-t) f`, `b = - t g`: energies of `a - b`, `f`, `g`, `f - g`
  have c1 : ∀ (c : ℝ) {k : E3 → ℂ}, Continuous k → Continuous fun x => (c : ℂ) * k x := fun c k hk => continuous_const.mul hk
  have s1 : ∀ (c : ℝ) {k : E3 → ℂ}, HasCompactSupport k → HasCompactSupport fun x => (c : ℂ) * k x := fun c k hk => hk.mul_left
  have k1 := cb_sq (c1 (-t) cg) (s1 (-t) sg') (c1 (1 - t) cf) (s1 (1 - t) sf)
  have k2 := cb_sq cg sg' cf sf
  have e1 : (fun x => ((1 - t : ℝ) : ℂ) * f x - ((-t : ℝ) : ℂ) * g x) = fun x => ((1 - t : ℝ) : ℂ) * f x + (t : ℂ) * g x := by funext x; push_cast; ring
  rw [e1, cb_rs, cb_rs] at k1
  have e2 : (Cb (fun x => ((-t : ℝ) : ℂ) * g x) fun x => ((1 - t : ℝ) : ℂ) * f x).re = -t * (1 - t) * (Cb g f).re := by
    unfold Cb
    rw [ph_rs]
    have : ∫ x, conj (((-t : ℝ) : ℂ) * g x) * (((1 - t : ℝ) : ℂ) * Ph f x) = ((-t * (1 - t) : ℝ) : ℂ) * ∫ x, conj (g x) * Ph f x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [map_mul, Complex.conj_ofReal]; push_cast; ring)
    rw [this, Complex.re_ofReal_mul]
  rw [e2] at k1
  have nn := cb_nn (cf.sub cg) (sf.sub sg')
  have m := mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) nn
  have e3 : (Cb (f - g) (f - g)).re = (Cb (fun x => f x - g x) fun x => f x - g x).re := rfl
  rw [e3] at m
  nlinarith
end

/-- **exchange energy between two distances**: `A` is close to the combination of `A1`, `A2` -/
theorem exq_step {A A1 A2 : E3 → ℝ} (cA : Continuous A) (cA1 : Continuous A1) (cA2 : Continuous A2) {a b : ℝ → ℝ} (ca : Continuous a) (cb : Continuous b) (a0 : ∀ r, 0 ≤ a r) (b0 : ∀ r, 0 ≤ b r) {t k : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (k0 : 0 ≤ k)
    (h0 : ∀ x, |A x| ≤ a ‖x‖) (h1 : ∀ x, |A x - ((1 - t) * A1 x + t * A2 x)| ≤ k * b ‖x‖) {u : E3 → ℂ} (cu : Continuous u) {R : ℝ} (hR : 0 < R) (zu : ∀ x, R < ‖x‖ → u x = 0) {Ya Yb : ℝ} (hYa : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * a r ≤ Ya) (hYb : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * b r ≤ Yb) :
    Exq A u ≤ (1 - t) * Exq A1 u + t * Exq A2 u + k * ∫ x, (a ‖x‖ * Yb + b ‖x‖ * Ya) * ‖u x‖ ^ 2 := by
  have cs : ∀ {h : E3 → ℂ}, (∀ x, R < ‖x‖ → h x = 0) → HasCompactSupport h := fun {h} z => HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) fun x hx => by
    rw [mem_closedBall_zero_iff]; by_contra q; exact hx (z x (not_le.1 q))
  have cm : ∀ {B : E3 → ℝ}, Continuous B → Continuous fun x => (B x : ℂ) * u x := fun hB => (Complex.continuous_ofReal.comp hB).mul cu
  have zm : ∀ (B : E3 → ℝ) x, R < ‖x‖ → (B x : ℂ) * u x = 0 := fun B x hx => by rw [zu x hx, mul_zero]
  -- the error
  have cE : Continuous fun x => A x - ((1 - t) * A1 x + t * A2 x) := cA.sub ((continuous_const.mul cA1).add (continuous_const.mul cA2))
  have cE' := cm cE
  have zE := cs (zm fun x => A x - ((1 - t) * A1 x + t * A2 x))
  have sq := cb_sq cE' zE (cm cA) (cs (zm A))
  have e1 : (fun x => (A x : ℂ) * u x - ((A x - ((1 - t) * A1 x + t * A2 x) : ℝ) : ℂ) * u x) = fun x => ((1 - t : ℝ) : ℂ) * ((A1 x : ℂ) * u x) + (t : ℂ) * ((A2 x : ℂ) * u x) := by funext x; push_cast; ring
  rw [e1] at sq
  have cv := cb_conv (cm cA1) (cs (zm A1)) (cm cA2) (cs (zm A2)) t0 t1
  have nn := cb_nn cE' zE
  have ckb : Continuous fun r => k * b r := continuous_const.mul cb
  have S := schur cE' (cm cA) ckb ca (fun r => mul_nonneg k0 (b0 r)) a0 cu hR zu (fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (h1 x) (norm_nonneg _))
    (fun x => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg _)) (Ya := k * Yb) (Yb := Ya) (by
      have : ∫ r in (0 : ℝ)..R, r * (k * b r) = k * ∫ r in (0 : ℝ)..R, r * b r := by rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun r _ => by ring
      rw [this]; have := mul_le_mul_of_nonneg_left hYb k0; linarith) hYa
  have re := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans S)
  have e2 : ∫ x, (k * b ‖x‖ * Ya + a ‖x‖ * (k * Yb)) * ‖u x‖ ^ 2 = k * ∫ x, (a ‖x‖ * Yb + b ‖x‖ * Ya) * ‖u x‖ ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e2] at re
  unfold Exq
  linarith
end
end HR
#print axioms HR.cb_nn
#print axioms HR.exq_step
