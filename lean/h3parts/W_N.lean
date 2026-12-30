import W_M
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### from two neighbouring distances to every distance between them -/

/-- dilation of all functions -/
noncomputable def Fs.dil (F : Fs) (a : ℝ) : Fs := ⟨fun x => F.u (a • x), fun x => F.f1 (a • x), fun x => F.f2 (a • x), fun ν x => F.f3 ν (a • x)⟩

lemma Fs.C1.dil {F : Fs} (h : F.C1) (a : ℝ) : (F.dil a).C1 :=
  ⟨h.u.comp (contDiff_const_smul a), h.f1.comp (contDiff_const_smul a), h.f2.comp (contDiff_const_smul a), fun ν => (h.f3 ν).comp (contDiff_const_smul a)⟩

lemma wR_dil (u : E3 → ℂ) {a r : ℝ} (ha : a ≠ 0) : wR (fun x => u (a • x)) r = fun x => ((a⁻¹ : ℝ) : ℂ) * wR u (a * r) x := by
  funext x
  have h : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  unfold wR uR
  show (r : ℂ) * u (a • r • x) = _
  rw [smul_smul]; push_cast; field_simp

lemma pd_dil {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (a : ℝ) (α : Fin 3) (x : E3) : pd (fun x => u (a • x)) α x = (a : ℂ) * pd u α (a • x) := pd_uR cu a α x

lemma pD_dil {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (a r : ℝ) : pD (fun x => u (a • x)) r = pD u (a * r) := by
  funext x
  unfold pD dR
  simp only [pd_dil cu, smul_smul]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by push_cast; ring


/-! scaling of the angular integrals -/
lemma nq_smul (a : ℝ) (f : E3 → ℂ) : nq (fun x => (a : ℂ) * f x) = a ^ 2 * nq f := by
  unfold nq; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])

lemma La_smulR {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (a : ℝ) (p : Fin 3) (x : E3) : La p (fun x => (a : ℂ) * f x) x = a * La p f x := by
  have h : ∀ i, pd (fun x => (a : ℂ) * f x) i x = a * pd f i x := fun i => by
    unfold pd
    have := ((cf.differentiable one_ne_zero x).hasFDerivAt.const_mul (a : ℂ)).fderiv
    rw [this]; simp
  unfold La Lo
  simp only [h]; ring

lemma ad_smul {f : E3 → ℂ} (cf : ContDiff ℝ 1 f) (a : ℝ) : ad (fun x => (a : ℂ) * f x) = a ^ 2 * ad f := by
  unfold ad; rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [La_smulR cf, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

lemma nw_smul (g : ℝ → ℝ) (a : ℝ) (f : E3 → ℂ) : nw g (fun x => (a : ℂ) * f x) = a ^ 2 * nw g f := by
  unfold nw; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring)

lemma ip_smul2 (a b : ℝ) (f g : E3 → ℂ) : ip (fun x => (a : ℂ) * f x) (fun x => (b : ℂ) * g x) = ((a * b : ℝ) : ℂ) * ip f g := by
  unfold ip; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [map_mul, Complex.conj_ofReal]; push_cast; ring)

/-- **the density of dilated functions** -/
lemma den_dil (D : RD) {F : Fs} (h : F.C1) {a r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) :
    D.den (F.dil a) r = D.ka r / 2 * (nq (pD F.u (a * r)) + ad (wR F.u (a * r)) / (a * r) ^ 2) + a⁻¹ ^ 2 * (D.W r * nq (wR F.u (a * r)) - nw (D.g r) (wR F.u (a * r))) +
      (1 / (4 * Real.pi) * (nq (pD F.f1 (a * r)) + ad (wR F.f1 (a * r)) / (a * r) ^ 2) - a⁻¹ ^ 2 * (2 * D.R1 r * (ip (wR F.u (a * r)) (wR F.f1 (a * r))).re)) +
      (1 / (4 * Real.pi) * (nq (pD F.f2 (a * r)) + ad (wR F.f2 (a * r)) / (a * r) ^ 2) - a⁻¹ ^ 2 * (2 * D.R2 r * (ip (wR F.u (a * r)) (wR F.f2 (a * r))).re)) +
      (1 / (4 * Real.pi) * (∑ ν, nq (pD (F.f3 ν) (a * r)) + (∑ ν, ad (wR (F.f3 ν) (a * r))) / (a * r) ^ 2) - a⁻¹ ^ 2 * (2 * D.q2 r * (∑ ν, ip (xc ν * wR F.u (a * r)) (wR (F.f3 ν) (a * r))).re)) := by
  have c : ∀ {u : E3 → ℂ}, ContDiff ℝ 1 u → ContDiff ℝ 1 (wR u (a * r)) := fun cu => wR_c1 cu _
  unfold RD.den Fs.dil
  simp only [wR_dil _ ha, pD_dil h.u, pD_dil h.f1, pD_dil h.f2, fun ν => pD_dil (h.f3 ν) a r]
  have e3 : ∀ ν, xc ν * (fun x => ((a⁻¹ : ℝ) : ℂ) * wR F.u (a * r) x) = fun x => ((a⁻¹ : ℝ) : ℂ) * (xc ν * wR F.u (a * r)) x := fun ν => by
    funext x; simp only [Pi.mul_apply]; ring
  simp only [e3, nq_smul, nw_smul, ip_smul2, ad_smul (c h.u), ad_smul (c h.f1), ad_smul (c h.f2), fun ν => ad_smul (c (h.f3 ν)), ← Finset.mul_sum, Complex.re_ofReal_mul]
  have q : ∀ X : ℝ, a⁻¹ ^ 2 * X / r ^ 2 = X / (a * r) ^ 2 := fun X => by field_simp
  simp only [q]
  ring

/-- coefficient functions at a distance between two others: linear in the distance after scaling -/
structure Btw (D D1 D2 : RD) (y y1 y2 θ s : ℝ) : Prop where
  k : D.ka (y * s) = 1 ∧ D1.ka (y1 * s) = 1 ∧ D2.ka (y2 * s) = 1
  W : (1 - θ) * (y1 ^ 2 * D1.W (y1 * s)) + θ * (y2 ^ 2 * D2.W (y2 * s)) ≤ y ^ 2 * D.W (y * s)
  g : ∀ z ∈ Icc (-1 : ℝ) 1, y ^ 2 * D.g (y * s) z = (1 - θ) * (y1 ^ 2 * D1.g (y1 * s) z) + θ * (y2 ^ 2 * D2.g (y2 * s) z)
  R1 : y ^ 2 * D.R1 (y * s) = (1 - θ) * (y1 ^ 2 * D1.R1 (y1 * s)) + θ * (y2 ^ 2 * D2.R1 (y2 * s))
  R2 : y ^ 2 * D.R2 (y * s) = (1 - θ) * (y1 ^ 2 * D1.R2 (y1 * s)) + θ * (y2 ^ 2 * D2.R2 (y2 * s))
  q2 : y ^ 2 * D.q2 (y * s) = (1 - θ) * (y1 ^ 2 * D1.q2 (y1 * s)) + θ * (y2 ^ 2 * D2.q2 (y2 * s))

/-- the density at a distance between two others is at least the mean of the densities of the dilated functions -/
theorem den_interp {D D1 D2 : RD} {F : Fs} (h : F.C1) {y y1 y2 θ s : ℝ} (hy : 0 < y) (h1 : 0 < y1) (h2 : 0 < y2) (hs : 0 < s) (t0 : 0 ≤ θ) (t1 : θ ≤ 1)
    (B : Btw D D1 D2 y y1 y2 θ s) (cg1 : Continuous (D1.g (y1 * s))) (cg2 : Continuous (D2.g (y2 * s))) :
    (1 - θ) * D1.den (F.dil (y / y1)) (y1 * s) + θ * D2.den (F.dil (y / y2)) (y2 * s) ≤ D.den F (y * s) := by
  have e1 : y / y1 * (y1 * s) = y * s := by field_simp
  have e2 : y / y2 * (y2 * s) = y * s := by field_simp
  rw [den_dil D1 h (div_pos hy h1).ne' (mul_pos h1 hs).ne', den_dil D2 h (div_pos hy h2).ne' (mul_pos h2 hs).ne', e1, e2, B.k.2.1, B.k.2.2]
  -- the multipole term
  have cu : Continuous (wR F.u (y * s)) := (wR_c1 h.u _).continuous
  have ig : ∀ {g : ℝ → ℝ}, Continuous g → Integrable (fun ω : sphere (0 : E3) 1 => g (ω.1 2) * ‖wR F.u (y * s) ω.1‖ ^ 2) sg := fun cg =>
    sg_int' ((cg.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).mul (cu.norm.pow 2))
  have eg : y ^ 2 * nw (D.g (y * s)) (wR F.u (y * s)) = (1 - θ) * (y1 ^ 2 * nw (D1.g (y1 * s)) (wR F.u (y * s))) + θ * (y2 ^ 2 * nw (D2.g (y2 * s)) (wR F.u (y * s))) := by
    unfold nw
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add (((ig cg1).const_mul _).const_mul _) (((ig cg2).const_mul _).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hz : ω.1 2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by have := co_le ω 2; rwa [Complex.norm_real, Real.norm_eq_abs] at this)
    have := B.g _ hz
    simp only
    linear_combination ‖wR F.u (y * s) ω.1‖ ^ 2 * this
  have y2p : 0 < y ^ 2 := by positivity
  unfold RD.den
  rw [B.k.1]
  -- multiply everything by `y²`
  set nU := nq (wR F.u (y * s)) with hnU
  have hU : 0 ≤ nU := integral_nonneg fun ω => by positivity
  set A0 := nq (pD F.u (y * s)) + ad (wR F.u (y * s)) / (y * s) ^ 2
  set A1 := nq (pD F.f1 (y * s)) + ad (wR F.f1 (y * s)) / (y * s) ^ 2
  set A2 := nq (pD F.f2 (y * s)) + ad (wR F.f2 (y * s)) / (y * s) ^ 2
  set A3 := ∑ ν, nq (pD (F.f3 ν) (y * s)) + (∑ ν, ad (wR (F.f3 ν) (y * s))) / (y * s) ^ 2
  set I1 := (ip (wR F.u (y * s)) (wR F.f1 (y * s))).re
  set I2 := (ip (wR F.u (y * s)) (wR F.f2 (y * s))).re
  set I3 := (∑ ν, ip (xc ν * wR F.u (y * s)) (wR (F.f3 ν) (y * s))).re
  have i1 : (y / y1)⁻¹ ^ 2 = y1 ^ 2 / y ^ 2 := by field_simp
  have i2 : (y / y2)⁻¹ ^ 2 = y2 ^ 2 / y ^ 2 := by field_simp
  rw [i1, i2]
  have w := mul_le_mul_of_nonneg_right B.W hU
  have r1 := B.R1; have r2 := B.R2; have r3 := B.q2
  set P := D.W (y * s) * nU - nw (D.g (y * s)) (wR F.u (y * s)) - 2 * D.R1 (y * s) * I1 - 2 * D.R2 (y * s) * I2 - 2 * D.q2 (y * s) * I3 with hP
  set P1 := D1.W (y1 * s) * nU - nw (D1.g (y1 * s)) (wR F.u (y * s)) - 2 * D1.R1 (y1 * s) * I1 - 2 * D1.R2 (y1 * s) * I2 - 2 * D1.q2 (y1 * s) * I3 with hP1
  set P2 := D2.W (y2 * s) * nU - nw (D2.g (y2 * s)) (wR F.u (y * s)) - 2 * D2.R1 (y2 * s) * I1 - 2 * D2.R2 (y2 * s) * I2 - 2 * D2.q2 (y2 * s) * I3 with hP2
  have key : (1 - θ) * (y1 ^ 2 * P1) + θ * (y2 ^ 2 * P2) ≤ y ^ 2 * P := by
    have e : y ^ 2 * P - ((1 - θ) * (y1 ^ 2 * P1) + θ * (y2 ^ 2 * P2)) = y ^ 2 * D.W (y * s) * nU - ((1 - θ) * (y1 ^ 2 * D1.W (y1 * s)) + θ * (y2 ^ 2 * D2.W (y2 * s))) * nU := by
      rw [hP, hP1, hP2]; linear_combination -eg - 2 * I1 * r1 - 2 * I2 * r2 - 2 * I3 * r3
    linarith
  have key2 : (1 - θ) * (y1 ^ 2 / y ^ 2 * P1) + θ * (y2 ^ 2 / y ^ 2 * P2) ≤ P := by
    have : (1 - θ) * (y1 ^ 2 / y ^ 2 * P1) + θ * (y2 ^ 2 / y ^ 2 * P2) = ((1 - θ) * (y1 ^ 2 * P1) + θ * (y2 ^ 2 * P2)) / y ^ 2 := by ring
    rw [this, div_le_iff₀ y2p]; linarith
  generalize y1 ^ 2 / y ^ 2 = c1 at *
  generalize y2 ^ 2 / y ^ 2 = c2 at *
  calc _ = 1 / 2 * A0 + 1 / (4 * Real.pi) * A1 + 1 / (4 * Real.pi) * A2 + 1 / (4 * Real.pi) * A3 + ((1 - θ) * (c1 * P1) + θ * (c2 * P2)) := by rw [hP1, hP2]; ring
    _ ≤ 1 / 2 * A0 + 1 / (4 * Real.pi) * A1 + 1 / (4 * Real.pi) * A2 + 1 / (4 * Real.pi) * A3 + P := by linarith
    _ = _ := by rw [hP]; ring

end HR

#print axioms HR.den_interp
