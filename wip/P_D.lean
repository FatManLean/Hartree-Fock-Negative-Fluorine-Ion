import P_C
open MeasureTheory Set Filter Topology Finset

/-! ### rank terms and linear terms between two distances, for one real radial function -/
namespace HR
noncomputable section

/-- overlap on `(0, R)` -/
def ov (R : ℝ) (f w : ℝ → ℝ) : ℝ := ∫ r in (0 : ℝ)..R, f r * w r
/-- local potential of a product of two overlaps -/
def lpp (f : ℝ → ℝ) (Nf : ℝ) (g : ℝ → ℝ) (Ng r : ℝ) : ℝ := 1 / 2 * (f r * Ng + g r * Nf)

section
variable {R : ℝ} {w : ℝ → ℝ}
lemma ov_ii {f : ℝ → ℝ} (cf : Continuous f) (cw : Continuous w) : IntervalIntegrable (fun r => f r * w r) volume 0 R := (cf.mul cw).intervalIntegrable _ _
lemma ov_add {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (cw : Continuous w) (a b : ℝ) : ov R (fun r => a * f r + b * g r) w = a * ov R f w + b * ov R g w := by
  unfold ov
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((ov_ii cf cw).const_mul _) ((ov_ii cg cw).const_mul _)]
  exact intervalIntegral.integral_congr fun r _ => by ring

/-- **product of two overlaps** below a local potential -/
lemma ov_mul (hR : 0 ≤ R) (cw : Continuous w) {f g F G : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (cF : Continuous F) (cG : Continuous G) (hF : ∀ r, 0 < r → |f r| ≤ F r) (hG : ∀ r, 0 < r → |g r| ≤ G r)
    {Nf Ng : ℝ} (nF : ∫ r in (0 : ℝ)..R, F r ≤ Nf) (nG : ∫ r in (0 : ℝ)..R, G r ≤ Ng) : |ov R f w * ov R g w| ≤ ∫ r in (0 : ℝ)..R, lpp F Nf G Ng r * w r ^ 2 := by
  have ab : ∀ {f F : ℝ → ℝ}, Continuous f → Continuous F → (∀ r, 0 < r → |f r| ≤ F r) → |ov R f w| ≤ ∫ r in (0 : ℝ)..R, F r * |w r| := fun {f F} cf cF h => by
    refine (intervalIntegral.abs_integral_le_integral_abs hR).trans ?_
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR ((cf.mul cw).abs.intervalIntegrable _ _) ((cF.mul cw.abs).intervalIntegrable _ _) fun r hr => ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h r hr.1) (abs_nonneg _)
  -- each factor squared by Cauchy-Schwarz with its own weight
  have sq : ∀ {F : ℝ → ℝ} {N : ℝ}, Continuous F → (∀ r, 0 < r → 0 ≤ F r) → ∫ r in (0 : ℝ)..R, F r ≤ N → 0 ≤ N ∧ (∫ r in (0 : ℝ)..R, F r * |w r|) ^ 2 ≤ N * ∫ r in (0 : ℝ)..R, F r * w r ^ 2 := fun {F N} cF F0 hN => by
    have i0 : 0 ≤ ∫ r in (0 : ℝ)..R, F r := intervalIntegral.integral_nonneg_of_ae_restrict hR ((ae_restrict_iff' measurableSet_Icc).2 (by
      have : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with r h0 hr using F0 r (lt_of_le_of_ne hr.1 h0.symm)))
    have N0 := i0.trans hN
    refine ⟨N0, ?_⟩
    set A := ∫ r in (0 : ℝ)..R, F r
    set B := ∫ r in (0 : ℝ)..R, F r * |w r|
    set D := ∫ r in (0 : ℝ)..R, F r * w r ^ 2
    have q : ∀ x : ℝ, 0 ≤ A * x ^ 2 - 2 * B * x + D := fun x => by
      have e : A * x ^ 2 - 2 * B * x + D = ∫ r in (0 : ℝ)..R, F r * (x - |w r|) ^ 2 := by
        have k : ∫ r in (0 : ℝ)..R, F r * (x - |w r|) ^ 2 = ∫ r in (0 : ℝ)..R, (x ^ 2 * F r - 2 * x * (F r * |w r|) + F r * w r ^ 2) := intervalIntegral.integral_congr fun r _ => by
          show F r * (x - |w r|) ^ 2 = _
          rw [← sq_abs (w r)]; ring
        have j1 : IntervalIntegrable (fun r => x ^ 2 * F r) volume 0 R := (continuous_const.mul cF).intervalIntegrable _ _
        have j2 : IntervalIntegrable (fun r => 2 * x * (F r * |w r|)) volume 0 R := (continuous_const.mul (cF.mul cw.abs)).intervalIntegrable _ _
        have j3 : IntervalIntegrable (fun r => F r * w r ^ 2) volume 0 R := (cF.mul (cw.pow 2)).intervalIntegrable _ _
        rw [k, intervalIntegral.integral_add (j1.sub j2) j3, intervalIntegral.integral_sub j1 j2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      rw [e]
      refine intervalIntegral.integral_nonneg_of_ae_restrict hR ((ae_restrict_iff' measurableSet_Icc).2 ?_)
      have : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with r h0 hr using mul_nonneg (F0 r (lt_of_le_of_ne hr.1 h0.symm)) (sq_nonneg _)
    have D0 : 0 ≤ D := by have := q 0; linarith
    have s : B ^ 2 ≤ A * D := by
      rcases i0.eq_or_lt with a | a
      · have a' : A = 0 := a.symm
        have : B = 0 := by
          by_contra b
          have h1 := q ((D + 1) / (2 * B))
          rw [a'] at h1
          have : 2 * B * ((D + 1) / (2 * B)) = D + 1 := by field_simp
          linarith
        rw [this, a']; simp
      · have h1 := q (B / A)
        have e : A * (B / A) ^ 2 - 2 * B * (B / A) + D = D - B ^ 2 / A := by field_simp; ring
        rw [e] at h1
        have : B ^ 2 / A ≤ D := by linarith
        rwa [div_le_iff₀ a, mul_comm] at this
    exact s.trans (mul_le_mul_of_nonneg_right hN D0)
  have F0 : ∀ r, 0 < r → 0 ≤ F r := fun r hr => (abs_nonneg _).trans (hF r hr)
  have G0 : ∀ r, 0 < r → 0 ≤ G r := fun r hr => (abs_nonneg _).trans (hG r hr)
  obtain ⟨n1, k1⟩ := sq cF F0 nF
  obtain ⟨n2, k2⟩ := sq cG G0 nG
  have b1 := ab cf cF hF
  have b2 := ab cg cG hG
  set X := ∫ r in (0 : ℝ)..R, F r * |w r|
  set Y := ∫ r in (0 : ℝ)..R, G r * |w r|
  set DF := ∫ r in (0 : ℝ)..R, F r * w r ^ 2 with hDF
  set DG := ∫ r in (0 : ℝ)..R, G r * w r ^ 2 with hDG
  have e : ∫ r in (0 : ℝ)..R, lpp F Nf G Ng r * w r ^ 2 = 1 / 2 * (Ng * DF + Nf * DG) := by
    have j1 : IntervalIntegrable (fun r => Ng * (F r * w r ^ 2)) volume 0 R := (continuous_const.mul (cF.mul (cw.pow 2))).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun r => Nf * (G r * w r ^ 2)) volume 0 R := (continuous_const.mul (cG.mul (cw.pow 2))).intervalIntegrable _ _
    rw [hDF, hDG, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => by simp only [lpp]; ring
  rw [e, abs_mul]
  have X0 : 0 ≤ X := (abs_nonneg _).trans b1
  have Y0 : 0 ≤ Y := (abs_nonneg _).trans b2
  refine (mul_le_mul b1 b2 (abs_nonneg _) X0).trans ?_
  -- `X Y` from the two squares
  have D1 : 0 ≤ Nf * DF := (sq_nonneg X).trans k1
  have D2 : 0 ≤ Ng * DG := (sq_nonneg Y).trans k2
  rcases n1.eq_or_lt with z | p1
  · have : X = 0 := by have : X ^ 2 ≤ 0 := by rw [← z, zero_mul] at k1; exact k1
                       exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    rw [this, zero_mul]
    have hD : 0 ≤ DF := intervalIntegral.integral_nonneg_of_ae_restrict hR ((ae_restrict_iff' measurableSet_Icc).2 (by
      have : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with r h0 hr using mul_nonneg (F0 r (lt_of_le_of_ne hr.1 h0.symm)) (sq_nonneg _)))
    rw [← z]; have := mul_nonneg n2 hD; linarith
  rcases n2.eq_or_lt with z | p2
  · have : Y = 0 := by have : Y ^ 2 ≤ 0 := by rw [← z, zero_mul] at k2; exact k2
                       exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    rw [this, mul_zero]
    have hD : 0 ≤ DG := intervalIntegral.integral_nonneg_of_ae_restrict hR ((ae_restrict_iff' measurableSet_Icc).2 (by
      have : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with r h0 hr using mul_nonneg (G0 r (lt_of_le_of_ne hr.1 h0.symm)) (sq_nonneg _)))
    rw [← z]; have := mul_nonneg n1 hD; linarith
  have h := two_mul_le_add_sq (X * Ng) (Y * Nf)
  have h1 : X ^ 2 * Ng ^ 2 ≤ Nf * DF * Ng ^ 2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
  have h2 : Y ^ 2 * Nf ^ 2 ≤ Ng * DG * Nf ^ 2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
  have key : (Nf * Ng) * (2 * (X * Y)) ≤ (Nf * Ng) * (Ng * DF + Nf * DG) := by nlinarith
  have := le_of_mul_le_mul_left key (mul_pos p1 p2)
  linarith

/-- a square whose function is close to a multiple of `M` -/
lemma ov_main (hR : 0 ≤ R) (cw : Continuous w) {f M ρ : ℝ → ℝ} (cf : Continuous f) (cM : Continuous M) (cρ : Continuous ρ) {κ A B η Nρ : ℝ} (A0 : 0 ≤ A) (hη : 0 < η) (h : ∀ r, 0 < r → |f r - κ * M r| ≤ ρ r) (nρ : ∫ r in (0 : ℝ)..R, ρ r ≤ Nρ)
    (hB : A * ((1 + η) * κ ^ 2) ≤ B) : A * ov R f w ^ 2 ≤ B * ov R M w ^ 2 + ∫ r in (0 : ℝ)..R, A * (1 + 1 / η) * lpp ρ Nρ ρ Nρ r * w r ^ 2 := by
  have ce : Continuous fun r => f r - κ * M r := cf.sub (continuous_const.mul cM)
  have e : ov R f w = κ * ov R M w + ov R (fun r => f r - κ * M r) w := by
    have := ov_add (R := R) cM ce cw κ 1
    rw [one_mul] at this
    rw [← this]; unfold ov; exact intervalIntegral.integral_congr fun r _ => by simp only; ring
  have k := (le_abs_self _).trans (ov_mul hR cw ce ce cρ cρ h h nρ nρ)
  have e2 : ∫ r in (0 : ℝ)..R, A * (1 + 1 / η) * lpp ρ Nρ ρ Nρ r * w r ^ 2 = A * (1 + 1 / η) * ∫ r in (0 : ℝ)..R, lpp ρ Nρ ρ Nρ r * w r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun r _ => by ring
  rw [e2]
  set x := κ * ov R M w with hx
  set z := ov R (fun r => f r - κ * M r) w
  have c1 : 0 ≤ A * (1 + 1 / η) := by positivity
  have h1 := mul_le_mul_of_nonneg_left k c1
  have h2 : (x + z) ^ 2 ≤ (1 + η) * x ^ 2 + (1 + 1 / η) * z ^ 2 := by
    have : 0 ≤ (η * x - z) ^ 2 / η := by positivity
    have e3 : (η * x - z) ^ 2 / η = η * x ^ 2 - 2 * x * z + z ^ 2 / η := by field_simp; ring
    rw [e3] at this
    have e4 : (1 + 1 / η) * z ^ 2 = z ^ 2 + z ^ 2 / η := by ring
    rw [e4]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 A0
  have h4 : A * ((1 + η) * x ^ 2) ≤ B * ov R M w ^ 2 := by
    have := mul_le_mul_of_nonneg_right hB (sq_nonneg (ov R M w))
    rw [hx]; nlinarith
  rw [e]; nlinarith
end
end
end HR
#print axioms HR.ov_mul
#print axioms HR.ov_main
