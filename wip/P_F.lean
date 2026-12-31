import P_E
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### the inequality at a distance between two others -/
namespace HR
open HE (pd e)

noncomputable section

/-- one real component of a wave on the spheres -/
def cw (u : E3 → ℂ) (s : ℤ) (l : ℕ) (τ : Bool) (r : ℝ) : ℝ := pt2 τ (co (wR u r) s l)
lemma cw_c {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (s : ℤ) {l : ℕ} (hl : s.natAbs ≤ l) (τ : Bool) : Continuous (cw u s l τ) := pt2_cont τ (co_cont (wR_jc cu.continuous) s hl)
lemma cw_dl (u : E3 → ℂ) {s : ℝ} (hs : 0 < s) (m : ℤ) (l : ℕ) (τ : Bool) (r : ℝ) : cw (dlt u s⁻¹) m l τ r = s * cw u m l τ (s⁻¹ * r) := by
  unfold cw
  have e : wR (dlt u s⁻¹) r = fun x => ((s : ℝ) : ℂ) * wR u (s⁻¹ * r) x := by
    have := wR_dil u (a := s⁻¹) (r := r) (inv_ne_zero hs.ne')
    rw [inv_inv] at this; exact this
  have e2 : co (fun x => ((s : ℝ) : ℂ) * wR u (s⁻¹ * r) x) m l = ((s : ℝ) : ℂ) * co (wR u (s⁻¹ * r)) m l := by
    unfold co ip; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  rw [e, e2, PU.pt2_mul]
lemma ov_dl (u : E3 → ℂ) {s R : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (m : ℤ) (l : ℕ) (τ : Bool) : ov (R * s) f (cw (dlt u s⁻¹) m l τ) = s ^ 2 * ov R (fun r => f (s * r)) (cw u m l τ) := by
  unfold ov
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := R) (fun r => f r * cw (dlt u s⁻¹) m l τ r) hs.ne'
  rw [mul_zero, mul_comm s R] at h
  have k : ∫ r in (0 : ℝ)..R, f (s * r) * cw (dlt u s⁻¹) m l τ (s * r) = s * ∫ r in (0 : ℝ)..R, f (s * r) * cw u m l τ r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [cw_dl u hs]
    rw [inv_mul_cancel_left₀ hs.ne']; ring
  rw [k, smul_eq_mul] at h
  have : ∫ r in (0 : ℝ)..(R * s), f r * cw (dlt u s⁻¹) m l τ r = s * (s * ∫ r in (0 : ℝ)..R, f (s * r) * cw u m l τ r) := by rw [h]; field_simp
  rw [this]; ring

/-- constants of the finite rank part -/
structure RC where
  b00 : ℝ
  b01 : ℝ
  b11 : ℝ
  b1 : ℝ
  l0 : ℝ
/-- radial functions of the finite rank part: orbitals, partners, the two loss functions -/
structure RF where
  p0 : ℝ → ℝ
  p1 : ℝ → ℝ
  g0 : ℝ → ℝ
  g1 : ℝ → ℝ
  L : ℝ → ℝ
  A : ℝ → ℝ
  p2 : ℝ → ℝ
  g2 : ℝ → ℝ
def RF.map (O : RF) (T : (ℝ → ℝ) → ℝ → ℝ) : RF := ⟨T O.p0, T O.p1, T O.g0, T O.g1, T O.L, T O.A, T O.p2, T O.g2⟩
def qz (B : RC) (x y z v : ℝ) : ℝ := B.b00 * x ^ 2 + 2 * B.b01 * (x * y) + B.b11 * y ^ 2 + 2 * (x * z) + 2 * (y * v)
/-- finite rank part with the losses of a node (`dd = 0`: without) -/
def Fr (B : RC) (O : RF) (R dd : ℝ) (u : E3 → ℂ) : ℝ :=
  ∑ τ : Bool, (qz B (ov R O.p0 (cw u 0 0 τ)) (ov R O.p1 (cw u 0 0 τ)) (ov R O.g0 (cw u 0 0 τ)) (ov R O.g1 (cw u 0 0 τ)) - dd * (B.l0 * ov R O.p0 (cw u 0 0 τ) ^ 2 + ov R O.L (cw u 0 0 τ) ^ 2 + ov R O.A (cw u 0 0 τ) ^ 2)) +
    ∑ s ∈ Finset.Icc (-1 : ℤ) 1, ∑ τ : Bool, (B.b1 * ov R O.p2 (cw u s 1 τ) ^ 2 + 2 * (ov R O.p2 (cw u s 1 τ) * ov R O.g2 (cw u s 1 τ)))
/-- linear part: sources `S j` in the sector `m j`, degree `l j` -/
def Li {J : Type} [Fintype J] (m : J → ℤ) (l : J → ℕ) (S : J → ℝ → ℝ) (x : J → Bool → ℝ) (R : ℝ) (u : E3 → ℂ) : ℝ := ∑ j, ∑ τ : Bool, x j τ * ov R (S j) (cw u (m j) (l j) τ)
/-- the whole form at the distance `y` -/
def QY {J : Type} [Fintype J] (B : RC) (O : RF) (R1 R2 q W : ℝ → ℝ) (m : J → ℤ) (l : J → ℕ) (S : J → ℝ → ℝ) (x : J → Bool → ℝ) (y dd R : ℝ) (u : E3 → ℂ) : ℝ :=
  1 / 2 * (∫ x, ∑ α, ‖pd u α x‖ ^ 2) + (∫ x, W ‖x‖ * ‖u x‖ ^ 2) - 1 / 2 * (∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2) - (Exq (fun x => R1 ‖x‖) u + Exq (fun x => R2 ‖x‖) u + ∑ ν, Exq (Ap q ν) u) + Fr B O R dd u + 2 * Li m l S x R u

variable {J : Type} [Fintype J]

lemma ov_cm {R : ℝ} (c : ℝ) (f w : ℝ → ℝ) : ov R (fun r => c * f r) w = c * ov R f w := by
  unfold ov; rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun r _ => by simp only; ring
lemma exq_cm (c : ℝ) (A : E3 → ℝ) (u : E3 → ℂ) : Exq (fun x => c * A x) u = c ^ 2 * Exq A u := by
  unfold Exq
  have e : (fun x => ((c * A x : ℝ) : ℂ) * u x) = fun x => (c : ℂ) * ((A x : ℂ) * u x) := by funext x; push_cast; ring
  rw [e, cb_rs]

/-- **the form of a dilated function**: everything refers to the function itself, with dilated coefficients -/
lemma qf_dl (B : RC) (O : RF) (R1 R2 q W : ℝ → ℝ) (m : J → ℤ) (l : J → ℕ) (S : J → ℝ → ℝ) (x : J → Bool → ℝ) (y dd R : ℝ) {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {s c : ℝ} (hs : 0 < s) (hc : c ^ 2 = s ^ 3) :
    s⁻¹ * QY B O R1 R2 q W m l S x (y * s) dd (R * s) (dlt u s⁻¹) =
      1 / 2 * (∫ x, ∑ α, ‖pd u α x‖ ^ 2) + s ^ 2 * (∫ x, W (s * ‖x‖) * ‖u x‖ ^ 2) - s * (1 / 2 * (∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2)) -
        (Exq (fun x => s ^ 2 * R1 (s * ‖x‖)) u + Exq (fun x => s ^ 2 * R2 (s * ‖x‖)) u + ∑ ν, Exq (fun x => s ^ 2 * Ap q ν (s • x)) u) + Fr B (O.map fun f r => c * f (s * r)) R dd u + 2 * Li m l (fun j r => s * S j (s * r)) x R u := by
  have h' : 0 < s⁻¹ := inv_pos.2 hs
  have n : ∀ x : E3, ‖x‖ / s⁻¹ = s * ‖x‖ := fun x => by rw [div_inv_eq_mul, mul_comm]
  have ns : ∀ x : E3, ‖s • x‖ = s * ‖x‖ := fun x => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  unfold QY
  rw [kin_dl cu h', pot_dl _ _ h', near_dl _ _ h', exq_dl _ _ h', exq_dl _ _ h']
  simp only [exq_dl _ _ h', inv_inv, n, ns]
  rw [show s⁻¹ * (y * s) = y by field_simp]
  have f1 : s⁻¹ * Fr B O (R * s) dd (dlt u s⁻¹) = Fr B (O.map fun f r => c * f (s * r)) R dd u := by
    unfold Fr RF.map
    simp only [ov_dl u hs, ov_cm]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun τ _ => ?_
      have : ∀ X Y : ℝ, s⁻¹ * (s ^ 2 * X * (s ^ 2 * Y)) = c * X * (c * Y) := fun X Y => by
        have : c * X * (c * Y) = c ^ 2 * (X * Y) := by ring
        rw [this, hc]; field_simp
      have sq : ∀ X : ℝ, s⁻¹ * (s ^ 2 * X) ^ 2 = (c * X) ^ 2 := fun X => by rw [mul_pow, mul_pow, hc]; field_simp
      unfold qz
      have e1 := this (ov R (fun r => O.p0 (s * r)) (cw u 0 0 τ)) (ov R (fun r => O.p1 (s * r)) (cw u 0 0 τ))
      have e2 := this (ov R (fun r => O.p0 (s * r)) (cw u 0 0 τ)) (ov R (fun r => O.g0 (s * r)) (cw u 0 0 τ))
      have e3 := this (ov R (fun r => O.p1 (s * r)) (cw u 0 0 τ)) (ov R (fun r => O.g1 (s * r)) (cw u 0 0 τ))
      rw [← e1, ← e2, ← e3, ← sq, ← sq, ← sq, ← sq]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have : ∀ X Y : ℝ, s⁻¹ * (s ^ 2 * X * (s ^ 2 * Y)) = c * X * (c * Y) := fun X Y => by
        have : c * X * (c * Y) = c ^ 2 * (X * Y) := by ring
        rw [this, hc]; field_simp
      have sq : ∀ X : ℝ, s⁻¹ * (s ^ 2 * X) ^ 2 = (c * X) ^ 2 := fun X => by rw [mul_pow, mul_pow, hc]; field_simp
      rw [← this, ← sq]; ring
  have f2 : s⁻¹ * Li m l S x (R * s) (dlt u s⁻¹) = Li m l (fun j r => s * S j (s * r)) x R u := by
    unfold Li
    simp only [ov_dl u hs, ov_cm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
    field_simp
  have f3 : ∀ A : E3 → ℝ, s⁻¹ * (s ^ 5 * Exq A u) = Exq (fun x => s ^ 2 * A x) u := fun A => by rw [exq_cm]; field_simp
  rw [mul_add, mul_add, f1, mul_left_comm s⁻¹ 2, f2, mul_sub, mul_sub, mul_add, mul_add, mul_add, f3, f3, Finset.mul_sum, Finset.sum_congr rfl fun ν _ => f3 _]
  congr 3
  · congr 1
    · congr 1 <;> field_simp
    · field_simp
end
end HR
#print axioms HR.qf_dl
