import P_F
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate

/-! ### from two neighbouring distances to every distance between them -/
namespace HR
open HE (pd e)
noncomputable section

lemma pt2_sq (z : ℂ) : ∑ τ : Bool, pt2 τ z ^ 2 = ‖z‖ ^ 2 := by
  rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; unfold pt2; simp; ring

/-- Bessel's inequality for the components of one wave -/
lemma bes_all (L : ℕ) {f : E3 → ℂ} (cf : Continuous f) : ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, ‖co f s l‖ ^ 2 ≤ nq f := by
  rw [← jx_sum L fun s l => ‖co f s l‖ ^ 2]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (bessel_sph (harm L) cf)
  unfold co; rw [Yx_Ys]
lemma bes_one (s : ℤ) {l : ℕ} (hl : s.natAbs ≤ l) {f : E3 → ℂ} (cf : Continuous f) : ‖co f s l‖ ^ 2 ≤ nq f := by
  refine le_trans ?_ (bes_all l cf)
  have h1 : s ∈ Finset.Icc (-(l : ℤ)) l := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ l' ∈ Finset.Icc s.natAbs l, ‖co f s l'‖ ^ 2) (fun s _ => Finset.sum_nonneg fun l' _ => sq_nonneg _) h1)
  exact Finset.single_le_sum (f := fun l' => ‖co f s l'‖ ^ 2) (fun l' _ => sq_nonneg _) (Finset.mem_Icc.2 ⟨hl, le_rfl⟩)
lemma bes_two {f : E3 → ℂ} (cf : Continuous f) : ‖co f 0 0‖ ^ 2 + ∑ s ∈ Finset.Icc (-1 : ℤ) 1, ‖co f s 1‖ ^ 2 ≤ nq f := by
  refine le_trans (le_of_eq ?_) (bes_all 1 cf)
  have e : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  have e' : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [e, e']
  have e0 : Finset.Icc (0 : ℤ).natAbs 1 = {0, 1} := by decide
  have e1 : Finset.Icc (1 : ℤ).natAbs 1 = {1} := by decide
  have e2 : Finset.Icc (-1 : ℤ).natAbs 1 = {1} := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, e0, e1, e2, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
  ring
lemma sum3 (f : ℤ → ℝ) : ∑ s ∈ Finset.Icc (-1 : ℤ) 1, f s = f (-1) + f 0 + f 1 := by
  have e' : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [e', Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

section
variable {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R : ℝ} (hR : 0 < R) (zu : ∀ x, R ≤ ‖x‖ → u x = 0) {V : ℝ → ℝ} (cV : Continuous V) (V0 : ∀ r, 0 < r → 0 ≤ V r)
include cu hR zu cV in
lemma vint : Integrable fun x : E3 => V ‖x‖ * ‖u x‖ ^ 2 :=
  ((cV.comp continuous_norm).mul (cu.continuous.norm.pow 2)).integrable_of_hasCompactSupport ((zsupp cu hR zu).mono fun x hx h => hx (by simp [h]))
include cu hR zu cV V0 in
/-- a local potential on components of the wave is below the local potential on the wave -/
lemma comp_le {X : ℝ → ℝ} (cX : Continuous X) (hX : ∀ r, X r ≤ nq (wR u r)) : ∫ r in (0 : ℝ)..R, V r * X r ≤ ∫ x, V ‖x‖ * ‖u x‖ ^ 2 := by
  obtain ⟨p1, p2⟩ := pot_ioi cu hR zu (W := V) (vint cu hR zu cV)
  rw [← p2, intervalIntegral.integral_of_le hR.le]
  refine le_trans (setIntegral_mono_on ((cV.mul cX).integrableOn_Icc.mono_set Ioc_subset_Icc_self) (p1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr => mul_le_mul_of_nonneg_left (hX r) (V0 r hr.1)) ?_
  refine setIntegral_mono_set p1 ?_ (Eventually.of_forall fun r hr => Ioc_subset_Ioi_self hr)
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun r hr => mul_nonneg (V0 r hr) (nq_nn _)
end

/-- bounds for one orbital in the exchange energy -/
structure XB (R : ℝ) where
  a : ℝ → ℝ
  b : ℝ → ℝ
  Ya : ℝ
  Yb : ℝ
  ca : Continuous a
  cb : Continuous b
  a0 : ∀ r, 0 ≤ a r
  b0 : ∀ r, 0 ≤ b r
  hYa : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * a r ≤ Ya
  hYb : 4 * Real.pi * ∫ r in (0 : ℝ)..R, r * b r ≤ Yb
def XB.V {R : ℝ} (X : XB R) (r : ℝ) : ℝ := X.a r * X.Yb + X.b r * X.Ya
lemma XB.cV {R : ℝ} (X : XB R) : Continuous X.V := (X.ca.mul continuous_const).add (X.cb.mul continuous_const)

/-- the three versions of a function: at the distance and at the two nodes -/
def Tri.Of {R t : ℝ} (T : Tri R t) (s1 s2 c1 c2 : ℝ) (f : ℝ → ℝ) : Prop := T.f = f ∧ (T.f1 = fun r => c1 * f (s1 * r)) ∧ T.f2 = fun r => c2 * f (s2 * r)

variable {J : Type} [Fintype J]

/-- **the step between neighbouring distances.**  The inequality at the distances `y s1` and `y s2` gives the inequality at `y`, when the potential at `y` exceeds the
combination of the potentials of the nodes by the explicit local losses of the exchange energy, of the finite rank part and of the sources. -/
theorem between {B : RC} {O : RF} {R1 R2 q W W1 W2 : ℝ → ℝ} {m : J → ℤ} {l : J → ℕ} (hl : ∀ j, (m j).natAbs ≤ l j) {S Sa Sb : J → ℝ → ℝ} (cS : ∀ j, Continuous (S j)) (cSa : ∀ j, Continuous (Sa j)) (cSb : ∀ j, Continuous (Sb j)) {x : J → Bool → ℝ}
    {y t s1 s2 c1 c2 dd dd1 dd2 k1 k2 : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (p1 : 0 < s1) (p2 : 0 < s2) (st : (1 - t) * s1 + t * s2 = 1) (h1 : c1 ^ 2 = s1 ^ 3) (h2 : c2 ^ 2 = s2 ^ 3) (hd : 0 < dd) (hd1 : dd ≤ dd1) (hd2 : dd ≤ dd2) (hb : 0 < B.b00) (hl0 : 0 < B.l0)
    (N1 : ∀ v : E3 → ℂ, ContDiff ℝ 1 v → ∀ R', 0 < R' → (∀ x, R' ≤ ‖x‖ → v x = 0) → -k1 ≤ QY B O R1 R2 q W1 m l Sa x (y * s1) dd1 R' v) (N2 : ∀ v : E3 → ℂ, ContDiff ℝ 1 v → ∀ R', 0 < R' → (∀ x, R' ≤ ‖x‖ → v x = 0) → -k2 ≤ QY B O R1 R2 q W2 m l Sb x (y * s2) dd2 R' v)
    {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) {R : ℝ} (hR : 0 < R) (zu : ∀ x, R ≤ ‖x‖ → u x = 0)
    (cR1 : Continuous R1) (cR2 : Continuous R2) (cq : Continuous q) {κ : ℝ} (κ0 : 0 ≤ κ) (X1 X2 X3 : XB R)
    (e1 : ∀ r, 0 ≤ r → |R1 r| ≤ X1.a r) (e1' : ∀ r, 0 ≤ r → |R1 r - ((1 - t) * (s1 ^ 2 * R1 (s1 * r)) + t * (s2 ^ 2 * R1 (s2 * r)))| ≤ κ * X1.b r) (e2 : ∀ r, 0 ≤ r → |R2 r| ≤ X2.a r) (e2' : ∀ r, 0 ≤ r → |R2 r - ((1 - t) * (s1 ^ 2 * R2 (s1 * r)) + t * (s2 ^ 2 * R2 (s2 * r)))| ≤ κ * X2.b r)
    (e3 : ∀ r, 0 ≤ r → |q r| * r ≤ X3.a r) (e3' : ∀ r, 0 ≤ r → |q r - ((1 - t) * (s1 ^ 3 * q (s1 * r)) + t * (s2 ^ 3 * q (s2 * r)))| * r ≤ κ * X3.b r)
    {η κL κA : ℝ} (hη : 0 < η) (hη1 : η < 1) (P0 P1 G0 G1 TL TA P2 G2 : Tri R t) (o1 : P0.Of s1 s2 c1 c2 O.p0) (o2 : P1.Of s1 s2 c1 c2 O.p1) (o3 : G0.Of s1 s2 c1 c2 O.g0) (o4 : G1.Of s1 s2 c1 c2 O.g1) (o5 : TL.Of s1 s2 c1 c2 O.L) (o6 : TA.Of s1 s2 c1 c2 O.A) (o7 : P2.Of s1 s2 c1 c2 O.p2) (o8 : G2.Of s1 s2 c1 c2 O.g2)
    (ρL ρA : Ev R) (hL : ∀ r, 0 < r → |(P0.d r + G0.d r / B.b00) - κL * TL.f r| ≤ ρL.F r) (hA : ∀ r, 0 < r → |(B.b00 * P0.e r + B.b01 * P1.e r + G0.e r) - κA * TA.f r| ≤ ρA.F r)
    (kL : t * (1 - t) * B.b00 * ((1 + η) * κL ^ 2) ≤ dd * (1 - η)) (kA : 1 / (dd * (1 - η) * B.l0) * ((1 + η) * κA ^ 2) ≤ dd * (1 - η))
    {ν mm : J → ℝ → ℝ} (cν : ∀ j, Continuous (ν j)) (cm : ∀ j, Continuous (mm j)) (ν0 : ∀ j r, 0 ≤ ν j r) (m0 : ∀ j r, 0 ≤ mm j r) (hS : ∀ j r, 0 < r → (S j r - ((1 - t) * (s1 * Sa j (s1 * r)) + t * (s2 * Sb j (s2 * r)))) ^ 2 ≤ ν j r * mm j r)
    {Vm : ℝ → ℝ} (cVm : Continuous Vm) (Vm0 : ∀ r, 0 < r → 0 ≤ Vm r) (hV0 : ∀ r, 0 < r → VL (l0V B.b00 B.b01 B.b11 dd B.l0 η (t * (1 - t) * B.b00 * (1 + 1 / η)) (1 / (dd * (1 - η) * B.l0) * (1 + 1 / η)) t P0 P1 G0 G1 TL TA ρL ρA) r ≤ Vm r) (hV1 : ∀ r, 0 < r → VL (l1V B.b1 t P2 G2) r ≤ Vm r)
    (iW : Integrable fun x : E3 => W ‖x‖ * ‖u x‖ ^ 2) (iW1 : Integrable fun x : E3 => W1 (s1 * ‖x‖) * ‖u x‖ ^ 2) (iW2 : Integrable fun x : E3 => W2 (s2 * ‖x‖) * ‖u x‖ ^ 2)
    (hW : ∀ r, 0 < r → (1 - t) * (s1 ^ 2 * W1 (s1 * r)) + t * (s2 ^ 2 * W2 (s2 * r)) + (κ * (X1.V r + X2.V r + 3 * X3.V r) + Vm r + ∑ j, ν j r) ≤ W r) :
    -((1 - t) * (s1⁻¹ * k1) + t * (s2⁻¹ * k2) + ∑ j, ∑ τ : Bool, x j τ ^ 2 * ∫ r in (0 : ℝ)..R, mm j r) ≤ QY B O R1 R2 q W m l S x y 0 R u := by
  have u1 : 0 ≤ 1 - t := sub_nonneg.2 t1
  have su : HasCompactSupport u := zsupp cu hR zu
  have zu' : ∀ x, R < ‖x‖ → u x = 0 := fun x hx => zu x hx.le
  -- the nodes for the dilated functions
  have n1 := mul_le_mul_of_nonneg_left (N1 (dlt u s1⁻¹) (dlt_c1 cu _) (R * s1) (by positivity) fun x hx => dlt_out (inv_pos.2 p1) zu x (by rwa [div_inv_eq_mul])) (inv_pos.2 p1).le
  have n2 := mul_le_mul_of_nonneg_left (N2 (dlt u s2⁻¹) (dlt_c1 cu _) (R * s2) (by positivity) fun x hx => dlt_out (inv_pos.2 p2) zu x (by rwa [div_inv_eq_mul])) (inv_pos.2 p2).le
  rw [qf_dl B O R1 R2 q W1 m l Sa x y dd1 R cu p1 h1] at n1
  rw [qf_dl B O R1 R2 q W2 m l Sb x y dd2 R cu p2 h2] at n2
  have m1 := mul_le_mul_of_nonneg_left n1 u1
  have m2 := mul_le_mul_of_nonneg_left n2 t0
  -- exchange
  have cn : Continuous fun x : E3 => ‖x‖ := continuous_norm
  have ns : ∀ {s : ℝ}, Continuous fun x : E3 => s * ‖x‖ := fun {s} => continuous_const.mul cn
  have x1 := exq_step (A := fun x => R1 ‖x‖) (A1 := fun x => s1 ^ 2 * R1 (s1 * ‖x‖)) (A2 := fun x => s2 ^ 2 * R1 (s2 * ‖x‖)) (cR1.comp cn) (continuous_const.mul (cR1.comp ns)) (continuous_const.mul (cR1.comp ns)) X1.ca X1.cb X1.a0 X1.b0 t0 t1 κ0 (fun x => e1 _ (norm_nonneg x)) (fun x => e1' _ (norm_nonneg x)) cu.continuous hR zu' X1.hYa X1.hYb
  have x2 := exq_step (A := fun x => R2 ‖x‖) (A1 := fun x => s1 ^ 2 * R2 (s1 * ‖x‖)) (A2 := fun x => s2 ^ 2 * R2 (s2 * ‖x‖)) (cR2.comp cn) (continuous_const.mul (cR2.comp ns)) (continuous_const.mul (cR2.comp ns)) X2.ca X2.cb X2.a0 X2.b0 t0 t1 κ0 (fun x => e2 _ (norm_nonneg x)) (fun x => e2' _ (norm_nonneg x)) cu.continuous hR zu' X2.hYa X2.hYb
  have cp : ∀ ν : Fin 3, Continuous fun x : E3 => x ν := fun ν => (EuclideanSpace.proj (𝕜 := ℝ) ν).continuous
  have cAp : ∀ ν, Continuous (Ap q ν) := fun ν => (cq.comp cn).mul (cp ν)
  have xn : ∀ (x : E3) (ν : Fin 3), |x ν| ≤ ‖x‖ := fun x ν => by have := PiLp.norm_apply_le x ν; rwa [Real.norm_eq_abs] at this
  have x3 := fun ν : Fin 3 => exq_step (A := Ap q ν) (A1 := fun x => s1 ^ 2 * Ap q ν (s1 • x)) (A2 := fun x => s2 ^ 2 * Ap q ν (s2 • x)) (cAp ν) (continuous_const.mul ((cAp ν).comp (continuous_const_smul s1))) (continuous_const.mul ((cAp ν).comp (continuous_const_smul s2))) X3.ca X3.cb X3.a0 X3.b0 t0 t1 κ0
    (fun x => by unfold Ap; rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (xn x ν) (abs_nonneg _)).trans (e3 _ (norm_nonneg x)))
    (fun x => by
      have e : Ap q ν x - ((1 - t) * (s1 ^ 2 * Ap q ν (s1 • x)) + t * (s2 ^ 2 * Ap q ν (s2 • x))) = (q ‖x‖ - ((1 - t) * (s1 ^ 3 * q (s1 * ‖x‖)) + t * (s2 ^ 3 * q (s2 * ‖x‖)))) * x ν := by
        unfold Ap; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p1, abs_of_pos p2]
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, abs_mul]; exact (mul_le_mul_of_nonneg_left (xn x ν) (abs_nonneg _)).trans (e3' _ (norm_nonneg x))) cu.continuous hR zu' X3.hYa X3.hYb
  have x3' := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 3))) => x3 ν
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at x3'
  -- components
  have cw0 : ∀ τ, Continuous (cw u 0 0 τ) := fun τ => cw_c cu 0 (by simp) τ
  have cw1 : ∀ s ∈ Finset.Icc (-1 : ℤ) 1, ∀ τ, Continuous (cw u s 1 τ) := fun s hs τ => cw_c cu s (by have := Finset.mem_Icc.1 hs; omega) τ
  have cwj : ∀ j τ, Continuous (cw u (m j) (l j) τ) := fun j τ => cw_c cu _ (hl j) τ
  obtain ⟨a1, a2, a3⟩ := o1; obtain ⟨b1, b2, b3⟩ := o2; obtain ⟨c1', c2', c3'⟩ := o3; obtain ⟨d1, d2, d3⟩ := o4
  obtain ⟨f1, f2, f3⟩ := o5; obtain ⟨g1, g2, g3⟩ := o6; obtain ⟨i1, i2, i3⟩ := o7; obtain ⟨j1, j2, j3⟩ := o8
  set V0' := l0V B.b00 B.b01 B.b11 dd B.l0 η (t * (1 - t) * B.b00 * (1 + 1 / η)) (1 / (dd * (1 - η) * B.l0) * (1 + 1 / η)) t P0 P1 G0 G1 TL TA ρL ρA with hV0'
  have r0 := fun τ : Bool => rank0_step (b11 := B.b11) hR.le (cw0 τ) t0 t1 hb hd hl0 hη hη1 P0 P1 G0 G1 TL TA ρL ρA hL hA kL kA
  have r1 := fun s (hs : s ∈ Finset.Icc (-1 : ℤ) 1) (τ : Bool) => rank1_step hR.le (cw1 s hs τ) t0 t1 B.b1 P2 G2
  simp only [a1, a2, a3, b1, b2, b3, c1', c2', c3', d1, d2, d3, f1, f2, f3, g1, g2, g3] at r0
  simp only [i1, i2, i3, j1, j2, j3] at r1
  have r0' := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset Bool)) => r0 τ
  have r1' := Finset.sum_le_sum fun s (hs : s ∈ Finset.Icc (-1 : ℤ) 1) => Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset Bool)) => r1 s hs τ
  -- losses of the finite rank part as a potential in space
  have vm : ∑ τ : Bool, (∫ r in (0 : ℝ)..R, VL V0' r * cw u 0 0 τ r ^ 2) + ∑ s ∈ Finset.Icc (-1 : ℤ) 1, ∑ τ : Bool, (∫ r in (0 : ℝ)..R, VL (l1V B.b1 t P2 G2) r * cw u s 1 τ r ^ 2) ≤ ∫ x, Vm ‖x‖ * ‖u x‖ ^ 2 := by
    have mo : ∀ {V : ℝ → ℝ} {w : ℝ → ℝ}, Continuous V → (∀ r, 0 < r → V r ≤ Vm r) → Continuous w → ∫ r in (0 : ℝ)..R, V r * w r ^ 2 ≤ ∫ r in (0 : ℝ)..R, Vm r * w r ^ 2 := fun {V w} cV hV hw =>
      intervalIntegral.integral_mono_on_of_le_Ioo hR.le ((cV.mul (hw.pow 2)).intervalIntegrable _ _) ((cVm.mul (hw.pow 2)).intervalIntegrable _ _) fun r hr => mul_le_mul_of_nonneg_right (hV r hr.1) (sq_nonneg _)
    have q0 := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset Bool)) => mo (VL_c V0') hV0 (cw0 τ)
    have q1 := Finset.sum_le_sum fun s (hs : s ∈ Finset.Icc (-1 : ℤ) 1) => Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset Bool)) => mo (VL_c (l1V B.b1 t P2 G2)) hV1 (cw1 s hs τ)
    refine (add_le_add q0 q1).trans ?_
    let X : ℝ → ℝ := fun r => ∑ τ : Bool, cw u 0 0 τ r ^ 2 + ∑ s ∈ Finset.Icc (-1 : ℤ) 1, ∑ τ : Bool, cw u s 1 τ r ^ 2
    have cX : Continuous X := (continuous_finsetSum _ fun τ _ => (cw0 τ).pow 2).add (continuous_finsetSum _ fun s hs => continuous_finsetSum _ fun τ _ => (cw1 s hs τ).pow 2)
    have hX : ∀ r, X r ≤ nq (wR u r) := fun r => by
      have := bes_two (wR_c1 cu r).continuous
      simp only [← pt2_sq] at this; exact this
    refine le_trans (le_of_eq ?_) (comp_le cu hR zu cVm Vm0 cX hX)
    have ii : ∀ {w : ℝ → ℝ}, Continuous w → IntervalIntegrable (fun r => Vm r * w r ^ 2) volume 0 R := fun hw => (cVm.mul (hw.pow 2)).intervalIntegrable _ _
    have e : ∀ r, Vm r * X r = ∑ τ : Bool, Vm r * cw u 0 0 τ r ^ 2 + ∑ s ∈ Finset.Icc (-1 : ℤ) 1, ∑ τ : Bool, Vm r * cw u s 1 τ r ^ 2 := fun r => by simp only [X, mul_add, Finset.mul_sum]
    simp only [e]
    have k1 : IntervalIntegrable (fun r => ∑ τ : Bool, Vm r * cw u 0 0 τ r ^ 2) volume 0 R := (continuous_finsetSum _ fun τ _ => cVm.mul ((cw0 τ).pow 2)).intervalIntegrable _ _
    have k2 : IntervalIntegrable (fun r => ∑ s ∈ Finset.Icc (-1 : ℤ) 1, ∑ τ : Bool, Vm r * cw u s 1 τ r ^ 2) volume 0 R := (continuous_finsetSum _ fun s hs => continuous_finsetSum _ fun τ _ => cVm.mul ((cw1 s hs τ).pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add k1 k2, intervalIntegral.integral_finset_sum fun τ _ => ii (cw0 τ), intervalIntegral.integral_finset_sum (f := fun s r => ∑ τ : Bool, Vm r * cw u s 1 τ r ^ 2) fun s hs => (continuous_finsetSum _ fun τ _ => cVm.mul ((cw1 s hs τ).pow 2)).intervalIntegrable _ _]
    congr 1
    exact Finset.sum_congr rfl fun s hs => (intervalIntegral.integral_finset_sum fun τ _ => ii (cw1 s hs τ)).symm
  -- sources
  have li : -((∑ j, ∫ x, ν j ‖x‖ * ‖u x‖ ^ 2) + ∑ j, ∑ τ : Bool, x j τ ^ 2 * ∫ r in (0 : ℝ)..R, mm j r) ≤ 2 * (Li m l S x R u - ((1 - t) * Li m l (fun j r => s1 * Sa j (s1 * r)) x R u + t * Li m l (fun j r => s2 * Sb j (s2 * r)) x R u)) := by
    have one : ∀ j, -((∫ x, ν j ‖x‖ * ‖u x‖ ^ 2) + ∑ τ : Bool, x j τ ^ 2 * ∫ r in (0 : ℝ)..R, mm j r) ≤ ∑ τ : Bool, 2 * (x j τ * ov R (fun r => S j r - ((1 - t) * (s1 * Sa j (s1 * r)) + t * (s2 * Sb j (s2 * r)))) (cw u (m j) (l j) τ)) := fun j => by
      have cE : Continuous fun r => S j r - ((1 - t) * (s1 * Sa j (s1 * r)) + t * (s2 * Sb j (s2 * r))) := (cS j).sub ((continuous_const.mul (continuous_const.mul ((cSa j).comp (continuous_const.mul continuous_id)))).add (continuous_const.mul (continuous_const.mul ((cSb j).comp (continuous_const.mul continuous_id)))))
      have k := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset Bool)) => lin_step hR.le (cwj j τ) cE (cν j) (cm j) (ν0 j) (m0 j) (hS j) (x j τ)
      refine le_trans ?_ k
      have cX : Continuous fun r => ∑ τ : Bool, cw u (m j) (l j) τ r ^ 2 := continuous_finsetSum _ fun τ _ => (cwj j τ).pow 2
      have c := comp_le cu hR zu (cν j) (fun r _ => ν0 j r) cX fun r => by
        have := bes_one (m j) (hl j) (wR_c1 cu r).continuous
        rw [← pt2_sq] at this; exact this
      have e : ∫ r in (0 : ℝ)..R, ν j r * ∑ τ : Bool, cw u (m j) (l j) τ r ^ 2 = ∑ τ : Bool, ∫ r in (0 : ℝ)..R, ν j r * cw u (m j) (l j) τ r ^ 2 := by
        simp only [Finset.mul_sum]
        exact intervalIntegral.integral_finset_sum fun τ _ => ((cν j).mul ((cwj j τ).pow 2)).intervalIntegrable _ _
      rw [e] at c
      simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      linarith
    have k := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset J)) => one j
    refine le_trans (le_of_eq ?_) (k.trans (le_of_eq ?_))
    · simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    · unfold Li
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun τ _ => ?_
      have c1 : Continuous fun r => s1 * Sa j (s1 * r) := continuous_const.mul ((cSa j).comp (continuous_const.mul continuous_id))
      have c2 : Continuous fun r => s2 * Sb j (s2 * r) := continuous_const.mul ((cSb j).comp (continuous_const.mul continuous_id))
      have k1 := ov_add (R := R) c1 c2 (cwj j τ) (1 - t) t
      have k2 := ov_add (R := R) (cS j) ((continuous_const.mul c1).add (continuous_const.mul c2)) (cwj j τ) 1 (-1) (g := fun r => (1 - t) * (s1 * Sa j (s1 * r)) + t * (s2 * Sb j (s2 * r)))
      rw [k1] at k2
      have e : ov R (fun r => S j r - ((1 - t) * (s1 * Sa j (s1 * r)) + t * (s2 * Sb j (s2 * r)))) (cw u (m j) (l j) τ) = ov R (fun r => 1 * S j r + -1 * ((1 - t) * (s1 * Sa j (s1 * r)) + t * (s2 * Sb j (s2 * r)))) (cw u (m j) (l j) τ) := by
        unfold ov; exact intervalIntegral.integral_congr fun r _ => by simp only; ring
      rw [e, k2]; ring
  -- the potentials
  have iX : ∀ {V : ℝ → ℝ}, Continuous V → Integrable fun x : E3 => V ‖x‖ * ‖u x‖ ^ 2 := fun cV => vint cu hR zu cV
  have pw : (1 - t) * (s1 ^ 2 * ∫ x, W1 (s1 * ‖x‖) * ‖u x‖ ^ 2) + t * (s2 ^ 2 * ∫ x, W2 (s2 * ‖x‖) * ‖u x‖ ^ 2) + (κ * ((∫ x, X1.V ‖x‖ * ‖u x‖ ^ 2) + (∫ x, X2.V ‖x‖ * ‖u x‖ ^ 2) + 3 * ∫ x, X3.V ‖x‖ * ‖u x‖ ^ 2) + (∫ x, Vm ‖x‖ * ‖u x‖ ^ 2) + ∑ j, ∫ x, ν j ‖x‖ * ‖u x‖ ^ 2) ≤ ∫ x, W ‖x‖ * ‖u x‖ ^ 2 := by
    have i1 := (iW1.const_mul (s1 ^ 2)).const_mul (1 - t)
    have i2 := (iW2.const_mul (s2 ^ 2)).const_mul t
    have i3 := (((iX X1.cV).add (iX X2.cV)).add ((iX X3.cV).const_mul 3)).const_mul κ
    have i4 := iX cVm
    have i5 : Integrable fun x : E3 => ∑ j, ν j ‖x‖ * ‖u x‖ ^ 2 := integrable_finsetSum _ fun j _ => iX (cν j)
    have k := integral_mono_ae ((i1.add i2).add ((i3.add i4).add i5)) iW (by
      have ne : ∀ᵐ x : E3, x ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [ne] with x hx
      have := mul_le_mul_of_nonneg_right (hW ‖x‖ (norm_pos_iff.2 hx)) (sq_nonneg ‖u x‖)
      refine le_trans (le_of_eq ?_) this
      simp only [Pi.add_apply, ← Finset.sum_mul]; ring)
    refine le_trans (le_of_eq ?_) k
    have q1 := integral_add (i1.add i2) ((i3.add i4).add i5)
    have q2 := integral_add i1 i2
    have q3 := integral_add (i3.add i4) i5
    have q4 := integral_add i3 i4
    have q5 := integral_add ((iX X1.cV).add (iX X2.cV)) ((iX X3.cV).const_mul 3)
    have q6 := integral_add (iX X1.cV) (iX X2.cV)
    simp only [Pi.add_apply] at q1 q2 q3 q4 q5 q6 ⊢
    rw [q1, q2, q3, q4, integral_const_mul κ, q5, q6, integral_const_mul (1 - t), integral_const_mul (s1 ^ 2), integral_const_mul t, integral_const_mul (s2 ^ 2), integral_const_mul 3, integral_finsetSum _ fun j _ => iX (cν j)]
  -- the charge
  have ch : (1 - t) * (s1 * (1 / 2 * ∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2)) + t * (s2 * (1 / 2 * ∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2)) = 1 / 2 * ∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2 := by
    calc _ = ((1 - t) * s1 + t * s2) * (1 / 2 * ∫ x, ‖x - pz y‖⁻¹ * ‖u x‖ ^ 2) := by ring
      _ = _ := by rw [st, one_mul]
  -- the finite rank part
  have fr : (1 - t) * Fr B (O.map fun f r => c1 * f (s1 * r)) R dd1 u + t * Fr B (O.map fun f r => c2 * f (s2 * r)) R dd2 u ≤ Fr B O R 0 u + ∫ x, Vm ‖x‖ * ‖u x‖ ^ 2 := by
    have mono : ∀ (O' : RF) (d : ℝ), dd ≤ d → Fr B O' R d u ≤ Fr B O' R dd u := fun O' d hd' => by
      unfold Fr
      refine add_le_add (Finset.sum_le_sum fun τ _ => ?_) le_rfl
      have : 0 ≤ B.l0 * ov R O'.p0 (cw u 0 0 τ) ^ 2 + ov R O'.L (cw u 0 0 τ) ^ 2 + ov R O'.A (cw u 0 0 τ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hd' this
      linarith
    refine (add_le_add (mul_le_mul_of_nonneg_left (mono _ _ hd1) u1) (mul_le_mul_of_nonneg_left (mono _ _ hd2) t0)).trans ?_
    refine le_trans ?_ (add_le_add (le_refl (Fr B O R 0 u)) vm)
    unfold Fr RF.map qz
    simp only [sum3, Fintype.sum_bool] at r0' r1' ⊢
    linarith
  unfold QY
  have hκ := mul_nonneg κ0 (le_refl (0 : ℝ))
  simp only [XB.V] at pw
  linarith [m1, m2, x1, x2, x3', li, pw, ch, fr]
end
end HR
#print axioms HR.between
