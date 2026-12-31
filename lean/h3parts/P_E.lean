import P_D
open MeasureTheory Set Filter Topology Finset

/-! ### the finite rank part and the linear part between two distances (one real component) -/
namespace HR
noncomputable section

/-- a continuous envelope with a bound of its integral -/
structure Ev (R : ℝ) where
  F : ℝ → ℝ
  N : ℝ
  c : Continuous F
  n : ∫ r in (0 : ℝ)..R, F r ≤ N
/-- weighted integral of a product potential -/
def IV {R : ℝ} (A B : Ev R) (w : ℝ → ℝ) : ℝ := ∫ r in (0 : ℝ)..R, lpp A.F A.N B.F B.N r * w r ^ 2
/-- potential of a list of products -/
def VL {R : ℝ} (l : List (ℝ × Ev R × Ev R)) (r : ℝ) : ℝ := (l.map fun x => x.1 * lpp x.2.1.F x.2.1.N x.2.2.F x.2.2.N r).sum
lemma lpp_c {R : ℝ} (A B : Ev R) : Continuous (lpp A.F A.N B.F B.N) := continuous_const.mul ((A.c.mul continuous_const).add (B.c.mul continuous_const))
lemma VL_c {R : ℝ} : ∀ l : List (ℝ × Ev R × Ev R), Continuous (VL l)
  | [] => continuous_const
  | x :: l => by
    show Continuous fun r => x.1 * lpp x.2.1.F x.2.1.N x.2.2.F x.2.2.N r + VL l r
    exact (continuous_const.mul (lpp_c _ _)).add (VL_c l)
lemma VL_int {R : ℝ} {w : ℝ → ℝ} (cw : Continuous w) : ∀ l : List (ℝ × Ev R × Ev R), ∫ r in (0 : ℝ)..R, VL l r * w r ^ 2 = (l.map fun x => x.1 * IV x.2.1 x.2.2 w).sum
  | [] => by simp [VL]
  | x :: l => by
    have j1 : IntervalIntegrable (fun r => x.1 * (lpp x.2.1.F x.2.1.N x.2.2.F x.2.2.N r * w r ^ 2)) volume 0 R := (continuous_const.mul ((lpp_c _ _).mul (cw.pow 2))).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun r => VL l r * w r ^ 2) volume 0 R := ((VL_c l).mul (cw.pow 2)).intervalIntegrable _ _
    rw [List.map_cons, List.sum_cons, ← VL_int cw l]
    unfold IV
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add j1 j2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show (x.1 * lpp x.2.1.F x.2.1.N x.2.2.F x.2.2.N r + VL l r) * w r ^ 2 = _
    ring

/-- a function at a distance and at its two neighbours, with envelopes of the function, of the difference and of the interpolation error -/
structure Tri (R t : ℝ) where
  f : ℝ → ℝ
  f1 : ℝ → ℝ
  f2 : ℝ → ℝ
  cf : Continuous f
  c1 : Continuous f1
  c2 : Continuous f2
  F : Ev R
  D : Ev R
  E : Ev R
  hF : ∀ r, 0 < r → |f r| ≤ F.F r
  hD : ∀ r, 0 < r → |f2 r - f1 r| ≤ D.F r
  hE : ∀ r, 0 < r → |f r - ((1 - t) * f1 r + t * f2 r)| ≤ E.F r
namespace Tri
variable {R t : ℝ} (T : Tri R t)
def d (r : ℝ) : ℝ := T.f2 r - T.f1 r
def e (r : ℝ) : ℝ := T.f r - ((1 - t) * T.f1 r + t * T.f2 r)
lemma cd : Continuous T.d := T.c2.sub T.c1
lemma ce : Continuous T.e := T.cf.sub ((continuous_const.mul T.c1).add (continuous_const.mul T.c2))
end Tri

section
variable {R t : ℝ} {w : ℝ → ℝ}
lemma ov_d (cw : Continuous w) (T : Tri R t) : ov R T.d w = ov R T.f2 w - ov R T.f1 w := by
  have := ov_add (R := R) T.c2 T.c1 cw 1 (-1)
  rw [one_mul] at this
  rw [show ov R T.f2 w - ov R T.f1 w = ov R T.f2 w + -1 * ov R T.f1 w by ring, ← this]
  unfold ov Tri.d; exact intervalIntegral.integral_congr fun r _ => by simp only; ring
lemma ov_e (cw : Continuous w) (T : Tri R t) : ov R T.e w = ov R T.f w - ((1 - t) * ov R T.f1 w + t * ov R T.f2 w) := by
  have k := ov_add (R := R) T.c1 T.c2 cw (1 - t) t
  have := ov_add (R := R) T.cf ((continuous_const.mul T.c1).add (continuous_const.mul T.c2)) cw 1 (-1) (f := T.f) (g := fun r => (1 - t) * T.f1 r + t * T.f2 r)
  rw [one_mul, k] at this
  rw [show ov R T.f w - ((1 - t) * ov R T.f1 w + t * ov R T.f2 w) = ov R T.f w + -1 * ((1 - t) * ov R T.f1 w + t * ov R T.f2 w) by ring, ← this]
  unfold ov Tri.e; exact intervalIntegral.integral_congr fun r _ => by simp only; ring

lemma bFE (hR : 0 ≤ R) (cw : Continuous w) (S T : Tri R t) : |ov R S.f w * ov R T.e w| ≤ IV S.F T.E w := ov_mul hR cw S.cf T.ce S.F.c T.E.c S.hF T.hE S.F.n T.E.n
lemma bDD (hR : 0 ≤ R) (cw : Continuous w) (S T : Tri R t) : |ov R S.d w * ov R T.d w| ≤ IV S.D T.D w := ov_mul hR cw S.cd T.cd S.D.c T.D.c S.hD T.hD S.D.n T.D.n
lemma bEE (hR : 0 ≤ R) (cw : Continuous w) (S T : Tri R t) : |ov R S.e w * ov R T.e w| ≤ IV S.E T.E w := ov_mul hR cw S.ce T.ce S.E.c T.E.c S.hE T.hE S.E.n T.E.n

lemma abs_c {b x y : ℝ} (h : |x| ≤ y) : |b * x| ≤ |b| * y := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- losses of a pair `b x² + 2 x y` -/
def l1V (b t : ℝ) {R : ℝ} (p g : Tri R t) : List (ℝ × Ev R × Ev R) :=
  [(t * (1 - t) * |b|, p.D, p.D), (2 * (t * (1 - t)), p.D, g.D), (2 * |b|, p.F, p.E), (2, p.F, g.E), (2, g.F, p.E), (|b|, p.E, p.E), (2, p.E, g.E)]

/-- **degree one**: everything as a local potential -/
theorem rank1_step (hR : 0 ≤ R) (cw : Continuous w) (t0 : 0 ≤ t) (t1 : t ≤ 1) (b : ℝ) (p g : Tri R t) :
    (1 - t) * (b * ov R p.f1 w ^ 2 + 2 * (ov R p.f1 w * ov R g.f1 w)) + t * (b * ov R p.f2 w ^ 2 + 2 * (ov R p.f2 w * ov R g.f2 w)) ≤
      b * ov R p.f w ^ 2 + 2 * (ov R p.f w * ov R g.f w) + ∫ r in (0 : ℝ)..R, VL (l1V b t p g) r * w r ^ 2 := by
  have v0 : 0 ≤ t * (1 - t) := mul_nonneg t0 (sub_nonneg.2 t1)
  rw [VL_int cw]
  simp only [l1V, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have a1 := (abs_le.1 (abs_c (b := b) (bDD hR cw p p))).2
  have a2 := (abs_le.1 (bDD hR cw p g)).2
  have a3 := (abs_le.1 (abs_c (b := b) (bFE hR cw p p))).1
  have a4 := (abs_le.1 (bFE hR cw p g)).1
  have a5 := (abs_le.1 (bFE hR cw g p)).1
  have a6 := (abs_le.1 (abs_c (b := b) (bEE hR cw p p))).2
  have a7 := (abs_le.1 (bEE hR cw p g)).2
  have m1 := mul_le_mul_of_nonneg_left a1 v0
  have m2 := mul_le_mul_of_nonneg_left a2 v0
  rw [ov_d cw, ov_d cw] at m2
  rw [ov_d cw] at m1
  rw [ov_e cw] at a3 a4 a5 a6 a7
  rw [ov_e cw] at a7
  nlinarith

/-- one square of the node losses -/
lemma sq_node {x x1 x2 η : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hη : 0 < η) : (1 - η) * x ^ 2 - 1 / η * (x - ((1 - t) * x1 + t * x2)) ^ 2 ≤ (1 - t) * x1 ^ 2 + t * x2 ^ 2 := by
  have h1 : ((1 - t) * x1 + t * x2) ^ 2 ≤ (1 - t) * x1 ^ 2 + t * x2 ^ 2 := by nlinarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (sq_nonneg (x1 - x2))]
  set e := x - ((1 - t) * x1 + t * x2) with he
  have h2 : (1 - t) * x1 + t * x2 = x - e := by rw [he]; ring
  rw [h2] at h1
  refine le_trans ?_ h1
  have : 0 ≤ (η * x - e) ^ 2 / η := by positivity
  have k : (η * x - e) ^ 2 / η = η * x ^ 2 - 2 * x * e + 1 / η * e ^ 2 := by field_simp; ring
  rw [k] at this
  nlinarith [sq_nonneg e]

/-- losses of the degree zero part -/
def l0V (b00 b01 b11 dd l0 η cL cA t : ℝ) {R : ℝ} (p0 p1 g0 g1 L A : Tri R t) (ρL ρA : Ev R) : List (ℝ × Ev R × Ev R) :=
  [(2 * (t * (1 - t)) * |b01|, p0.D, p1.D), (t * (1 - t) * |b11|, p1.D, p1.D), (2 * (t * (1 - t)), p1.D, g1.D), (2 * |b01|, p1.F, p0.E), (2 * |b11|, p1.F, p1.E), (2, p1.F, g1.E), (2, g0.F, p0.E), (2, g1.F, p1.E),
    (|b00|, p0.E, p0.E), (2 * |b01|, p0.E, p1.E), (|b11|, p1.E, p1.E), (2, p0.E, g0.E), (2, p1.E, g1.E), (dd * (1 / η) * l0, p0.E, p0.E), (dd * (1 / η), L.E, L.E), (dd * (1 / η), A.E, A.E), (cL, ρL, ρL), (cA, ρA, ρA)]

/-- **degree zero**: the first differences and the second order errors of the first orbital are paid by the squares of `L` and `A` of the nodes -/
theorem rank0_step (hR : 0 ≤ R) (cw : Continuous w) (t0 : 0 ≤ t) (t1 : t ≤ 1) {b00 b01 b11 dd l0 η κL κA : ℝ} (hb : 0 < b00) (hd : 0 < dd) (hl : 0 < l0) (hη : 0 < η) (hη1 : η < 1) (p0 p1 g0 g1 L A : Tri R t) (ρL ρA : Ev R)
    (hL : ∀ r, 0 < r → |(p0.d r + g0.d r / b00) - κL * L.f r| ≤ ρL.F r) (hA : ∀ r, 0 < r → |(b00 * p0.e r + b01 * p1.e r + g0.e r) - κA * A.f r| ≤ ρA.F r)
    (kL : t * (1 - t) * b00 * ((1 + η) * κL ^ 2) ≤ dd * (1 - η)) (kA : 1 / (dd * (1 - η) * l0) * ((1 + η) * κA ^ 2) ≤ dd * (1 - η)) :
    let q := fun x y z v : ℝ => b00 * x ^ 2 + 2 * b01 * (x * y) + b11 * y ^ 2 + 2 * (x * z) + 2 * (y * v)
    (1 - t) * (q (ov R p0.f1 w) (ov R p1.f1 w) (ov R g0.f1 w) (ov R g1.f1 w) - dd * (l0 * ov R p0.f1 w ^ 2 + ov R L.f1 w ^ 2 + ov R A.f1 w ^ 2)) +
      t * (q (ov R p0.f2 w) (ov R p1.f2 w) (ov R g0.f2 w) (ov R g1.f2 w) - dd * (l0 * ov R p0.f2 w ^ 2 + ov R L.f2 w ^ 2 + ov R A.f2 w ^ 2)) ≤
      q (ov R p0.f w) (ov R p1.f w) (ov R g0.f w) (ov R g1.f w) + ∫ r in (0 : ℝ)..R, VL (l0V b00 b01 b11 dd l0 η (t * (1 - t) * b00 * (1 + 1 / η)) (1 / (dd * (1 - η) * l0) * (1 + 1 / η)) t p0 p1 g0 g1 L A ρL ρA) r * w r ^ 2 := by
  intro q
  have v0 : 0 ≤ t * (1 - t) := mul_nonneg t0 (sub_nonneg.2 t1)
  have h1 : 0 < 1 - η := by linarith
  -- the two main squares
  have cL : Continuous fun r => p0.d r + g0.d r / b00 := p0.cd.add (g0.cd.div_const _)
  have cA : Continuous fun r => b00 * p0.e r + b01 * p1.e r + g0.e r := ((continuous_const.mul p0.ce).add (continuous_const.mul p1.ce)).add g0.ce
  have mL := ov_main hR cw cL L.cf ρL.c (mul_nonneg v0 hb.le) hη hL ρL.n kL
  have mA := ov_main hR cw cA A.cf ρA.c (A := 1 / (dd * (1 - η) * l0)) (by positivity) hη hA ρA.n kA
  have eL : ov R (fun r => p0.d r + g0.d r / b00) w = ov R p0.d w + ov R g0.d w / b00 := by
    have := ov_add (R := R) p0.cd g0.cd cw 1 (1 / b00)
    rw [one_mul, one_div_mul_eq_div] at this
    rw [← this]; unfold ov; exact intervalIntegral.integral_congr fun r _ => by simp only; ring
  have eA : ov R (fun r => b00 * p0.e r + b01 * p1.e r + g0.e r) w = b00 * ov R p0.e w + b01 * ov R p1.e w + ov R g0.e w := by
    have k1 := ov_add (R := R) p0.ce p1.ce cw b00 b01
    have k2 := ov_add (R := R) (f := fun r => b00 * p0.e r + b01 * p1.e r) ((continuous_const.mul p0.ce).add (continuous_const.mul p1.ce)) g0.ce cw 1 1
    rw [one_mul, one_mul, k1] at k2
    rw [← k2]; unfold ov; exact intervalIntegral.integral_congr fun r _ => by simp only; ring
  have iL : ∫ r in (0 : ℝ)..R, t * (1 - t) * b00 * (1 + 1 / η) * lpp ρL.F ρL.N ρL.F ρL.N r * w r ^ 2 = t * (1 - t) * b00 * (1 + 1 / η) * IV ρL ρL w := by
    unfold IV; rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun r _ => by ring
  have iA : ∫ r in (0 : ℝ)..R, 1 / (dd * (1 - η) * l0) * (1 + 1 / η) * lpp ρA.F ρA.N ρA.F ρA.N r * w r ^ 2 = 1 / (dd * (1 - η) * l0) * (1 + 1 / η) * IV ρA ρA w := by
    unfold IV; rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun r _ => by ring
  rw [eL, iL] at mL
  rw [eA, iA] at mA
  rw [VL_int cw]
  simp only [l0V, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  -- products
  have a1 := mul_le_mul_of_nonneg_left (abs_le.1 (abs_c (b := b01) (bDD hR cw p0 p1))).2 v0
  have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (abs_c (b := b11) (bDD hR cw p1 p1))).2 v0
  have a3 := mul_le_mul_of_nonneg_left (abs_le.1 (bDD hR cw p1 g1)).2 v0
  have a4 := (abs_le.1 (abs_c (b := b01) (bFE hR cw p1 p0))).1
  have a5 := (abs_le.1 (abs_c (b := b11) (bFE hR cw p1 p1))).1
  have a6 := (abs_le.1 (bFE hR cw p1 g1)).1
  have a7 := (abs_le.1 (bFE hR cw g0 p0)).1
  have a8 := (abs_le.1 (bFE hR cw g1 p1)).1
  have a9 := (abs_le.1 (abs_c (b := b00) (bEE hR cw p0 p0))).2
  have a10 := (abs_le.1 (abs_c (b := b01) (bEE hR cw p0 p1))).2
  have a11 := (abs_le.1 (abs_c (b := b11) (bEE hR cw p1 p1))).2
  have a12 := (abs_le.1 (bEE hR cw p0 g0)).2
  have a13 := (abs_le.1 (bEE hR cw p1 g1)).2
  have ddη : 0 ≤ dd * (1 / η) := by positivity
  have a14 := mul_le_mul_of_nonneg_left (abs_le.1 (bEE hR cw p0 p0)).2 (mul_nonneg ddη hl.le)
  have a15 := mul_le_mul_of_nonneg_left (abs_le.1 (bEE hR cw L L)).2 ddη
  have a16 := mul_le_mul_of_nonneg_left (abs_le.1 (bEE hR cw A A)).2 ddη
  -- squares of the nodes
  have s0 := mul_le_mul_of_nonneg_left (sq_node (x := ov R p0.f w) (x1 := ov R p0.f1 w) (x2 := ov R p0.f2 w) t0 t1 hη) (mul_nonneg hd.le hl.le)
  have s1 := mul_le_mul_of_nonneg_left (sq_node (x := ov R L.f w) (x1 := ov R L.f1 w) (x2 := ov R L.f2 w) t0 t1 hη) hd.le
  have s2 := mul_le_mul_of_nonneg_left (sq_node (x := ov R A.f w) (x1 := ov R A.f1 w) (x2 := ov R A.f2 w) t0 t1 hη) hd.le
  rw [← ov_e cw] at s0 s1 s2
  -- the product of the first orbital with its second order error
  set Kx := b00 * ov R p0.e w + b01 * ov R p1.e w + ov R g0.e w with hK
  have pk : -(2 * (ov R p0.f w * Kx)) ≤ dd * (1 - η) * l0 * ov R p0.f w ^ 2 + 1 / (dd * (1 - η) * l0) * Kx ^ 2 := by
    set c := dd * (1 - η) * l0 with hc
    have c0 : 0 < c := by positivity
    have : 0 ≤ (c * ov R p0.f w + Kx) ^ 2 / c := by positivity
    have k : (c * ov R p0.f w + Kx) ^ 2 / c = c * ov R p0.f w ^ 2 + 2 * (ov R p0.f w * Kx) + 1 / c * Kx ^ 2 := by field_simp; ring
    rw [k] at this; linarith
  -- completing the square in the differences
  have pd : t * (1 - t) * (b00 * ov R p0.d w ^ 2 + 2 * (ov R p0.d w * ov R g0.d w)) ≤ t * (1 - t) * b00 * (ov R p0.d w + ov R g0.d w / b00) ^ 2 := by
    have k : b00 * (ov R p0.d w + ov R g0.d w / b00) ^ 2 = b00 * ov R p0.d w ^ 2 + 2 * (ov R p0.d w * ov R g0.d w) + ov R g0.d w ^ 2 / b00 := by field_simp; ring
    have n : 0 ≤ ov R g0.d w ^ 2 / b00 := by positivity
    rw [mul_assoc (t * (1 - t)), k]
    exact mul_le_mul_of_nonneg_left (by linarith) v0
  -- the exact identity
  have id : ∀ x x1 x2 y y1 y2 z z1 z2 v v1 v2 : ℝ, (1 - t) * q x1 y1 z1 v1 + t * q x2 y2 z2 v2 - q x y z v =
      t * (1 - t) * q (x2 - x1) (y2 - y1) (z2 - z1) (v2 - v1) -
        2 * (b00 * (x * (x - ((1 - t) * x1 + t * x2))) + b01 * (x * (y - ((1 - t) * y1 + t * y2)) + y * (x - ((1 - t) * x1 + t * x2))) + b11 * (y * (y - ((1 - t) * y1 + t * y2))) + (x * (z - ((1 - t) * z1 + t * z2)) + z * (x - ((1 - t) * x1 + t * x2))) + (y * (v - ((1 - t) * v1 + t * v2)) + v * (y - ((1 - t) * y1 + t * y2)))) +
        q (x - ((1 - t) * x1 + t * x2)) (y - ((1 - t) * y1 + t * y2)) (z - ((1 - t) * z1 + t * z2)) (v - ((1 - t) * v1 + t * v2)) := fun x x1 x2 y y1 y2 z z1 z2 v v1 v2 => by simp only [q]; ring
  have I := id (ov R p0.f w) (ov R p0.f1 w) (ov R p0.f2 w) (ov R p1.f w) (ov R p1.f1 w) (ov R p1.f2 w) (ov R g0.f w) (ov R g0.f1 w) (ov R g0.f2 w) (ov R g1.f w) (ov R g1.f1 w) (ov R g1.f2 w)
  rw [← ov_e cw p0, ← ov_e cw p1, ← ov_e cw g0, ← ov_e cw g1, ← ov_d cw p0, ← ov_d cw p1, ← ov_d cw g0, ← ov_d cw g1] at I
  simp only [q] at I ⊢
  rw [hK] at pk mA
  linarith [I, pk, pd, mL, mA, s0, s1, s2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]

/-- **linear terms**: an error in the source is paid by a small potential and a small constant -/
lemma lin_step (hR : 0 ≤ R) (cw : Continuous w) {f ν m : ℝ → ℝ} (cf : Continuous f) (cν : Continuous ν) (cm : Continuous m) (ν0 : ∀ r, 0 ≤ ν r) (m0 : ∀ r, 0 ≤ m r) (h : ∀ r, 0 < r → f r ^ 2 ≤ ν r * m r) (x : ℝ) :
    -((∫ r in (0 : ℝ)..R, ν r * w r ^ 2) + x ^ 2 * ∫ r in (0 : ℝ)..R, m r) ≤ 2 * (x * ov R f w) := by
  have j1 : IntervalIntegrable (fun r => ν r * w r ^ 2) volume 0 R := (cν.mul (cw.pow 2)).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun r => x ^ 2 * m r) volume 0 R := (continuous_const.mul cm).intervalIntegrable _ _
  have j3 : IntervalIntegrable (fun r => 2 * x * (f r * w r)) volume 0 R := (continuous_const.mul (cf.mul cw)).intervalIntegrable _ _
  have e : 2 * (x * ov R f w) = ∫ r in (0 : ℝ)..R, 2 * x * (f r * w r) := by unfold ov; rw [intervalIntegral.integral_const_mul]; ring
  rw [e, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add j1 j2, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hR (j1.add j2).neg j3 fun r hr => ?_
  have k := h r hr.1
  have s1 : (x * (f r * w r)) ^ 2 ≤ (x ^ 2 * m r) * (ν r * w r ^ 2) := by
    have := mul_le_mul_of_nonneg_left k (mul_nonneg (sq_nonneg x) (sq_nonneg (w r)))
    nlinarith
  have p1 : 0 ≤ x ^ 2 * m r := mul_nonneg (sq_nonneg _) (m0 r)
  have p2 : 0 ≤ ν r * w r ^ 2 := mul_nonneg (ν0 r) (sq_nonneg _)
  show -(ν r * w r ^ 2 + x ^ 2 * m r) ≤ 2 * x * (f r * w r)
  nlinarith [abs_le_of_sq_le_sq' (show (2 * (x * (f r * w r))) ^ 2 ≤ (ν r * w r ^ 2 + x ^ 2 * m r) ^ 2 by nlinarith [sq_nonneg (ν r * w r ^ 2 - x ^ 2 * m r)]) (add_nonneg p2 p1)]
end
end
end HR
#print axioms HR.rank1_step
#print axioms HR.rank0_step
#print axioms HR.lin_step
