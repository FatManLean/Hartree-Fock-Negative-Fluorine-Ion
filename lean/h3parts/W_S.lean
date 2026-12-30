import W_R
open MeasureTheory Set Filter Topology Finset Metric

namespace HR

/-! ### Legendre coefficients of the point-charge potential after the field step -/

/-- residual kernel: `A K - B (r - y z) K` -/
noncomputable def rk2 (A B r y z : ℝ) : ℝ := A * Kc r y z - B * ((r - y * z) * Kc r y z)

/-- moments of the Coulomb kernel -/
noncomputable def mm (r s : ℝ) (k : ℕ) : ℝ := 2 / (2 * k + 1) * mu r s k

lemma Kc_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r ≠ s) (k : ℕ) : ∫ z in (-1 : ℝ)..1, (Leg.P k).eval z * Kc r s z = mm r s k := Kc_mom hr hs h k

lemma rk2_cont {A B r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y) : Continuous (rk2 A B r y) :=
  (continuous_const.mul (Kc_cont hr hy h)).sub (continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).mul (Kc_cont hr hy h)))

lemma P_mul (k : ℕ) (z : ℝ) : (2 * (k : ℝ) + 3) * (z * (Leg.P (k + 1)).eval z) = (k + 2) * (Leg.P (k + 2)).eval z + (k + 1) * (Leg.P k).eval z := by
  have h := congrArg (fun p => Polynomial.eval z p) (Leg.P_rec k)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X] at h
  linarith

section
variable {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h : r ≠ y)
include hr hy h

lemma lc_K (k : ℕ) : lc (Kc r y) k = mm r y k := Kc_mul hr hy h k

/-- coefficient of the residual kernel -/
lemma lc_rk (A B : ℝ) (k : ℕ) : lc (rk2 A B r y) (k + 1) = (A - B * r) * mm r y (k + 1) + B * y * (((k : ℝ) + 2) * mm r y (k + 2) + (k + 1) * mm r y k) / (2 * k + 3) := by
  have cK := Kc_cont hr hy h
  have ii : ∀ j, IntervalIntegrable (fun z => (Leg.P j).eval z * Kc r y z) volume (-1) 1 := fun j => ((Leg.P j).continuous.mul cK).intervalIntegrable _ _
  have e : ∀ z, (Leg.P (k + 1)).eval z * rk2 A B r y z = (A - B * r) * ((Leg.P (k + 1)).eval z * Kc r y z) +
      (B * y / (2 * k + 3) * (k + 2) * ((Leg.P (k + 2)).eval z * Kc r y z) + B * y / (2 * k + 3) * (k + 1) * ((Leg.P k).eval z * Kc r y z)) := fun z => by
    have p := P_mul k z
    have k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have q : z * (Leg.P (k + 1)).eval z = ((k + 2) * (Leg.P (k + 2)).eval z + (k + 1) * (Leg.P k).eval z) / (2 * k + 3) := by rw [eq_div_iff k3]; linarith
    unfold rk2
    have : (Leg.P (k + 1)).eval z * (A * Kc r y z - B * ((r - y * z) * Kc r y z)) = (A - B * r) * ((Leg.P (k + 1)).eval z * Kc r y z) + B * y * (z * (Leg.P (k + 1)).eval z) * Kc r y z := by ring
    rw [this, q]; field_simp
  unfold lc
  simp only [e]
  rw [intervalIntegral.integral_add ((ii _).const_mul _) (((ii _).const_mul _).add ((ii _).const_mul _)), intervalIntegral.integral_add ((ii _).const_mul _) ((ii _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Kc_mul hr hy h, Kc_mul hr hy h, Kc_mul hr hy h]
  ring

lemma lc_rk0 (A B : ℝ) : lc (rk2 A B r y) 0 = (A - B * r) * mm r y 0 + B * y * mm r y 1 := by
  have cK := Kc_cont hr hy h
  have ii : ∀ j, IntervalIntegrable (fun z => (Leg.P j).eval z * Kc r y z) volume (-1) 1 := fun j => ((Leg.P j).continuous.mul cK).intervalIntegrable _ _
  have e : ∀ z, (Leg.P 0).eval z * rk2 A B r y z = (A - B * r) * ((Leg.P 0).eval z * Kc r y z) + B * y * ((Leg.P 1).eval z * Kc r y z) := fun z => by
    unfold rk2; simp only [Leg.P, Polynomial.eval_one, Polynomial.eval_X]; ring
  unfold lc
  simp only [e]
  rw [intervalIntegral.integral_add ((ii _).const_mul _) ((ii _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Kc_mul hr hy h, Kc_mul hr hy h]
end

/-- **tail of a kernel with geometric Legendre coefficients** -/
theorem tail_geo {g : ℝ → ℝ} (cg : Continuous g) {N K : ℕ} (hNK : N ≤ K) {C q : ℝ} (hC0 : 0 ≤ C) (h0 : 0 ≤ q) (h1 : q < 1)
    (hC : ∀ k, N ≤ k → lc g k ^ 2 ≤ (2 / (2 * (k : ℝ) + 1)) ^ 2 * C * q ^ k) :
    ∫ z in (-1 : ℝ)..1, (g z - (lS g N).eval z) ^ 2 ≤ C * (∑ k ∈ Finset.Ico N K, 2 / (2 * (k : ℝ) + 1) * q ^ k + 2 / (2 * (K : ℝ) + 1) * (q ^ K / (1 - q))) := by
  refine leg_tail cg fun D hD => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geo_tail h0 h1 hNK D hD) hC0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h2 := hC k (Finset.mem_Ico.1 hk).1
  have k1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  change (2 * (k : ℝ) + 1) / 2 * lc g k ^ 2 ≤ _
  calc (2 * (k : ℝ) + 1) / 2 * lc g k ^ 2 ≤ (2 * (k : ℝ) + 1) / 2 * ((2 / (2 * (k : ℝ) + 1)) ^ 2 * C * q ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * (2 / (2 * (k : ℝ) + 1) * q ^ k) := by field_simp

/-- elementary bound for the two correction fractions -/
lemma frac_bd {N j : ℕ} (hN : 1 ≤ N) (hj : N ≤ j) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    |1 / (2 * (2 * (j : ℝ) - 1)) - s * (1 / (2 * (2 * (j : ℝ) + 3)))| ≤ 1 / (2 * (2 * (N : ℝ) - 1)) := by
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have j1 : (N : ℝ) ≤ j := by exact_mod_cast hj
  have a : 1 / (2 * (2 * (j : ℝ) - 1)) ≤ 1 / (2 * (2 * (N : ℝ) - 1)) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have b : 1 / (2 * (2 * (j : ℝ) + 3)) ≤ 1 / (2 * (2 * (j : ℝ) - 1)) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have p : 0 ≤ 1 / (2 * (2 * (j : ℝ) + 3)) := by positivity
  have c : s * (1 / (2 * (2 * (j : ℝ) + 3))) ≤ 1 * (1 / (2 * (2 * (j : ℝ) + 3))) := mul_le_mul_of_nonneg_right s1 p
  have d : 0 ≤ s * (1 / (2 * (2 * (j : ℝ) + 3))) := mul_nonneg s0 p
  rw [abs_le]; constructor <;> linarith

/-- coefficients of the residual kernel for a radius below the distance of the charge -/
lemma lc_rk_lt {r y A B : ℝ} (hr : 0 < r) (h : r < y) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (hj : N ≤ j) :
    lc (rk2 A B r y) j ^ 2 ≤ (2 / (2 * (j : ℝ) + 1)) ^ 2 * (|A / y + B / 2 * (y / r - r / y)| + |B| * (y / r) * (1 / (2 * (2 * (N : ℝ) - 1)))) ^ 2 * ((r / y) ^ 2) ^ j := by
  have hy : 0 < y := hr.trans h
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have k5 : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
  have hs : (r / y) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hy).2 h.le)
  have f := frac_bd (N := N) (j := k + 1) hN hj (s := (r / y) ^ 2) (by positivity) hs
  set c : ℝ := A / y + B / 2 * (y / r - r / y) + B * (y / r) * (1 / (2 * (2 * ((k + 1 : ℕ) : ℝ) - 1)) - (r / y) ^ 2 * (1 / (2 * (2 * ((k + 1 : ℕ) : ℝ) + 3)))) with hc
  have e : lc (rk2 A B r y) (k + 1) = 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) * c * (r / y) ^ (k + 1) := by
    rw [lc_rk hr hy h.ne, hc, div_pow r y (k + 1)]
    unfold mm mu
    rw [min_eq_left h.le, max_eq_right h.le]
    push_cast
    have e1 : (2 * ((k : ℝ) + 1) - 1) = 2 * k + 1 := by ring
    have e2 : (2 * ((k : ℝ) + 1) + 3) = 2 * k + 5 := by ring
    have e3 : (2 * ((k : ℝ) + 1) + 1) = 2 * k + 3 := by ring
    have e4 : (2 * ((k : ℝ) + 2) + 1) = 2 * k + 5 := by ring
    rw [e1, e2, e3, e4]
    have hr' := hr.ne'
    have hy' := hy.ne'
    field_simp
    ring
  have b : |c| ≤ |A / y + B / 2 * (y / r - r / y)| + |B| * (y / r) * (1 / (2 * (2 * (N : ℝ) - 1))) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hy hr)]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  rw [e, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k + 1) 2, ← sq_abs c]
  gcongr

/-- the same for a radius above the distance of the charge -/
lemma lc_rk_gt {r y A B : ℝ} (hy : 0 < y) (h : y < r) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) (hj : N ≤ j) :
    lc (rk2 A B r y) j ^ 2 ≤ (2 / (2 * (j : ℝ) + 1)) ^ 2 * (|A / r - B / 2 * (1 - (y / r) ^ 2)| + |B| * (1 / (2 * (2 * (N : ℝ) - 1)))) ^ 2 * ((y / r) ^ 2) ^ j := by
  have hr : 0 < r := hy.trans h
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have k5 : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
  have hs : (y / r) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hr).2 h.le)
  have f := frac_bd (N := N) (j := k + 1) hN hj (s := (y / r) ^ 2) (by positivity) hs
  set c : ℝ := A / r - B / 2 * (1 - (y / r) ^ 2) + B * (1 / (2 * (2 * ((k + 1 : ℕ) : ℝ) - 1)) - (y / r) ^ 2 * (1 / (2 * (2 * ((k + 1 : ℕ) : ℝ) + 3)))) with hc
  have e : lc (rk2 A B r y) (k + 1) = 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) * c * (y / r) ^ (k + 1) := by
    rw [lc_rk hr hy h.ne', hc, div_pow y r (k + 1)]
    unfold mm mu
    rw [min_eq_right h.le, max_eq_left h.le]
    push_cast
    have e1 : (2 * ((k : ℝ) + 1) - 1) = 2 * k + 1 := by ring
    have e2 : (2 * ((k : ℝ) + 1) + 3) = 2 * k + 5 := by ring
    have e3 : (2 * ((k : ℝ) + 1) + 1) = 2 * k + 3 := by ring
    have e4 : (2 * ((k : ℝ) + 2) + 1) = 2 * k + 5 := by ring
    rw [e1, e2, e3, e4]
    have hr' := hr.ne'
    have hy' := hy.ne'
    field_simp
    ring
  have b : |c| ≤ |A / r - B / 2 * (1 - (y / r) ^ 2)| + |B| * (1 / (2 * (2 * (N : ℝ) - 1))) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  rw [e, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (k + 1) 2, ← sq_abs c]
  gcongr

end HR

#print axioms HR.tail_geo
#print axioms HR.lc_rk_lt
#print axioms HR.lc_rk_gt
