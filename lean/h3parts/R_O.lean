import R_N
open MeasureTheory Set Filter Topology Finset

/-! ### zones near the nucleus and far away: the waves carry constants, the accumulators and sources a block of their own -/
namespace HU
variable {n k : ℕ}

/-- constants `σ` for the waves, matrix `T` for accumulators and sources -/
noncomputable def dgT (σ : Fin n → ℝ) (T : Fin k → Fin k → ℝ) : Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ
  | .inl i, .inl j => if i = j then σ i else 0
  | .inl _, .inr _ => 0
  | .inr _, .inl _ => 0
  | .inr a, .inr b => T a b

lemma dgT_symm {σ : Fin n → ℝ} {T : Fin k → Fin k → ℝ} (h : ∀ a b, T a b = T b a) : ∀ i j, dgT σ T i j = dgT σ T j i := by
  rintro (i | a) (j | b)
  · show (if i = j then σ i else 0) = if j = i then σ j else 0
    by_cases e : i = j
    · subst e; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]
  · rfl
  · rfl
  · exact h a b
lemma dgT_deriv {σ : Fin n → ℝ} {T dT : ℝ → Fin k → Fin k → ℝ} {r : ℝ} (h : ∀ a b, HasDerivAt (fun r => T r a b) (dT r a b) r) : ∀ i j, HasDerivAt (fun r => dgT σ (T r) i j) (dgT (fun _ => 0) (dT r) i j) r := by
  rintro (i | a) (j | b)
  · show HasDerivAt (fun _ => if i = j then σ i else 0) (if i = j then 0 else 0) r
    rw [ite_self]; exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact h a b
lemma dgT_mvl (σ : Fin n → ℝ) (T : Fin k → Fin k → ℝ) (z : Fin n ⊕ Fin k → ℝ) (i : Fin n) : mv (dgT σ T) z (.inl i) = σ i * z (.inl i) := by
  unfold mv
  rw [Fintype.sum_sum_type]
  show ∑ j, (if i = j then σ i else 0) * z (.inl j) + ∑ a, (0 : ℝ) * z (.inr a) = _
  simp
lemma dgT_mvr (σ : Fin n → ℝ) (T : Fin k → Fin k → ℝ) (z : Fin n ⊕ Fin k → ℝ) (a : Fin k) : mv (dgT σ T) z (.inr a) = ∑ b, T a b * z (.inr b) := by
  unfold mv
  rw [Fintype.sum_sum_type]
  show ∑ j : Fin n, (0 : ℝ) * z (.inl j) + ∑ b, T a b * z (.inr b) = _
  simp
lemma dgT_qf (σ : Fin n → ℝ) (T : Fin k → Fin k → ℝ) (z : Fin n ⊕ Fin k → ℝ) : qf (dgT σ T) z = ∑ i, σ i * z (.inl i) ^ 2 + ∑ a, ∑ b, T a b * z (.inr a) * z (.inr b) := by
  rw [qf_mv, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [dgT_mvl]; ring
  · exact Finset.sum_congr rfl fun a _ => by rw [dgT_mvr, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring

/-- weighted product bound for a rectangular matrix -/
lemma rect_le {Q : Fin n → Fin k → ℝ} {q t : ℝ} (hq : ∑ i, ∑ b, Q i b ^ 2 ≤ q ^ 2) (ht : 0 < t) (w : Fin n → ℝ) (s : Fin k → ℝ) :
    -(t * ∑ b, s b ^ 2 + q ^ 2 / t * ∑ i, w i ^ 2) ≤ 2 * ∑ i, ∑ b, w i * s b * Q i b := by
  have key : ∀ i, -(t * ∑ b, s b ^ 2 * 0 + 0) ≤ (0 : ℝ) := fun _ => by simp
  -- the sum over the columns first
  set v : Fin k → ℝ := fun b => ∑ i, w i * Q i b with hv
  have e : ∑ i, ∑ b, w i * s b * Q i b = ∑ b, s b * v b := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [hv]; simp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have c : ∑ b, v b ^ 2 ≤ q ^ 2 * ∑ i, w i ^ 2 := by
    calc ∑ b, v b ^ 2 ≤ ∑ b, (∑ i, w i ^ 2) * ∑ i, Q i b ^ 2 := Finset.sum_le_sum fun b _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, w i ^ 2) * ∑ i, ∑ b, Q i b ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (∑ i, w i ^ 2) * q ^ 2 := mul_le_mul_of_nonneg_left hq (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ = _ := mul_comm _ _
  have p : ∀ b, -(t * s b ^ 2 + v b ^ 2 / t) ≤ 2 * (s b * v b) := fun b => by
    have : 0 ≤ (t * s b + v b) ^ 2 / t := by positivity
    have e : (t * s b + v b) ^ 2 / t = t * s b ^ 2 + 2 * (s b * v b) + v b ^ 2 / t := by field_simp; ring
    rw [e] at this; linarith
  have h := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => p b
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, ← e] at h
  have : (∑ b, v b ^ 2) / t ≤ q ^ 2 / t * ∑ i, w i ^ 2 := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right c ht.le
  linarith

/-- **the inequality of a zone** at one radius -/
theorem zone_pt {M : ℝ → Fin n → Fin n → ℝ} {N : ℝ → Fin n → Fin k → ℝ} {F : ℝ → Fin k → Fin n → ℝ} {κ : ℝ → Fin n → ℝ} {σ kc : Fin n → ℝ} {T dT : Fin k → Fin k → ℝ} {r d t q : ℝ}
    (hD : ∀ w : Fin n → ℝ, -(d * ∑ i, w i ^ 2) ≤ ∑ i, ∑ j, (r ^ 2 * M r i j - if i = j then kc i else 0) * w i * w j)
    (ht : 0 < t) (hT : ∀ s : Fin k → ℝ, t * ∑ a, s a ^ 2 ≤ ∑ a, ∑ b, (r * dT a b - T a b) * s a * s b)
    (hq : ∑ i, ∑ b, (r ^ 2 * N r i b + r * ∑ a, T a b * F r a i) ^ 2 ≤ q ^ 2) (hs : ∀ i, d + q ^ 2 / t ≤ kc i + σ i - 1 / κ r i * σ i ^ 2) (z : Fin n ⊕ Fin k → ℝ) :
    0 ≤ Xq r (Ab M N r) (dgT σ T) (dgT (fun _ => 0) dT) (Gb F r) eb (Kb κ r) z := by
  set w : Fin n → ℝ := fun i => z (.inl i) with hw
  set s : Fin k → ℝ := fun a => z (.inr a) with hs'
  have eA : qf (Ab M N r) z = ∑ i, ∑ j, r ^ 2 * M r i j * w i * w j + 2 * ∑ i, ∑ b, w i * s b * (r ^ 2 * N r i b) := by
    unfold qf
    simp only [Fintype.sum_sum_type, Ab, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_add_distrib]
    have e2 : ∑ a : Fin k, ∑ i : Fin n, r ^ 2 * N r i a * z (.inr a) * z (.inl i) = ∑ i, ∑ b, w i * s b * (r ^ 2 * N r i b) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    have e3 : ∑ i : Fin n, ∑ b : Fin k, r ^ 2 * N r i b * z (.inl i) * z (.inr b) = ∑ i, ∑ b, w i * s b * (r ^ 2 * N r i b) := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e2, e3]; ring
  have eG : ∑ i, mv (dgT σ T) z i * mv (Gb F r) z i = ∑ i, ∑ b, w i * s b * (r * ∑ a, T a b * F r a i) := by
    rw [Fintype.sum_sum_type]
    have g0 : ∀ i : Fin n, mv (Gb F r) z (.inl i) = 0 := fun i => by unfold mv; rw [Fintype.sum_sum_type]; simp [Gb]
    have g1 : ∀ a : Fin k, mv (Gb F r) z (.inr a) = ∑ j, r * F r a j * w j := fun a => by unfold mv; rw [Fintype.sum_sum_type]; simp [Gb, hw]
    simp only [g0, mul_zero, Finset.sum_const_zero, zero_add, g1, dgT_mvr]
    calc ∑ a, (∑ b, T a b * z (.inr b)) * ∑ j, r * F r a j * w j = ∑ a, ∑ b, ∑ j, w j * s b * (r * (T a b * F r a j)) :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ b, ∑ a, w j * s b * (r * (T a b * F r a j)) := by
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum, Finset.mul_sum]
  have eE : ∑ i, mv (dgT σ T) z i * (eb i * z i) = ∑ i, σ i * w i ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [eb, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, dgT_mvl]
    exact Finset.sum_congr rfl fun i _ => by ring
  have eK : ∑ i, Kb κ r i * mv (dgT σ T) z i ^ 2 = ∑ i, 1 / κ r i * σ i ^ 2 * w i ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [Kb, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, dgT_mvl]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold Xq
  rw [eA, eG, eE, eK, dgT_qf, dgT_qf]
  have h1 := hD w
  have h2 := hT s
  have h3 := rect_le hq ht w s
  have e1 : ∑ i, ∑ j, (r ^ 2 * M r i j - if i = j then kc i else 0) * w i * w j = ∑ i, ∑ j, r ^ 2 * M r i j * w i * w j - ∑ i, kc i * w i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, (r ^ 2 * M r i j - if i = j then kc i else 0) * w i * w j = ∑ j, r ^ 2 * M r i j * w i * w j - ∑ j, (if i = j then kc i else 0) * w i * w j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; congr 1
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  have e2 : ∑ a, ∑ b, (r * dT a b - T a b) * s a * s b = r * ∑ a, ∑ b, dT a b * s a * s b - ∑ a, ∑ b, T a b * s a * s b := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have e3 : ∑ i, ∑ b, w i * s b * (r ^ 2 * N r i b + r * ∑ a, T a b * F r a i) = ∑ i, ∑ b, w i * s b * (r ^ 2 * N r i b) + ∑ i, ∑ b, w i * s b * (r * ∑ a, T a b * F r a i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h4 : (d + q ^ 2 / t) * ∑ i, w i ^ 2 ≤ ∑ i, kc i * w i ^ 2 + ∑ i, σ i * w i ^ 2 - ∑ i, 1 / κ r i * σ i ^ 2 * w i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_right (hs i) (sq_nonneg (w i))
    linarith
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have z0 : ∑ i : Fin n, (0 : ℝ) * z (.inl i) ^ 2 = 0 := by simp
  rw [z0]
  have w1 : ∑ i, σ i * z (.inl i) ^ 2 = ∑ i, σ i * w i ^ 2 := rfl
  have w2 : ∑ a, ∑ b, T a b * z (.inr a) * z (.inr b) = ∑ a, ∑ b, T a b * s a * s b := rfl
  have w3 : ∑ a, ∑ b, dT a b * z (.inr a) * z (.inr b) = ∑ a, ∑ b, dT a b * s a * s b := rfl
  rw [w1, w2, w3]
  nlinarith [h1, h2, h3, h4]
end HU
