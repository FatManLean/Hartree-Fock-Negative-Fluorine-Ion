import T_J
import W_R
open Finset

/-! ### the normalised angular coefficients and their recursion -/
namespace HR
noncomputable section

/-- square of the norm -/
def ngl (m l : ℕ) : ℝ := Im m (Pd m l) (Pd m l)

lemma ngl_zero (l : ℕ) : ngl 0 l = 2 / (2 * l + 1) := by
  unfold ngl Im
  rw [pow_zero, one_mul]; exact Leg.nrm l

lemma ngl_succ (m l : ℕ) : ngl (m + 1) l = ((l : ℝ) - m) * (l + m + 1) * ngl m l := by
  have h := Im_step m l (Pd m l)
  rw [← Pd_succ] at h
  unfold ngl; rw [h]; push_cast; ring

lemma ngl_ratio (k : ℕ) : ∀ m : ℕ, ((k : ℝ) + 1 - m) * (2 * k + 3) * ngl m (k + 1) = (2 * k + 1) * (k + 1 + m) * ngl m k
  | 0 => by
    rw [ngl_zero, ngl_zero]; push_cast
    have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * ((k : ℝ) + 1) + 1) ≠ 0 := by positivity
    field_simp; ring
  | m + 1 => by
    have h := ngl_ratio k m
    rw [ngl_succ, ngl_succ]; push_cast
    linear_combination ((k : ℝ) - m) * (k + m + 2) * h

lemma ngl_pos {m l : ℕ} (h : m ≤ l) : 0 < ngl m l := Im_pos (Pd_ne h)
lemma nl_eq (m l : ℕ) : nl m l = 1 / √(ngl m l) := rfl
lemma nl_pos {m l : ℕ} (h : m ≤ l) : 0 < nl m l := by rw [nl_eq]; exact one_div_pos.2 (Real.sqrt_pos.2 (ngl_pos h))
lemma nl_sq {m l : ℕ} (h : m ≤ l) : nl m l ^ 2 * ngl m l = 1 := by
  rw [nl_eq, div_pow, one_pow, Real.sq_sqrt (ngl_pos h).le]; exact one_div_mul_cancel (ngl_pos h).ne'

/-- matrix elements of the height between neighbours -/
def aq (m k : ℕ) : ℝ := √((((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) / ((2 * k + 1) * (2 * k + 3)))
lemma aq_nn (m k : ℕ) : 0 ≤ aq m k := Real.sqrt_nonneg _
lemma aq_sq {m k : ℕ} (h : m ≤ k + 1) : aq m k ^ 2 * ((2 * k + 1) * (2 * k + 3)) = ((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 := by
  have h' : (m : ℝ) ≤ k + 1 := by exact_mod_cast h
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have p : (0 : ℝ) < (2 * k + 1) * (2 * k + 3) := by positivity
  unfold aq
  rw [Real.sq_sqrt (div_nonneg (by nlinarith) p.le), div_mul_cancel₀ _ p.ne']

lemma sq_inj {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  rw [← abs_of_nonneg ha, ← abs_of_nonneg hb]; exact (sq_eq_sq_iff_abs_eq_abs a b).1 h

lemma nl_up {m k : ℕ} (h : m ≤ k) : nl m k * ((k : ℝ) + 1 - m) = aq m k * (2 * k + 1) * nl m (k + 1) := by
  have h' : (m : ℝ) ≤ k := by exact_mod_cast h
  have a := nl_sq h; have b := nl_sq (h.trans (Nat.le_succ k)); have c := aq_sq (h.trans (Nat.le_succ k)); have r := ngl_ratio k m
  refine sq_inj (mul_nonneg (nl_pos h).le (by linarith)) (mul_nonneg (mul_nonneg (aq_nn _ _) (by positivity)) (nl_pos (h.trans (Nat.le_succ k))).le) ?_
  have p1 := ngl_pos h; have p2 := ngl_pos (h.trans (Nat.le_succ k))
  have e1 : nl m k ^ 2 = 1 / ngl m k := eq_div_of_mul_eq p1.ne' a
  have e2 : nl m (k + 1) ^ 2 = 1 / ngl m (k + 1) := eq_div_of_mul_eq p2.ne' b
  rw [mul_pow, mul_pow, mul_pow, e1, e2]
  have q3 : (0 : ℝ) < 2 * k + 3 := by positivity
  have e3 : aq m k ^ 2 * (2 * k + 1) ^ 2 * (2 * k + 3) = (((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) * (2 * k + 1) := by linear_combination (2 * (k : ℝ) + 1) * c
  rw [mul_one_div, one_div_mul_eq_div, div_eq_div_iff p1.ne' p2.ne']
  refine mul_right_cancel₀ q3.ne' ?_
  linear_combination ((k : ℝ) + 1 - m) * r - ngl m k * e3

lemma nl_dn {m k : ℕ} (h : m ≤ k) : nl m (k + 1) * ((k : ℝ) + 1 + m) = aq m k * (2 * k + 3) * nl m k := by
  have h' : (m : ℝ) ≤ k := by exact_mod_cast h
  have a := nl_sq h; have b := nl_sq (h.trans (Nat.le_succ k)); have c := aq_sq (h.trans (Nat.le_succ k)); have r := ngl_ratio k m
  refine sq_inj (mul_nonneg (nl_pos (h.trans (Nat.le_succ k))).le (by positivity)) (mul_nonneg (mul_nonneg (aq_nn _ _) (by positivity)) (nl_pos h).le) ?_
  have p1 := ngl_pos h; have p2 := ngl_pos (h.trans (Nat.le_succ k))
  have e1 : nl m k ^ 2 = 1 / ngl m k := eq_div_of_mul_eq p1.ne' a
  have e2 : nl m (k + 1) ^ 2 = 1 / ngl m (k + 1) := eq_div_of_mul_eq p2.ne' b
  rw [mul_pow, mul_pow, mul_pow, e1, e2]
  have q1 : (0 : ℝ) < 2 * k + 1 := by positivity
  have e3 : aq m k ^ 2 * (2 * k + 3) ^ 2 * (2 * k + 1) = (((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) * (2 * k + 3) := by linear_combination (2 * (k : ℝ) + 3) * c
  rw [mul_one_div, one_div_mul_eq_div, div_eq_div_iff p2.ne' p1.ne']
  refine mul_right_cancel₀ q1.ne' ?_
  linear_combination -((k : ℝ) + 1 + m) * r - ngl m (k + 1) * e3

/-- normalised coefficient of a polynomial -/
def Mq (m l : ℕ) (q : Polynomial ℝ) (k : ℕ) : ℝ := nl m k * nl m l * Leg.I (q * ((1 - Polynomial.X ^ 2) ^ m * (Pd m k * Pd m l)))

lemma Mq_add (m l : ℕ) (p q : Polynomial ℝ) (k : ℕ) : Mq m l (p + q) k = Mq m l p k + Mq m l q k := by
  unfold Mq; rw [add_mul, Leg.I_add]; ring
lemma Mq_C (m l : ℕ) (a : ℝ) (q : Polynomial ℝ) (k : ℕ) : Mq m l (Polynomial.C a * q) k = a * Mq m l q k := by
  unfold Mq; rw [mul_assoc (Polynomial.C a) q, Leg.I_C]; ring

/-- **multiplication by the height** -/
theorem Mq_X (m l : ℕ) (q : Polynomial ℝ) (i : ℕ) :
    Mq m l (Polynomial.X * q) (m + i) = aq m (m + i) * Mq m l q (m + i + 1) + (if i = 0 then 0 else aq m (m + i - 1) * Mq m l q (m + i - 1)) := by
  set w : Polynomial ℝ := (1 - Polynomial.X ^ 2) ^ m with hw
  -- the general step, for degree `k + 1`
  have st : ∀ k : ℕ, (2 * (k : ℝ) + 3) * Leg.I (Polynomial.X * q * (w * (Pd m (k + 1) * Pd m l))) =
      ((k : ℝ) + 2 - m) * Leg.I (q * (w * (Pd m (k + 2) * Pd m l))) + ((k : ℝ) + 1 + m) * Leg.I (q * (w * (Pd m k * Pd m l))) := fun k => by
    have h := Pd_rec k m
    rw [← Leg.I_C, ← Leg.I_C, ← Leg.I_C, ← Leg.I_add]; congr 1
    simp only [map_mul, map_add, map_sub, map_natCast, map_one, map_ofNat]
    linear_combination q * w * Pd m l * h
  rcases i with _ | i
  · rw [if_pos rfl, add_zero, add_zero]
    rcases m with _ | m
    · -- degree and order zero
      have a : aq 0 0 * nl 0 1 = nl 0 0 := by have := nl_up (le_refl 0); push_cast at this; linarith
      unfold Mq
      have e : Polynomial.X * q * (w * (Pd 0 0 * Pd 0 l)) = q * (w * (Pd 0 1 * Pd 0 l)) := by rw [← Pd_zero_one]; ring
      rw [← hw, e, ← a]; ring
    · have h := st m
      have z : Pd (m + 1) m = 0 := by
        unfold Pd
        exact Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt (P_deg m).1 (Nat.lt_succ_self m))
      rw [z, zero_mul, mul_zero, mul_zero, show Leg.I 0 = 0 by simp [Leg.I], mul_zero, add_zero] at h
      have a := nl_up (le_refl (m + 1))
      push_cast at h a
      unfold Mq; rw [← hw]
      have p : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      refine mul_left_cancel₀ p ?_
      linear_combination nl (m + 1) (m + 1) * nl (m + 1) l * h + nl (m + 1) l * Leg.I (q * (w * (Pd (m + 1) (m + 2) * Pd (m + 1) l))) * a
  · rw [if_neg (by omega), show m + (i + 1) = (m + i) + 1 by omega, show m + i + 1 - 1 = m + i by omega]
    have h := st (m + i)
    have a := nl_up (show m ≤ m + i + 1 by omega); have b := nl_dn (show m ≤ m + i by omega)
    push_cast at h a b
    unfold Mq; rw [← hw]
    have p : (2 * ((m : ℝ) + i) + 3) ≠ 0 := by positivity
    refine mul_left_cancel₀ p ?_
    linear_combination nl m (m + i + 1) * nl m l * h + nl m l * Leg.I (q * (w * (Pd m (m + i + 2) * Pd m l))) * a +
      nl m l * Leg.I (q * (w * (Pd m (m + i) * Pd m l))) * b

/-- normalised angular coefficient -/
def mc (m l j i : ℕ) : ℝ := Mq m l (Leg.P j) (m + i)

lemma mc_eq (m l j i : ℕ) : mc m l j i = nl m (m + i) * nl m l * ga m j (m + i) l := rfl

lemma mc_zero {m l : ℕ} (h : m ≤ l) (i : ℕ) : mc m l 0 i = if m + i = l then 1 else 0 := by
  have e : ga m 0 (m + i) l = Im m (Pd m (m + i)) (Pd m l) := by unfold ga Im; rw [show Leg.P 0 = 1 by simp [Leg.P], one_mul]
  rw [mc_eq, e]
  split_ifs with hi
  · rw [hi]; have := nl_sq h; unfold ngl at this; linarith
  · rw [Im_orth (by omega) h hi, mul_zero]

/-- the tridiagonal matrix of the height -/
def tX (m : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ := aq m (m + i) * v (i + 1) + (if i = 0 then 0 else aq m (m + i - 1) * v (i - 1))

lemma mc_one (m l i : ℕ) : mc m l 1 i = tX m (mc m l 0) i := by
  unfold mc tX
  rw [show Leg.P 1 = Polynomial.X * Leg.P 0 by simp [Leg.P], Mq_X, add_assoc m i 1]
  rcases i with _ | i
  · rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (Nat.succ_ne_zero i), if_neg (Nat.succ_ne_zero i), show m + (i + 1) - 1 = m + (i + 1 - 1) by omega]

/-- **recursion of the normalised coefficients** -/
theorem mc_rec (m l j i : ℕ) : ((j : ℝ) + 2) * mc m l (j + 2) i = (2 * j + 3) * tX m (mc m l (j + 1)) i - (j + 1) * mc m l j i := by
  have h := Leg.P_rec j
  have e : Polynomial.C ((j : ℝ) + 2) * Leg.P (j + 2) + Polynomial.C ((j : ℝ) + 1) * Leg.P j = Polynomial.C (2 * (j : ℝ) + 3) * (Polynomial.X * Leg.P (j + 1)) := by
    simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]; linear_combination h
  have k := congrArg (fun q => Mq m l q (m + i)) e
  simp only [Mq_add, Mq_C, Mq_X] at k
  have t : tX m (mc m l (j + 1)) i = aq m (m + i) * Mq m l (Leg.P (j + 1)) (m + i + 1) + (if i = 0 then 0 else aq m (m + i - 1) * Mq m l (Leg.P (j + 1)) (m + i - 1)) := by
    unfold tX mc
    rw [add_assoc m i 1]
    rcases i with _ | i
    · rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Nat.succ_ne_zero i), if_neg (Nat.succ_ne_zero i), show m + (i + 1) - 1 = m + (i + 1 - 1) by omega]
  rw [t]; unfold mc; linear_combination k

end
end HR
#print axioms HR.mc_rec
#print axioms HR.mc_zero
