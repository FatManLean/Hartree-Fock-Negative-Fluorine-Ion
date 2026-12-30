import U_M
open Finset

/-! ### rounding and truncation of models -/
namespace PU
open PK

/-- constants of the models: `w` bits per slot, `q` slots -/
def mH (w q : ℕ) : ℕ := Nat.mul (Nat.pow 2 (Nat.sub w 1)) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w q)) 1) (Nat.sub (Nat.pow 2 w) 1))
/-- digits `2^(w-1-d)` everywhere -/
def mG (w q d : ℕ) : ℕ := Nat.mul (Nat.pow 2 (Nat.sub (Nat.sub w 1) d)) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w q)) 1) (Nat.sub (Nat.pow 2 w) 1))
/-- mask of the lower `w-d` bits of every digit -/
def mK (w q d : ℕ) : ℕ := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub w d)) 1) (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w q)) 1) (Nat.sub (Nat.pow 2 w) 1))

/-- coefficient sum of a shifted number -/
def mS (w H M : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add (Nat.mul 2 (Nat.land M (Nat.mul (Nat.div (Nat.land M H) (Nat.pow 2 (Nat.sub w 1))) (Nat.sub (Nat.pow 2 (Nat.sub w 1)) 1)))) H) M) (Nat.sub (Nat.pow 2 w) 1)

lemma mH_eq {w : ℕ} (hw : 0 < w) (q : ℕ) : mH w q = rep w (2 ^ (w - 1)) q := rep_div hw _ _
lemma mG_eq {w : ℕ} (hw : 0 < w) (q d : ℕ) : mG w q d = rep w (2 ^ (w - 1 - d)) q := rep_div hw _ _
lemma mK_eq {w : ℕ} (hw : 0 < w) (q d : ℕ) : mK w q d = rep w (2 ^ (w - d) - 1) q := rep_div hw _ _

lemma mS_eq {w : ℕ} (hw : 0 < w) (q M : ℕ) {N : ℤ} (h : (M : ℤ) = N + mH w q) : mS w (mH w q) M = PK.asum w q N := by
  unfold PK.asum posp
  have e : N + (rep w (2 ^ (w - 1)) q : ℕ) = M := by rw [← mH_eq hw, h]
  simp only [e, Int.toNat_natCast]
  rw [← mH_eq hw]
  show (2 * (M &&& ((M &&& mH w q) / 2 ^ (w - 1) * (2 ^ (w - 1) - 1))) + mH w q - M) % (2 ^ w - 1) = _
  congr 1
  have : N = M - mH w q := by linarith
  rw [this]; omega

/-- shifted digits of a sum with small coefficients -/
lemma shifted {w q : ℕ} (hw : 1 < w) {P : ℕ → ℤ} (h : ∀ i < q, (P i).natAbs < 2 ^ (w - 1)) {N : ℤ} (hN : N = ∑ i ∈ range q, P i * (2 ^ w) ^ i) :
    ∃ m : ℕ → ℕ, (∀ i < q, m i < 2 ^ w ∧ (m i : ℤ) = P i + 2 ^ (w - 1)) ∧ N + mH w q = (dv w m q : ℕ) := by
  have pw : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have cb : ∀ i < q, -(2 ^ (w - 1) : ℤ) < P i ∧ P i < 2 ^ (w - 1) := fun i hi => by
    have h2 : ((P i).natAbs : ℤ) < 2 ^ (w - 1) := by exact_mod_cast h i hi
    have h3 := Int.abs_eq_natAbs (P i)
    exact ⟨by linarith [neg_abs_le (P i)], by linarith [le_abs_self (P i)]⟩
  have e : ∀ i < q, (((P i + 2 ^ (w - 1)).toNat : ℕ) : ℤ) = P i + 2 ^ (w - 1) := fun i hi => Int.toNat_of_nonneg (by linarith [(cb i hi).1])
  refine ⟨fun i => (P i + 2 ^ (w - 1)).toNat, fun i hi => ⟨?_, e i hi⟩, ?_⟩
  · have := (cb i hi).2
    have k : (((P i + 2 ^ (w - 1)).toNat : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by rw [e i hi, pw]; push_cast; linarith
    exact_mod_cast k
  · rw [hN, mH_eq (by omega), rep_dv, dv_int, dv_int, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [e i (Finset.mem_range.1 hi)]; push_cast; ring

/-- digitwise shift to the right -/
lemma shr_dv {w d : ℕ} (hd : d ≤ w) : ∀ (q : ℕ) (m : ℕ → ℕ), (∀ i < q, m i < 2 ^ w) → dv w m q / 2 ^ d &&& rep w (2 ^ (w - d) - 1) q = dv w (fun i => m i / 2 ^ d) q := by
  intro q m hm
  have pd : 0 < 2 ^ d := by positivity
  have sp : 2 ^ w = 2 ^ (w - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
  -- quotient of the whole number
  have e : dv w m q / 2 ^ d = dv w (fun i => m i / 2 ^ d + (if i + 1 < q then m (i + 1) % 2 ^ d * 2 ^ (w - d) else 0)) q := by
    have key : dv w m q = 2 ^ d * dv w (fun i => m i / 2 ^ d + (if i + 1 < q then m (i + 1) % 2 ^ d * 2 ^ (w - d) else 0)) q + (if 0 < q then m 0 % 2 ^ d else 0) := by
      clear hm
      induction q generalizing m with
      | zero => simp [dv]
      | succ q ih =>
        rw [dv, dv, ih]
        rw [if_pos (Nat.succ_pos q)]
        have c1 : dv w (fun i => m (i + 1) / 2 ^ d + (if i + 1 < q then m (i + 1 + 1) % 2 ^ d * 2 ^ (w - d) else 0)) q = dv w (fun i => (fun i => m i / 2 ^ d + (if i + 1 < q + 1 then m (i + 1) % 2 ^ d * 2 ^ (w - d) else 0)) (i + 1)) q :=
          dv_congr q fun i hi => by
            simp only []
            by_cases k : i + 1 < q
            · rw [if_pos k, if_pos (by omega)]
            · rw [if_neg k, if_neg (by omega)]
        rw [c1]
        set T := dv w (fun i => (fun i => m i / 2 ^ d + (if i + 1 < q + 1 then m (i + 1) % 2 ^ d * 2 ^ (w - d) else 0)) (i + 1)) q
        simp only [zero_add]
        have c2 : (if 1 < q + 1 then m 1 % 2 ^ d * 2 ^ (w - d) else 0) = (if 0 < q then m 1 % 2 ^ d else 0) * 2 ^ (w - d) := by
          by_cases k : 0 < q
          · rw [if_pos k, if_pos (by omega)]
          · rw [if_neg k, if_neg (by omega), zero_mul]
        rw [c2]
        set a := (if 0 < q then m 1 % 2 ^ d else 0)
        have dm := Nat.div_add_mod (m 0) (2 ^ d)
        calc 2 ^ w * (2 ^ d * T + a) + m 0 = 2 ^ w * (2 ^ d * T + a) + (2 ^ d * (m 0 / 2 ^ d) + m 0 % 2 ^ d) := by rw [dm]
          _ = 2 ^ d * (2 ^ w * T + (m 0 / 2 ^ d + a * 2 ^ (w - d))) + m 0 % 2 ^ d := by rw [sp]; ring
    have lt : (if 0 < q then m 0 % 2 ^ d else 0) < 2 ^ d := by split_ifs; exacts [Nat.mod_lt _ pd, pd]
    rw [key, Nat.mul_add_div pd, Nat.div_eq_of_lt lt, add_zero]
  have hq : ∀ i < q, m i / 2 ^ d < 2 ^ (w - d) := fun i hi => by rw [Nat.div_lt_iff_lt_mul pd, ← sp]; exact hm i hi
  have hs : ∀ i < q, m i / 2 ^ d + (if i + 1 < q then m (i + 1) % 2 ^ d * 2 ^ (w - d) else 0) < 2 ^ w := fun i hi => by
    have h1 := hq i hi
    have h2 : (if i + 1 < q then m (i + 1) % 2 ^ d * 2 ^ (w - d) else 0) ≤ (2 ^ d - 1) * 2 ^ (w - d) := by
      split_ifs
      · exact Nat.mul_le_mul_right _ (by have := Nat.mod_lt (m (i + 1)) pd; omega)
      · exact Nat.zero_le _
    have h3 : (2 ^ d - 1) * 2 ^ (w - d) + 2 ^ (w - d) = 2 ^ w := by
      rw [sp, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pd, mul_comm]
    omega
  rw [e, rep_dv, land_dv q _ _ hs (fun i _ => by
    have : 2 ^ (w - d) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 0 < 2 ^ (w - d) := by positivity
    omega)]
  refine dv_congr q fun i hi => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h1 := hq i hi
  by_cases k : i + 1 < q
  · rw [if_pos k, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  · rw [if_neg k, add_zero, Nat.mod_eq_of_lt h1]

end PU

#print axioms PU.shr_dv
