import T_H
open Finset

/-! ### changing the distance between the digits -/
namespace PU
open PK

/-- the lowest `n` digits (`w1` bits each) written again with the base `b`; `mk = 2^w1 - 1` -/
noncomputable def rq (w1 mk b : ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih M => Nat.add (Nat.mul b (ih (Nat.shiftRight M w1))) (Nat.land M mk)) n

/-- model `f` of a packed family with the digits at the distance `w2` -/
noncomputable def cvF (w1 w2 D T n f : ℕ) (N : ℤ) : ℤ :=
  ia (Int.ofNat (rq w1 (Nat.sub (Nat.pow 2 w1) 1) (Nat.pow 2 w2) n (Nat.shiftRight (rM w1 T N) (Nat.mul (Nat.mul w1 D) f))))
    (ineg (Int.ofNat (rq w1 (Nat.sub (Nat.pow 2 w1) 1) (Nat.pow 2 w2) n (mH w1 T))))

noncomputable section

lemma rq_dv {w1 : ℕ} (w2 k : ℕ) : ∀ (n : ℕ) (e : ℕ → ℕ), (∀ i < n + k, e i < 2 ^ w1) → rq w1 (2 ^ w1 - 1) (2 ^ w2) n (dv w1 e (n + k)) = dv w2 e n
  | 0, _, _ => rfl
  | n + 1, e, h => by
    have h0 := h 0 (by omega)
    have s : dv w1 e (n + 1 + k) = 2 ^ w1 * dv w1 (fun i => e (i + 1)) (n + k) + e 0 := by
      rw [show n + 1 + k = (n + k) + 1 by omega]; rfl
    have a : dv w1 e (n + 1 + k) >>> w1 = dv w1 (fun i => e (i + 1)) (n + k) := by
      rw [Nat.shiftRight_eq_div_pow, s, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h0, add_zero]
    have b : dv w1 e (n + 1 + k) &&& (2 ^ w1 - 1) = e 0 := by
      rw [Nat.and_two_pow_sub_one_eq_mod, s, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    show 2 ^ w2 * rq w1 (2 ^ w1 - 1) (2 ^ w2) n (dv w1 e (n + 1 + k) >>> w1) + (dv w1 e (n + 1 + k) &&& (2 ^ w1 - 1)) = 2 ^ w2 * dv w2 (fun i => e (i + 1)) n + e 0
    rw [a, b, rq_dv w2 k n (fun i => e (i + 1)) fun i hi => h (i + 1) (by omega)]

/-- **the conversion is exact** -/
theorem Fm.cvt {w D q m s : ℕ} {F : ℕ → ℝ → ℝ} {N : ℤ} {B δ : ℕ} (h : Fm w D q m s F N B δ) (hw : 1 < w) (hD : 0 < D) {n : ℕ} (hq : q ≤ n) (hn : n ≤ D)
    (hB : B < 2 ^ (w - 1)) (w2 : ℕ) {f : ℕ} (hf : f < m) : Mo w2 q s (F f) (cvF w w2 D (D * m) n f N) B δ := by
  obtain ⟨p, e1, e2, e3, e4, e5⟩ := h.digits (hq.trans hn) hD
  have w0 : 0 < w := by omega
  obtain ⟨e, hm, hN⟩ := shifted (q := D * m) hw (P := fun t => p (t / D) (t % D)) (fun t ht => (e4 _ (Nat.div_lt_of_lt_mul ht) _).trans_lt hB) e1
  have eM : rM w (D * m) N = dv w e (D * m) := by unfold rM; rw [tn_eq, ia_eq, Int.ofNat_eq_natCast, hN, Int.toNat_natCast]
  have hDf : D * f + D ≤ D * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hf
  refine ⟨p f, ?_, e3 f hf, e5 f hf⟩
  have ext : ∑ i ∈ range q, p f i * (2 ^ w2) ^ i = ∑ i ∈ range n, p f i * (2 ^ w2) ^ i :=
    Finset.sum_subset (Finset.range_mono hq) fun i _ hi => by rw [e2 f i (by have := Finset.mem_range.not.1 hi; omega), zero_mul]
  have lo : rq w (Nat.sub (Nat.pow 2 w) 1) (Nat.pow 2 w2) n (Nat.shiftRight (rM w (D * m) N) (Nat.mul (Nat.mul w D) f)) = dv w2 (fun i => e (D * f + i)) n := by
    show rq w (2 ^ w - 1) (2 ^ w2) n ((rM w (D * m) N) >>> (w * D * f)) = _
    rw [Nat.shiftRight_eq_div_pow, eM]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show D * f + n ≤ D * m by omega)
    rw [show D * m = D * f + (n + k) by omega, mul_assoc w D f, high_dv fun i hi => (hm i (by omega)).1]
    exact rq_dv w2 k n _ fun i hi => (hm _ (by omega)).1
  have bi : rq w (Nat.sub (Nat.pow 2 w) 1) (Nat.pow 2 w2) n (mH w (D * m)) = dv w2 (fun _ => 2 ^ (w - 1)) n := by
    show rq w (2 ^ w - 1) (2 ^ w2) n (mH w (D * m)) = _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show n ≤ D * m by omega)
    rw [mH_eq w0, rep_dv, hk]
    exact rq_dv w2 k n _ fun i _ => Nat.pow_lt_pow_right (by omega) (by omega)
  unfold cvF
  rw [lo, bi, ext, ia_eq, ineg_eq, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, dv_int, dv_int, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [(hm (D * f + i) (by omega)).2, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

/-- conversion of a single model -/
theorem Mo.cvt {w q s : ℕ} {f : ℝ → ℝ} {N : ℤ} {B δ : ℕ} (h : Mo w q s f N B δ) (hw : 1 < w) {n T : ℕ} (hT : 0 < T) (hq : q ≤ n) (hn : n ≤ T)
    (hB : B < 2 ^ (w - 1)) (w2 : ℕ) : Mo w2 q s f (cvF w w2 T (T * 1) n 0 N) B δ :=
  Fm.cvt (m := 1) (F := fun _ => f) (D := T) ⟨fun _ => N, by simp, fun _ _ => h⟩ hw hT hq hn hB w2 (by omega)

end
end PU
#print axioms PU.Fm.cvt
#print axioms PU.Mo.cvt
