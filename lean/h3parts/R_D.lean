import R_A
import R_C
open Finset

/-! ### the error budget of a cell, row by row -/
namespace PU
open PK
noncomputable section

/-- sum of all digits of one row of the certificate, as the kernel computes it -/
lemma sig_ok {N n AB h : ℕ} {d : ℕ → ℕ → ℕ} (hd : ∀ a < 13, ∀ j < N * N, d a j < 2 ^ 41) (hN : N ≤ 1000) {r : ℕ} (hr : r < N) :
    mS 112 (mH 112 (27 * N)) (Nat.add (dv (cuS N n AB h).u (vb (cuS N n AB h) d r) N) (Nat.sub (mH 112 (27 * N)) (Nat.mul (cuS N n AB h).bb ((cuS N n AB h).jn N)))) = ∑ j ∈ range N, sbd (cuS N n AB h) d r j := by
  set c := cuS N n AB h with hc
  have idx : ∀ j < N, r * N + j < N * N := fun j hj => by nlinarith [Nat.mul_le_mul_right N (Nat.succ_le_of_lt hr)]
  -- digits
  set e : ℕ → ℕ → ℤ := fun j a => if a < 13 then (d a (r * N + j) : ℤ) - 2 ^ 40 else 0 with he
  have eb : ∀ j < N, ∀ a, (e j a).natAbs ≤ 2 ^ 40 := fun j hj a => by
    rw [he]; dsimp only; split_ifs with h
    · have := hd a h _ (idx j hj)
      have : ((d a (r * N + j) : ℕ) : ℤ) < 2 ^ 41 := by exact_mod_cast this
      have h2 : (2 : ℤ) ^ 41 = 2 ^ 40 + 2 ^ 40 := by norm_num
      omega
    · simp
  have hu : c.u = 112 * 27 := rfl
  have bbn : c.bb = 2 ^ 40 * ∑ a ∈ range 13, (2 ^ 112) ^ a := by
    show 2 ^ 40 * c.en (12 + 1) = _
    rw [en_eq c (show 0 < c.w by show 0 < 112; norm_num)]; rfl
  have jnn : c.jn N = ∑ j ∈ range N, (2 ^ (112 * 27)) ^ j := by rw [jn_eq c (show 0 < c.w by show 0 < 112; norm_num) (show 0 < c.Dx by show 0 < 27; norm_num)]; rfl
  have ext : ∀ {R : Type} [CommRing R] (H : ℕ → R), ∑ a ∈ range 27, (if a < 13 then H a else 0) = ∑ a ∈ range 13, H a := fun {R} _ H => by
    rw [show 27 = 13 + 14 by norm_num, Finset.sum_range_add, Finset.sum_eq_zero (s := range 14) fun a _ => if_neg (by omega), add_zero]
    exact Finset.sum_congr rfl fun a ha => if_pos (Finset.mem_range.1 ha)
  have fl : ∑ t ∈ range (27 * N), e (t / 27) (t % 27) * ((2 : ℤ) ^ 112) ^ t = ((dv c.u (vb c d r) N : ℕ) : ℤ) - ((c.bb * c.jn N : ℕ) : ℤ) := by
    rw [flat (show 0 < 27 by norm_num) e (2 ^ 112 : ℤ) N, dv_int, bbn, jnn, hu]
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∑ i ∈ range 27, e j i * ((2 : ℤ) ^ 112) ^ i = ∑ a ∈ range 13, ((d a (r * N + j) : ℤ) - 2 ^ 40) * (2 ^ 112) ^ a := by
      rw [← ext fun a => ((d a (r * N + j) : ℤ) - 2 ^ 40) * (2 ^ 112) ^ a]
      exact Finset.sum_congr rfl fun a _ => by rw [he]; dsimp only; split_ifs <;> simp
    rw [h1]
    have h2 : ((vb c d r j : ℕ) : ℤ) = ∑ a ∈ range 13, (d a (r * N + j) : ℤ) * (2 ^ 112) ^ a := by
      show ((∑ a ∈ range (12 + 1), d a (r * N + j) * (2 ^ 112) ^ a : ℕ) : ℤ) = _
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [h2, ← pow_mul (2 : ℤ) 112 27, Finset.mul_sum, ← sub_mul, ← Finset.sum_sub_distrib]
    exact congrArg (· * _) (Finset.sum_congr rfl fun a _ => by ring)
  have big : Nat.mul c.bb (c.jn N) ≤ mH 112 (27 * N) := by
    have h0 : ((c.bb * c.jn N : ℕ) : ℤ) ≤ ((mH 112 (27 * N) : ℕ) : ℤ) := by
      have hz : ((c.bb * c.jn N : ℕ) : ℤ) = ∑ t ∈ range (27 * N), (if t % 27 < 13 then (2 : ℤ) ^ 40 else 0) * ((2 : ℤ) ^ 112) ^ t := by
        rw [flat (show 0 < 27 by norm_num) (fun _ a => if a < 13 then (2 : ℤ) ^ 40 else 0) (2 ^ 112 : ℤ) N, bbn, jnn]
        simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul (2 : ℤ) 112 27]; refine congrArg (· * _) ?_
        rw [Finset.mul_sum, ← ext fun a => (2 : ℤ) ^ 40 * (2 ^ 112) ^ a]
        exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [hz, mH_eq (by norm_num), rep_dv, dv_int]
      exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (by positivity)
    exact_mod_cast h0
  rw [mS_eq (by norm_num) (27 * N) _ (N := ∑ t ∈ range (27 * N), e (t / 27) (t % 27) * ((2 : ℤ) ^ 112) ^ t) (by
    show ((dv c.u (vb c d r) N + (mH 112 (27 * N) - c.bb * c.jn N) : ℕ) : ℤ) = _
    rw [fl, Nat.cast_add, Nat.cast_sub (show c.bb * c.jn N ≤ mH 112 (27 * N) from big)]; ring)]
  have S : ∑ t ∈ range (27 * N), (e (t / 27) (t % 27)).natAbs = ∑ j ∈ range N, sbd c d r j := by
    have h1 := flat (R := ℤ) (show 0 < 27 by norm_num) (fun j a => ((e j a).natAbs : ℤ)) 1 N
    simp only [one_pow, mul_one] at h1
    have h2 : ((∑ t ∈ range (27 * N), (e (t / 27) (t % 27)).natAbs : ℕ) : ℤ) = ((∑ j ∈ range N, sbd c d r j : ℕ) : ℤ) := by
      rw [Nat.cast_sum, h1, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold sbd
      show _ = ((∑ a ∈ range (12 + 1), ((d a (r * N + j) : ℤ) - 2 ^ 40).natAbs : ℕ) : ℤ)
      rw [Nat.cast_sum]
      refine Eq.trans ?_ (ext fun a => ((((d a (r * N + j) : ℤ) - 2 ^ 40).natAbs : ℕ) : ℤ))
      exact Finset.sum_congr rfl fun a _ => by rw [he]; dsimp only; split_ifs <;> simp
    exact_mod_cast h2
  have hb : ∀ t < 27 * N, -((2 : ℤ) ^ (112 - 1)) ≤ e (t / 27) (t % 27) ∧ e (t / 27) (t % 27) < 2 ^ (112 - 1) := fun t ht => by
    have := eb (t / 27) (Nat.div_lt_of_lt_mul ht) (t % 27)
    have h2 : (2 : ℤ) ^ 40 < 2 ^ (112 - 1) := by norm_num
    constructor <;> omega
  have hsum : ∑ t ∈ range (27 * N), (e (t / 27) (t % 27)).natAbs < 2 ^ 111 := by
    calc _ ≤ ∑ t ∈ range (27 * N), 2 ^ 40 := Finset.sum_le_sum fun t ht => eb _ (Nat.div_lt_of_lt_mul (Finset.mem_range.1 ht)) _
      _ = 27 * N * 2 ^ 40 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 27 * 1000 * 2 ^ 40 := by gcongr
      _ < _ := by norm_num
  rw [asum_eq (by norm_num) hb rfl (hsum.trans (by norm_num)), S]
end
end PU
#print axioms PU.sig_ok
