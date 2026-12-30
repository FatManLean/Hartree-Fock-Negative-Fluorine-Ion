import U_N
open Finset

/-! ### models with a validity flag, and their operations in the kernel -/
namespace PU
open PK
noncomputable section

/-- a computed model: packed coefficients, coefficient sum, error, validity -/
structure MD where
  N : ℤ
  B : ℕ
  d : ℕ
  ok : Bool

/-- shifted number -/
def rM (w q' : ℕ) (N : ℤ) : ℕ := tn (ia N (Int.ofNat (mH w q')))
/-- rounded digits, shifted by `2^(w-1-d)` -/
def rR (w q q' d : ℕ) (N : ℤ) : ℕ := Nat.land (Nat.div (Nat.mod (rM w q' N) (Nat.pow 2 (Nat.mul w q))) (Nat.pow 2 d)) (mK w q d)
/-- cut to `q` slots and shift by `d` bits -/
def rnd (w q q' d : ℕ) (m : MD) : MD :=
  ⟨ia (Int.ofNat (rR w q q' d m.N)) (ineg (Int.ofNat (mG w q d))),
    mS w (mH w q) (Nat.add (rR w q q' d m.N) (Nat.sub (mH w q) (mG w q d))),
    Nat.add (Nat.div (Nat.add m.d (mS w (mH w (Nat.sub q' q)) (Nat.div (rM w q' m.N) (Nat.pow 2 (Nat.mul w q))))) (Nat.pow 2 d)) (Nat.succ q),
    and m.ok (Nat.ble (Nat.succ m.B) (Nat.pow 2 (Nat.sub w 1)))⟩

/-- meaning of a computed model -/
def MD.Is (w q s : ℕ) (f : ℝ → ℝ) (m : MD) : Prop := m.ok = true → Mo w q s f m.N m.B m.d

theorem rnd_is {w q q' s d : ℕ} (hw : 1 < w) (hq : q ≤ q') (hd : d ≤ s) (hdw : d + 1 ≤ w) {f : ℝ → ℝ} {m : MD} (h : m.Is w q' s f) : (rnd w q q' d m).Is w q (s - d) f := by
  intro ok
  have w0 : 0 < w := by omega
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 (show and m.ok (Nat.ble (Nat.succ m.B) (Nat.pow 2 (Nat.sub w 1))) = true from ok)
  have hB : m.B < 2 ^ (w - 1) := Nat.le_of_ble_eq_true o2
  obtain ⟨P, h1, h2, h3⟩ := h o1
  have pb : ∀ i < q', (P i).natAbs < 2 ^ (w - 1) := fun i hi => ((Finset.single_le_sum (f := fun i => (P i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)).trans h2).trans_lt hB
  obtain ⟨e, hm, hN⟩ := shifted hw pb h1
  have eM : rM w q' m.N = dv w e q' := by unfold rM; rw [tn_eq, ia_eq, Int.ofNat_eq_natCast, hN, Int.toNat_natCast]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  have lo : rM w (q + k) m.N % 2 ^ (w * q) = dv w e q := by rw [eM]; exact low_dv fun i hi => (hm i (by omega)).1
  have hi : rM w (q + k) m.N / 2 ^ (w * q) = dv w (fun i => e (q + i)) k := by rw [eM]; exact high_dv fun i hi => (hm i (by omega)).1
  -- the rounded digits
  have eR : rR w q (q + k) d m.N = dv w (fun i => e i / 2 ^ d) q := by
    show rM w (q + k) m.N % 2 ^ (w * q) / 2 ^ d &&& mK w q d = _
    rw [lo, mK_eq w0]; exact shr_dv (by omega) q e fun i hi => (hm i (by omega)).1
  have pd : (0 : ℤ) < 2 ^ d := by positivity
  have half : (2 : ℤ) ^ (w - 1) = 2 ^ d * 2 ^ (w - 1 - d) := by rw [← pow_add]; congr 1; omega
  have dig : ∀ i < q, ((e i / 2 ^ d : ℕ) : ℤ) = P i / 2 ^ d + 2 ^ (w - 1 - d) := fun i hi => by
    rw [Int.natCast_div, (hm i (by omega)).2, half]; push_cast
    rw [mul_comm, Int.add_mul_ediv_right _ _ pd.ne']
  have eN : (rnd w q (q + k) d m).N = ∑ i ∈ range q, P i / 2 ^ d * (2 ^ w) ^ i := by
    show ia (Int.ofNat (rR w q (q + k) d m.N)) (ineg (Int.ofNat (mG w q d))) = _
    rw [ia_eq, ineg_eq, eR, mG_eq w0, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, rep_dv, dv_int, dv_int, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [dig i (Finset.mem_range.1 hi)]; push_cast; ring
  -- bounds of the rounded digits
  have qb : ∀ i < q, -(2 ^ (w - 1) : ℤ) ≤ P i / 2 ^ d ∧ P i / 2 ^ d < 2 ^ (w - 1) := fun i hi => by
    have b := pb i (by omega)
    have h2 : ((P i).natAbs : ℤ) < 2 ^ (w - 1) := by exact_mod_cast b
    have h3 := Int.abs_eq_natAbs (P i)
    have l1 : -(2 ^ (w - 1) : ℤ) ≤ P i := by linarith [neg_abs_le (P i)]
    have l2 : P i < 2 ^ (w - 1) := by linarith [le_abs_self (P i)]
    have one : (1 : ℤ) ≤ 2 ^ d := by exact_mod_cast Nat.one_le_two_pow
    have pw : (0 : ℤ) < 2 ^ (w - 1) := by positivity
    constructor
    · rw [Int.le_ediv_iff_mul_le pd]; nlinarith
    · rw [Int.ediv_lt_iff_lt_mul pd]; nlinarith
  have eS : (rnd w q (q + k) d m).B = PK.asum w q (rnd w q (q + k) d m).N := by
    refine mS_eq w0 q _ ?_
    have le : mG w q d ≤ mH w q := by
      rw [mG_eq w0, mH_eq w0, rep_sum, rep_sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    show ((rR w q (q + k) d m.N + (mH w q - mG w q d) : ℕ) : ℤ) = ia (Int.ofNat (rR w q (q + k) d m.N)) (ineg (Int.ofNat (mG w q d))) + mH w q
    rw [ia_eq, ineg_eq, Nat.cast_add, Nat.cast_sub le]; simp only [Int.ofNat_eq_natCast]; ring
  -- coefficient sum
  have nb : ∀ i, (P i / 2 ^ d).natAbs ≤ (P i).natAbs := fun i => by
    have : (2 ^ d : ℤ) = ((2 ^ d : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; exact Int.natAbs_ediv_le_natAbs _ _
  have sB : ∑ i ∈ range q, (P i / 2 ^ d).natAbs < 2 ^ w - 1 := by
    have a1 : ∑ i ∈ range q, (P i / 2 ^ d).natAbs ≤ ∑ i ∈ range (q + k), (P i).natAbs :=
      (Finset.sum_le_sum fun i _ => nb i).trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
    have a2 : 2 ^ (w - 1) ≤ 2 ^ w - 1 := by
      have : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
      have : 0 < 2 ^ (w - 1) := by positivity
      omega
    omega
  refine ⟨fun i => P i / 2 ^ d, eN, ?_, fun x hx => ?_⟩
  · rw [eS, asum_eq hw qb eN sB]
  -- the error
  · have hS : (mS w (mH w k) (rM w (q + k) m.N / 2 ^ (w * q)) : ℕ) = ∑ i ∈ range k, (P (q + i)).natAbs := by
      have pbk : ∀ i < k, -(2 ^ (w - 1) : ℤ) ≤ P (q + i) ∧ P (q + i) < 2 ^ (w - 1) := fun i hi => by
        have h2 : ((P (q + i)).natAbs : ℤ) < 2 ^ (w - 1) := by exact_mod_cast pb (q + i) (by omega)
        have h3 := Int.abs_eq_natAbs (P (q + i))
        exact ⟨by linarith [neg_abs_le (P (q + i))], by linarith [le_abs_self (P (q + i))]⟩
      rw [mS_eq w0 k _ (N := ∑ i ∈ range k, P (q + i) * (2 ^ w) ^ i) (by
        rw [hi, mH_eq w0, rep_dv, dv_int, dv_int, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi' => by rw [(hm (q + i) (by have := Finset.mem_range.1 hi'; omega)).2]; push_cast; ring), asum_eq hw pbk rfl ?_]
      have a1 : ∑ i ∈ range k, (P (q + i)).natAbs ≤ ∑ i ∈ range (q + k), (P i).natAbs := by rw [Finset.sum_range_add]; exact Nat.le_add_left _ _
      have a2 : 2 ^ (w - 1) ≤ 2 ^ w - 1 := by
        have : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
        have : 0 < 2 ^ (w - 1) := by positivity
        omega
      omega
    set Bh := ∑ i ∈ range k, (P (q + i)).natAbs with hBh
    have eD : ((rnd w q (q + k) d m).d : ℕ) = (m.d + Bh) / 2 ^ d + (q + 1) := by
      rw [← hS]
      show (m.d + mS w (mH w (q + k - q)) (rM w (q + k) m.N / 2 ^ (w * q))) / 2 ^ d + (q + 1) = _
      rw [Nat.add_sub_cancel_left]
    rw [eD]
    have t := h3 x hx
    rw [Finset.sum_range_add] at t
    have hb : |∑ i ∈ range k, (P (q + i) : ℝ) * x ^ (q + i)| ≤ Bh := by
      calc _ ≤ ∑ i ∈ range k, |(P (q + i) : ℝ) * x ^ (q + i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range k, ((P (q + i)).natAbs : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)
        _ = Bh := by rw [hBh]; push_cast; rfl
    have pdr : (0 : ℝ) < 2 ^ d := by positivity
    have fl : ∀ i, |(P i : ℝ) / 2 ^ d - ((P i / 2 ^ d : ℤ) : ℝ)| ≤ 1 := fun i => by
      have dm := Int.emod_add_mul_ediv (P i) (2 ^ d)
      have r0 := Int.emod_nonneg (P i) pd.ne'
      have r1 := Int.emod_lt_of_pos (P i) pd
      have : (P i : ℝ) / 2 ^ d - ((P i / 2 ^ d : ℤ) : ℝ) = ((P i % 2 ^ d : ℤ) : ℝ) / 2 ^ d := by
        rw [eq_div_iff pdr.ne', sub_mul, div_mul_cancel₀ _ pdr.ne']
        have : ((P i % 2 ^ d : ℤ) : ℝ) + 2 ^ d * ((P i / 2 ^ d : ℤ) : ℝ) = P i := by exact_mod_cast dm
        linarith
      rw [this, abs_div, abs_of_pos pdr, div_le_one pdr, abs_of_nonneg (by exact_mod_cast r0)]
      exact_mod_cast r1.le
    have s1 : |∑ i ∈ range q, ((P i : ℝ) / 2 ^ d - ((P i / 2 ^ d : ℤ) : ℝ)) * x ^ i| ≤ q := by
      calc _ ≤ ∑ i ∈ range q, |((P i : ℝ) / 2 ^ d - ((P i / 2 ^ d : ℤ) : ℝ)) * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range q, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_pow]; exact mul_le_one₀ (fl i) (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
        _ = q := by simp
    have sp : (2 : ℝ) ^ (s - d) = 2 ^ s / 2 ^ d := by rw [eq_div_iff pdr.ne', ← pow_add]; congr 1; omega
    have e2 : 2 ^ (s - d) * f x - ∑ i ∈ range q, ((P i / 2 ^ d : ℤ) : ℝ) * x ^ i =
        (2 ^ s * f x - (∑ i ∈ range q, (P i : ℝ) * x ^ i + ∑ i ∈ range k, (P (q + i) : ℝ) * x ^ (q + i))) / 2 ^ d + (∑ i ∈ range k, (P (q + i) : ℝ) * x ^ (q + i)) / 2 ^ d +
          ∑ i ∈ range q, ((P i : ℝ) / 2 ^ d - ((P i / 2 ^ d : ℤ) : ℝ)) * x ^ i := by
      have : ∑ i ∈ range q, ((P i : ℝ) / 2 ^ d - ((P i / 2 ^ d : ℤ) : ℝ)) * x ^ i = (∑ i ∈ range q, (P i : ℝ) * x ^ i) / 2 ^ d - ∑ i ∈ range q, ((P i / 2 ^ d : ℤ) : ℝ) * x ^ i := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, sp]; ring
    rw [e2]
    have nd : ((m.d : ℝ) + Bh) / 2 ^ d ≤ (((m.d + Bh) / 2 ^ d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ pdr]
      have := Nat.lt_div_mul_add (a := m.d + Bh) (b := 2 ^ d) (by positivity)
      have h' : ((m.d + Bh : ℕ) : ℝ) ≤ (((m.d + Bh) / 2 ^ d * 2 ^ d + 2 ^ d : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h' ⊢; linarith
    have t1 : |(2 ^ s * f x - (∑ i ∈ range q, (P i : ℝ) * x ^ i + ∑ i ∈ range k, (P (q + i) : ℝ) * x ^ (q + i))) / 2 ^ d| ≤ m.d / 2 ^ d := by
      rw [abs_div, abs_of_pos pdr]; exact div_le_div_of_nonneg_right t pdr.le
    have t2 : |(∑ i ∈ range k, (P (q + i) : ℝ) * x ^ (q + i)) / 2 ^ d| ≤ Bh / 2 ^ d := by
      rw [abs_div, abs_of_pos pdr]; exact div_le_div_of_nonneg_right hb pdr.le
    calc _ ≤ (m.d : ℝ) / 2 ^ d + Bh / 2 ^ d + q := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) s1)
      _ = ((m.d : ℝ) + Bh) / 2 ^ d + q := by ring
      _ ≤ _ := by push_cast at nd ⊢; linarith

end
end PU

#print axioms PU.rnd_is
