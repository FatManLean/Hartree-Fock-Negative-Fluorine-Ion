import Z_N
open Finset

namespace PK

/-! ### exact sum of absolute values of all digits with a few operations on long numbers -/

lemma dv_congr {w : ℕ} : ∀ (n : ℕ) {a b : ℕ → ℕ}, (∀ i < n, a i = b i) → dv w a n = dv w b n
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    rw [dv, dv, h 0 (by omega), dv_congr n fun i hi => h (i + 1) (by omega)]

lemma rep_dv (w m : ℕ) : ∀ n, rep w m n = dv w (fun _ => m) n
  | 0 => rfl
  | n + 1 => by rw [rep, dv, rep_dv w m n]

lemma land_dv {w : ℕ} : ∀ (n : ℕ) (a b : ℕ → ℕ), (∀ i < n, a i < 2 ^ w) → (∀ i < n, b i < 2 ^ w) →
    dv w a n &&& dv w b n = dv w (fun i => a i &&& b i) n
  | 0, _, _, _, _ => by simp [dv]
  | n + 1, a, b, ha, hb => by
    rw [dv, dv, dv, and_split (ha 0 (by omega)) (hb 0 (by omega)), land_dv n _ _ (fun i hi => ha (i + 1) (by omega)) fun i hi => hb (i + 1) (by omega)]

lemma dv_mul (w m : ℕ) : ∀ (n : ℕ) (a : ℕ → ℕ), dv w (fun i => m * a i) n = m * dv w a n
  | 0, _ => by simp [dv]
  | n + 1, a => by rw [dv, dv, dv_mul w m n fun i => a (i + 1)]; ring

lemma dv_int (w : ℕ) : ∀ (n : ℕ) (a : ℕ → ℕ), ((dv w a n : ℕ) : ℤ) = ∑ i ∈ range n, (a i : ℤ) * (2 ^ w) ^ i
  | 0, _ => by simp [dv]
  | n + 1, a => by
    rw [dv, Finset.sum_range_succ']
    push_cast
    rw [dv_int w n fun i => a (i + 1), Finset.mul_sum]
    simp only [pow_succ, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma land_top {p u : ℕ} (h : u < 2 * 2 ^ p) : u &&& 2 ^ p = 2 ^ p * (if 2 ^ p ≤ u then 1 else 0) := by
  have pp : 0 < 2 ^ p := by positivity
  split_ifs with k
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le k
    have := and_split (w := p) (a := v) (b := 1) (a' := 0) (b' := 1) (by omega) pp
    simpa using this
  · have := and_split (w := p) (a := u) (b := 0) (a' := 0) (b' := 1) (by omega) pp
    simpa using this

/-- digits that avoid the high bits are small -/
lemma low_digits {w k : ℕ} (hk : k ≤ w) : ∀ (n z : ℕ), z < 2 ^ (w * n) → z &&& rep w (2 ^ w - 2 ^ k) n = 0 → ∃ c : ℕ → ℕ, (∀ i < n, c i < 2 ^ k) ∧ z = dv w c n
  | 0, z, hz, _ => ⟨fun _ => 0, fun i hi => absurd hi (by omega), by simp at hz; simp [dv, hz]⟩
  | n + 1, z, hz, h => by
    have b1 : 0 < 2 ^ w := by positivity
    have b2 : 0 < 2 ^ k := by positivity
    have b3 : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hk
    have ez : z = 2 ^ w * (z / 2 ^ w) + z % 2 ^ w := (Nat.div_add_mod z (2 ^ w)).symm
    have m1 : 2 ^ w - 2 ^ k < 2 ^ w := by omega
    rw [ez, rep, and_split (Nat.mod_lt z b1) m1] at h
    have h1 : z / 2 ^ w &&& rep w (2 ^ w - 2 ^ k) n = 0 := by
      rcases Nat.eq_zero_or_pos (z / 2 ^ w &&& rep w (2 ^ w - 2 ^ k) n) with h' | h'
      · exact h'
      · have := Nat.mul_pos b1 h'; omega
    have h2 : z % 2 ^ w &&& (2 ^ w - 2 ^ k) = 0 := by omega
    have h3 : z / 2 ^ w < 2 ^ (w * n) := by
      rw [Nat.div_lt_iff_lt_mul b1, ← pow_add]
      calc z < 2 ^ (w * (n + 1)) := hz
        _ = _ := by congr 1
    obtain ⟨c, hc, e⟩ := low_digits hk n _ h3 h1
    have h4 : z % 2 ^ w < 2 ^ k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      set y := z % 2 ^ (k + j) with hy
      have hy' : y < 2 ^ (k + j) := Nat.mod_lt _ b1
      have e1 : y = 2 ^ k * (y / 2 ^ k) + y % 2 ^ k := (Nat.div_add_mod y (2 ^ k)).symm
      have e2 : 2 ^ (k + j) - 2 ^ k = 2 ^ k * (2 ^ j - 1) + 0 := by rw [pow_add, Nat.mul_sub, mul_one, add_zero]
      have hj : y / 2 ^ k < 2 ^ j := by rw [Nat.div_lt_iff_lt_mul b2, mul_comm, ← pow_add]; exact hy'
      rw [e1, e2, and_split (Nat.mod_lt y b2) b2, Nat.and_zero, add_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hj] at h2
      have : y / 2 ^ k = 0 := by
        rcases Nat.eq_zero_or_pos (y / 2 ^ k) with h' | h'
        · exact h'
        · have := Nat.mul_pos b2 h'; omega
      rw [Nat.div_eq_zero_iff] at this
      omega
    refine ⟨fun i => Nat.casesOn i (z % 2 ^ w) c, fun i hi => ?_, ?_⟩
    · rcases i with _ | i
      · exact h4
      · exact hc i (by omega)
    · rw [dv]; simp only; rw [← e]; exact ez

/-- positive part of all digits -/
def posp (w n : ℕ) (N : ℤ) : ℕ :=
  let M := (N + rep w (2 ^ (w - 1)) n).toNat
  M &&& ((M &&& rep w (2 ^ (w - 1)) n) / 2 ^ (w - 1) * (2 ^ (w - 1) - 1))

/-- sum of the absolute values of all digits -/
def asum (w n : ℕ) (N : ℤ) : ℕ := (2 * (posp w n N : ℤ) - N).toNat % (2 ^ w - 1)

theorem posp_eq {w n : ℕ} (hw : 1 < w) {c : ℕ → ℤ} (hc : ∀ i < n, -(2 ^ (w - 1)) ≤ c i ∧ c i < 2 ^ (w - 1)) {N : ℤ} (hN : N = ∑ i ∈ range n, c i * (2 ^ w) ^ i) :
    posp w n N = dv w (fun i => (c i).toNat) n := by
  obtain ⟨p, rfl⟩ : ∃ p, w = p + 1 := ⟨w - 1, by omega⟩
  simp only [posp, Nat.add_sub_cancel] at hc ⊢
  have pp : 0 < 2 ^ p := by positivity
  have two : 2 ^ (p + 1) = 2 * 2 ^ p := pow_succ' _ _
  let u : ℕ → ℕ := fun i => (c i + 2 ^ p).toNat
  have hu : ∀ i < n, ((u i : ℕ) : ℤ) = c i + 2 ^ p := fun i hi => by
    have := hc i hi; exact Int.toNat_of_nonneg (by linarith)
  have hu' : ∀ i < n, u i < 2 * 2 ^ p := fun i hi => by
    have := hc i hi; zify; rw [hu i hi]; linarith
  have hM : (N + (rep (p + 1) (2 ^ p) n : ℕ)).toNat = dv (p + 1) u n := by
    have : N + (rep (p + 1) (2 ^ p) n : ℕ) = (dv (p + 1) u n : ℕ) := by
      rw [rep_dv, dv_int, dv_int, hN, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [hu i (mem_range.1 hi)]; push_cast; ring
    rw [this, Int.toNat_natCast]
  rw [hM, rep_dv, land_dv n _ _ (fun i hi => by rw [two]; exact hu' i hi) (fun i _ => by rw [two]; omega)]
  have e1 : dv (p + 1) (fun i => u i &&& 2 ^ p) n = 2 ^ p * dv (p + 1) (fun i => if 2 ^ p ≤ u i then 1 else 0) n := by
    rw [← dv_mul]; exact dv_congr n fun i hi => land_top (hu' i hi)
  rw [e1, Nat.mul_div_cancel_left _ pp, mul_comm, ← dv_mul, land_dv n _ _ (fun i hi => by rw [two]; exact hu' i hi) (fun i _ => by
    rw [two]; split_ifs <;> omega)]
  refine dv_congr n fun i hi => ?_
  have := hu i hi
  split_ifs with k
  · rw [mul_one, Nat.and_two_pow_sub_one_eq_mod]
    have h2 : u i = (c i).toNat + 2 ^ p := by
      have : (2 : ℤ) ^ p ≤ u i := by exact_mod_cast k
      have t0 : ((c i).toNat : ℤ) = c i := Int.toNat_of_nonneg (by linarith)
      have : ((u i : ℕ) : ℤ) = (((c i).toNat + 2 ^ p : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt]
    have a2 := hc i hi
    have a3 : (2 : ℤ) ^ p ≤ u i := by exact_mod_cast k
    have t0 : ((c i).toNat : ℤ) = c i := Int.toNat_of_nonneg (by linarith)
    have : ((c i).toNat : ℤ) < 2 ^ p := by rw [t0]; exact a2.2
    exact_mod_cast this
  · have h2 : c i < 0 := by
      have : (u i : ℤ) < 2 ^ p := by exact_mod_cast not_le.1 k
      linarith
    rw [mul_zero, Nat.and_zero, Int.toNat_of_nonpos h2.le]

theorem asum_eq {w n : ℕ} (hw : 1 < w) {c : ℕ → ℤ} (hc : ∀ i < n, -(2 ^ (w - 1)) ≤ c i ∧ c i < 2 ^ (w - 1)) {N : ℤ} (hN : N = ∑ i ∈ range n, c i * (2 ^ w) ^ i)
    (hs : ∑ i ∈ range n, (c i).natAbs < 2 ^ w - 1) : asum w n N = ∑ i ∈ range n, (c i).natAbs := by
  have b1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have e : 2 * (posp w n N : ℤ) - N = (dv w (fun i => (c i).natAbs) n : ℕ) := by
    rw [posp_eq hw hc hN, dv_int, dv_int, hN, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      have : 2 * ((c i).toNat : ℤ) - c i = ((c i).natAbs : ℤ) := by omega
      rw [← this]; ring
  rw [asum, e, Int.toNat_natCast]
  have m : dv w (fun i => (c i).natAbs) n ≡ ∑ i ∈ range n, (c i).natAbs [MOD 2 ^ w - 1] := by
    have k : ∀ (n : ℕ) (a : ℕ → ℕ), dv w a n ≡ ∑ i ∈ range n, a i [MOD 2 ^ w - 1] := by
      intro n
      induction n with
      | zero => intro a; simp [dv, Nat.ModEq]
      | succ n ih =>
        intro a
        rw [dv, Finset.sum_range_succ']
        refine Nat.ModEq.add ?_ rfl
        have b : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := by
          have : 2 ^ w = (2 ^ w - 1) + 1 := by omega
          conv_lhs => rw [this]
          simp [Nat.ModEq]
        have := b.mul (ih fun i => a (i + 1))
        rwa [one_mul] at this
    exact k n _
  rw [m, Nat.mod_eq_of_lt hs]

end PK

#print axioms PK.asum_eq
