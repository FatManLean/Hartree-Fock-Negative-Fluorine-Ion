import S_R
open Finset

/-! ### a family of functions: all powers of the radius and all functions in one packed number, bounds for every function -/
namespace PU
open PK
noncomputable section

section
variable {w D n s sA qE J : ℕ}

/-- one sum over the exponentials for all packed functions -/
lemma sumv {e : ℕ → ℝ → ℝ} {E : ℕ → ℤ} {Be de : ℕ → ℕ} (q0 : 0 < qE) : ∀ (J : ℕ) (_ : ∀ j < J, Mo w qE s (e j) (E j) (Be j) (de j)) {a : ℕ → ℕ → ℝ} {A : ℕ → ℕ → ℤ}
    (_ : ∀ f < n, ∀ j < J, |2 ^ sA * a f j - A f j| ≤ 1),
    Fv w D qE n (sA + s) (fun f x => ∑ j ∈ range J, a f j * e j x) (∑ j ∈ range J, (∑ f ∈ range n, A f j * (2 ^ (w * D)) ^ f) * E j) (fun f => ∑ j ∈ range J, (A f j).natAbs * Be j)
      (fun f => ∑ j ∈ range J, ((A f j).natAbs * de j + (Be j + de j)))
  | 0, _, _, _, _ => by simpa using (Fv.zero w D n (sA + s) (q := qE))
  | J + 1, hE, a, A, hA => by
    have h1 := sumv q0 J (fun j hj => hE j (by omega)) (a := a) (A := A) fun f hf j hj => hA f hf j (by omega)
    have h2 : Fv w D qE n (sA + s) (fun f x => a f J * e J x) ((∑ f ∈ range n, A f J * (2 ^ (w * D)) ^ f) * E J) (fun f => (A f J).natAbs * Be J) (fun f => (A f J).natAbs * de J + (Be J + de J)) := by
      refine ⟨fun f => A f J * E J, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring, fun f hf => ?_⟩
      have c : Mo w 1 sA (fun _ => a f J) (A f J) (A f J).natAbs 1 := ⟨fun i => if i = 0 then A f J else 0, by simp, by simp, fun x _ => by simpa using hA f hf J (by omega)⟩
      have := c.mul' (by norm_num) q0 (hE J (by omega))
      rw [show 1 + qE - 1 = qE by omega] at this
      exact this.mono le_rfl (le_of_eq (by ring))
    have h3 := (h1.add h2).congr (G := fun f x => ∑ j ∈ range (J + 1), a f j * e j x) fun f _ x _ => by rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ]
    exact h3.mono (fun f _ => by rw [Finset.sum_range_succ]) fun f _ => by rw [Finset.sum_range_succ]

/-- a block of consecutive functions -/
lemma Fv.block {q L m : ℕ} {F : ℕ → ℝ → ℝ} {N : ℤ} {B δ : ℕ → ℕ} (h : Fv w D q (m * L) s F N B δ) (hq : q ≤ D) (hD : 0 < D) {b : ℕ} (hB : ∀ f < m * L, B f < 2 ^ b) (hb : b + w * (q - 1) + 2 ≤ w * D) (hm : 0 < m) (hw : 0 < w) :
    ∃ W : ℕ → ℤ, (N = ∑ k ∈ range L, W k * (2 ^ (w * D * m)) ^ k) ∧ (∀ k < L, |W k| < 2 ^ (w * D * m - 1)) ∧ ∀ k < L, Fv w D q m s (fun g => F (m * k + g)) (W k) (fun g => B (m * k + g)) (fun g => δ (m * k + g)) := by
  obtain ⟨Nf, h1, h2⟩ := h
  have mk : ∀ k < L, ∀ g < m, m * k + g < m * L := fun k hk g hg => by nlinarith [Nat.mul_le_mul_left m (Nat.succ_le_of_lt hk)]
  refine ⟨fun k => ∑ g ∈ range m, Nf (m * k + g) * (2 ^ (w * D)) ^ g, ?_, fun k hk => ?_, fun k hk => ⟨fun g => Nf (m * k + g), rfl, fun g hg => h2 _ (mk k hk g hg)⟩⟩
  · rw [h1]
    clear h1 h2 hB mk
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_assoc]; congr 1
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  · -- size of a block
    have one : ∀ g < m, |Nf (m * k + g)| ≤ 2 ^ (w * D - 1) - 1 := fun g hg => by
      obtain ⟨P, p1, p2, -⟩ := (h2 _ (mk k hk g hg)).ex
      have pp : |Nf (m * k + g)| ≤ (B (m * k + g) : ℤ) * 2 ^ (w * (q - 1)) := by
        rw [p1]
        calc _ ≤ ∑ i ∈ range q, |P i * (2 ^ w) ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ range q, ((P i).natAbs : ℤ) * 2 ^ (w * (q - 1)) := Finset.sum_le_sum fun i hi => by
              rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (by positivity), ← pow_mul]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by have := Finset.mem_range.1 hi; omega))) (Int.natCast_nonneg _)
          _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast p2) (by positivity)
      have hb' : (B (m * k + g) : ℤ) + 1 ≤ 2 ^ b := by exact_mod_cast hB _ (mk k hk g hg)
      have e : (2 : ℤ) ^ b * 2 ^ (w * (q - 1)) ≤ 2 ^ (w * D - 1) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have p0 : (1 : ℤ) ≤ 2 ^ (w * (q - 1)) := one_le_pow₀ (by norm_num)
      nlinarith
    have hX : (2 : ℤ) ^ (w * D) = 2 * 2 ^ (w * D - 1) := by rw [← pow_succ']; congr 1; have := Nat.mul_pos hw hD; omega
    have key : ∀ m' ≤ m, 2 * |∑ g ∈ range m', Nf (m * k + g) * (2 ^ (w * D)) ^ g| ≤ (2 ^ (w * D)) ^ m' - 1 := fun m' => by
      induction m' with
      | zero => intro _; simp
      | succ m' ih =>
        intro hm'
        have i1 := ih (by omega)
        have i2 := one m' (by omega)
        rw [Finset.sum_range_succ]
        have t := abs_add_le (∑ g ∈ range m', Nf (m * k + g) * (2 ^ (w * D)) ^ g) (Nf (m * k + m') * (2 ^ (w * D)) ^ m')
        have z : (0 : ℤ) < (2 ^ (w * D)) ^ m' := by positivity
        rw [abs_mul, abs_of_pos z] at t
        rw [pow_succ]
        have : |Nf (m * k + m')| * (2 ^ (w * D)) ^ m' ≤ (2 ^ (w * D - 1) - 1) * (2 ^ (w * D)) ^ m' := mul_le_mul_of_nonneg_right i2 z.le
        rw [hX] at *
        nlinarith
    have k1 := key m le_rfl
    have wm : 0 < w * D * m := Nat.mul_pos (Nat.mul_pos hw hD) hm
    have e : ((2 : ℤ) ^ (w * D)) ^ m = 2 * 2 ^ (w * D * m - 1) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    rw [e] at k1
    show |∑ g ∈ range m, Nf (m * k + g) * (2 ^ (w * D)) ^ g| < _
    linarith

/-- the blocks are read off by a shift and a mask -/
lemma block_get {z L : ℕ} (hz : 0 < z) {W : ℕ → ℤ} (hW : ∀ k < L, |W k| < 2 ^ (z - 1)) {X : ℕ} (hX : (X : ℤ) = ∑ k ∈ range L, W k * (2 ^ z) ^ k + 2 ^ (z - 1) * ∑ k ∈ range L, (2 ^ z) ^ k) {k : ℕ} (hk : k < L) :
    sn (Nat.land (Nat.shiftRight X (z * k)) (2 ^ z - 1)) (2 ^ (z - 1)) = W k := by
  have e2 : (2 : ℤ) ^ z = 2 * 2 ^ (z - 1) := by rw [← pow_succ']; congr 1; omega
  have nn : ∀ k < L, 0 ≤ W k + 2 ^ (z - 1) ∧ W k + 2 ^ (z - 1) < 2 ^ z := fun k hk => by have := abs_lt.1 (hW k hk); constructor <;> linarith
  have eX : X = dv z (fun k => (W k + 2 ^ (z - 1)).toNat) L := by
    have : (X : ℤ) = ((dv z (fun k => (W k + 2 ^ (z - 1)).toNat) L : ℕ) : ℤ) := by
      rw [hX, dv_int, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk => by rw [Int.toNat_of_nonneg (nn k (Finset.mem_range.1 hk)).1]; ring
    exact_mod_cast this
  have lt : ∀ k < L, (W k + 2 ^ (z - 1)).toNat < 2 ^ z := fun k hk => by
    have := (nn k hk).2; have h0 := (nn k hk).1; zify; rw [Int.toNat_of_nonneg h0]; exact this
  have d : Nat.land (Nat.shiftRight X (z * k)) (2 ^ z - 1) = (W k + 2 ^ (z - 1)).toNat := by
    show (X >>> (z * k)) &&& (2 ^ z - 1) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, eX]
    exact dig_dv L _ lt k hk
  rw [d, sn_eq, Int.toNat_of_nonneg (nn k hk).1]; push_cast; ring
end
end
end PU
#print axioms PU.sumv
#print axioms PU.Fv.block
#print axioms PU.block_get
