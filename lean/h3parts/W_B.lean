import W_A
open Finset MvPolynomial

noncomputable section

namespace PK

/-! ### the three blocks of the certificate as rows of packed numbers -/

variable {n k : ℕ}

lemma swap_sum (m l : ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) (Y : ℤ) : ∑ i ∈ range l, a i * ∑ j ∈ range m, b i j * Y ^ j = ∑ j ∈ range m, (∑ i ∈ range l, a i * b i j) * Y ^ j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- numbers of the first block -/
def dn (n k : ℕ) (s2 hX : ℤ) (Kv : ℕ → ℤ) (P dP M : ℕ → ℕ → ℤ) (Q F2 : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  s2 * (P i j + hX * dP i j) + M i j + ∑ a ∈ range k, (Q i a * F2 a j + F2 a i * Q j a) - ∑ l ∈ range n, Kv l * P i l * P l j
def rD (l1 l2 : List ℤ) (s2 hX pr dpr mr : ℤ) (Kv p Pr F2r QTr : List ℤ) : ℤ :=
  ia (dt l1 F2r (dt l2 QTr (ia mr (im s2 (ia pr (im hX dpr)))))) (ineg (dt (zp im Kv p) Pr (Int.ofNat 0)))

lemma rD_eq (s2 hX Y : ℤ) (Kv : ℕ → ℤ) (P dP M Q F2 : ℕ → ℕ → ℤ) (i : ℕ) :
    rD (lst k fun a => Q i a) (lst k fun a => F2 a i) s2 hX (∑ j ∈ range n, P i j * Y ^ j) (∑ j ∈ range n, dP i j * Y ^ j) (∑ j ∈ range n, M i j * Y ^ j)
      (lst n Kv) (lst n fun l => P i l) (lst n fun l => ∑ j ∈ range n, P l j * Y ^ j) (lst k fun a => ∑ j ∈ range n, F2 a j * Y ^ j) (lst k fun a => ∑ j ∈ range n, Q j a * Y ^ j) =
    ∑ j ∈ range n, dn n k s2 hX Kv P dP M Q F2 i j * Y ^ j := by
  rw [rD, zp_eq, dt_eq, dt_eq, dt_eq]
  simp only [ia_eq, im_eq, ineg_eq]
  rw [swap_sum n k, swap_sum n k, swap_sum n n]
  simp only [dn, Finset.mul_sum (s := range n), ← Finset.sum_add_distrib, Int.ofNat_eq_natCast, Nat.cast_zero, zero_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib]; ring

/-- numbers of the mixed block, rows over the accumulators and rows over the states -/
def gn (n k : ℕ) (s2 hX : ℤ) (Kv : ℕ → ℤ) (P : ℕ → ℕ → ℤ) (Q dQ : ℕ → ℕ → ℤ) (R F1 N : ℕ → ℕ → ℤ) (i a : ℕ) : ℤ :=
  N i a + s2 * (Q i a + hX * dQ i a) + ∑ b ∈ range k, F1 b i * R b a - ∑ l ∈ range n, Kv l * P i l * Q l a
def rG (l1 : List ℤ) (s2 hX qr dqr nr : ℤ) (Kv p Qr Rr : List ℤ) : ℤ :=
  ia (dt l1 Rr (ia nr (im s2 (ia qr (im hX dqr))))) (ineg (dt (zp im Kv p) Qr (Int.ofNat 0)))

lemma rG_eq (s2 hX Y : ℤ) (Kv : ℕ → ℤ) (P Q dQ R F1 N : ℕ → ℕ → ℤ) (i : ℕ) :
    rG (lst k fun b => F1 b i) s2 hX (∑ a ∈ range k, Q i a * Y ^ a) (∑ a ∈ range k, dQ i a * Y ^ a) (∑ a ∈ range k, N i a * Y ^ a) (lst n Kv) (lst n fun l => P i l)
      (lst n fun l => ∑ a ∈ range k, Q l a * Y ^ a) (lst k fun b => ∑ a ∈ range k, R b a * Y ^ a) = ∑ a ∈ range k, gn n k s2 hX Kv P Q dQ R F1 N i a * Y ^ a := by
  rw [rG, zp_eq, dt_eq, dt_eq]
  simp only [ia_eq, im_eq, ineg_eq]
  rw [swap_sum k k, swap_sum k n]
  simp only [gn, Finset.mul_sum (s := range k), ← Finset.sum_add_distrib, Int.ofNat_eq_natCast, Nat.cast_zero, zero_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma rGt_eq (s2 hX Y : ℤ) (Kv : ℕ → ℤ) (P Q dQ R F1 N : ℕ → ℕ → ℤ) (sP : ∀ i < n, ∀ j < n, P i j = P j i) (sR : ∀ i < k, ∀ j < k, R i j = R j i) {a : ℕ} (ha : a < k) :
    rG (lst k fun b => R a b) s2 hX (∑ i ∈ range n, Q i a * Y ^ i) (∑ i ∈ range n, dQ i a * Y ^ i) (∑ i ∈ range n, N i a * Y ^ i) (lst n Kv) (lst n fun l => Q l a)
      (lst n fun l => ∑ i ∈ range n, P l i * Y ^ i) (lst k fun b => ∑ i ∈ range n, F1 b i * Y ^ i) = ∑ i ∈ range n, gn n k s2 hX Kv P Q dQ R F1 N i a * Y ^ i := by
  rw [rG, zp_eq, dt_eq, dt_eq]
  simp only [ia_eq, im_eq, ineg_eq]
  rw [swap_sum n k, swap_sum n n]
  simp only [gn, Finset.mul_sum (s := range n), ← Finset.sum_add_distrib, Int.ofNat_eq_natCast, Nat.cast_zero, zero_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e1 : ∑ b ∈ range k, F1 b i * R b a = ∑ b ∈ range k, R a b * F1 b i := Finset.sum_congr rfl fun b hb => by
    rw [sR b (Finset.mem_range.1 hb) a ha]; ring
  have e2 : ∑ l ∈ range n, Kv l * P i l * Q l a = ∑ l ∈ range n, Kv l * Q l a * P l i := Finset.sum_congr rfl fun l hl => by
    rw [sP i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl)]; ring
  rw [e1, e2]; ring

/-- numbers of the last block; `rr` is the radius -/
def hn (n : ℕ) (s3 hX rr : ℤ) (Kv : ℕ → ℤ) (Q : ℕ → ℕ → ℤ) (dR : ℕ → ℕ → ℤ) (a b : ℕ) : ℤ :=
  s3 * (hX * dR a b) - ∑ l ∈ range n, rr * (Kv l * Q l a) * Q l b
def rH (s3 hX drr rr : ℤ) (Kv q Qr : List ℤ) : ℤ := ia (im s3 (im hX drr)) (ineg (dt (mp (im rr) (zp im Kv q)) Qr (Int.ofNat 0)))
lemma rH_eq (s3 hX rr Y : ℤ) (Kv : ℕ → ℤ) (Q dR : ℕ → ℕ → ℤ) (a : ℕ) :
    rH s3 hX (∑ b ∈ range k, dR a b * Y ^ b) rr (lst n Kv) (lst n fun l => Q l a) (lst n fun l => ∑ b ∈ range k, Q l b * Y ^ b) =
      ∑ b ∈ range k, hn n s3 hX rr Kv Q dR a b * Y ^ b := by
  rw [rH, zp_eq, mp_eq, dt_eq]
  simp only [ia_eq, im_eq, ineg_eq]
  rw [swap_sum k n]
  simp only [hn, Finset.mul_sum (s := range k), Int.ofNat_eq_natCast, Nat.cast_zero, zero_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### the same expressions as polynomials -/

def dP' (n k : ℕ) (s2 h : ℤ) (Kv : ℕ → ℤ) (P dP M : ℕ → ℕ → Q) (Q' F2 : ℕ → ℕ → Q) (i j : ℕ) : Q :=
  C s2 * (P i j + (C h + X 1 ^ 1) * dP i j) + M i j + ∑ a ∈ range k, (Q' i a * F2 a j + F2 a i * Q' j a) - ∑ l ∈ range n, C (Kv l) * P i l * P l j

/-- degrees and norms of the first block -/
lemma dn_good {R : Lay} {D1 D2 DF : Fin 4 → ℕ} {s2 h : ℤ} {Kv : ℕ → ℤ} {P dP M Q' F2 : ℕ → ℕ → Q} {nP ndP nM nQ nF : ℕ → ℕ → ℤ} {K0 Kd Km Kf Kc : ℕ}
    (hP : ∀ i < n, ∀ j < n, Good R (P i j) (nP i j) D1 K0) (hd : ∀ i < n, ∀ j < n, Good R (dP i j) (ndP i j) D1 Kd) (hM : ∀ i < n, ∀ j < n, Good R (M i j) (nM i j) D2 Km)
    (hQ : ∀ i < n, ∀ a < k, Good R (Q' i a) (nQ i a) D1 K0) (hF : ∀ a < k, ∀ j < n, Good R (F2 a j) (nF a j) DF Kf) (hK : ∀ l < n, (Kv l).natAbs ≤ Kc)
    (h1 : ∀ i, D1 i + D1 i ≤ D2 i) (h2 : ∀ i, (Pi.single 1 1 : Fin 4 → ℕ) i + D1 i ≤ D2 i) (h3 : ∀ i, D1 i + DF i ≤ D2 i) {i j : ℕ} (hi : i < n) (hj : j < n) :
    Good R (dP' n k s2 h Kv P dP M Q' F2 i j) (dn n k s2 (h + 2 ^ (R.w * R.st 1 * 1)) Kv nP ndP nM nQ nF i j) D2
      (s2.natAbs * (K0 + (h.natAbs + 1) * Kd) + Km + k * (K0 * Kf + Kf * K0) + n * (Kc * K0 * K0)) := by
  have hD : ∀ i, D1 i ≤ D2 i := fun i => (Nat.le_add_left _ _).trans (h1 i)
  have a1 : Good R (C s2 * (P i j + (C h + X 1 ^ 1) * dP i j)) (s2 * (nP i j + (h + 2 ^ (R.w * R.st 1 * 1)) * ndP i j)) D2 (s2.natAbs * (K0 + (h.natAbs + 1) * Kd)) := by
    refine (((hP i hi j hj).mono hD le_rfl).add' ?_).smul s2
    refine ((((Good.const R h).mono (fun i => Nat.zero_le _) le_rfl).add' (Good.varpow R 1 1)).mul (hd i hi j hj)).mono h2 le_rfl
  have a3 : Good R (∑ a ∈ range k, (Q' i a * F2 a j + F2 a i * Q' j a)) (∑ a ∈ range k, (nQ i a * nF a j + nF a i * nQ j a)) D2 (k * (K0 * Kf + Kf * K0)) := by
    have := Good.sum (R := R) (D := D2) (range k) (P := fun a => Q' i a * F2 a j + F2 a i * Q' j a) (N := fun a => nQ i a * nF a j + nF a i * nQ j a) (K := fun _ => K0 * Kf + Kf * K0)
      fun a ha => by
        have ha' := Finset.mem_range.1 ha
        exact (((hQ i hi a ha').mul (hF a ha' j hj)).mono h3 le_rfl).add' (((hF a ha' i hi).mul (hQ j hj a ha')).mono (fun i => (add_comm _ _).trans_le (h3 i)) le_rfl)
    simpa using this
  have a4 : Good R (∑ l ∈ range n, C (Kv l) * P i l * P l j) (∑ l ∈ range n, Kv l * nP i l * nP l j) D2 (n * (Kc * K0 * K0)) := by
    have := Good.sum (R := R) (D := D2) (range n) (P := fun l => C (Kv l) * P i l * P l j) (N := fun l => Kv l * nP i l * nP l j) (K := fun _ => Kc * K0 * K0)
      fun l hl => by
        have hl' := Finset.mem_range.1 hl
        exact (((hP i hi l hl').smul (Kv l)).mul (hP l hl' j hj)).mono h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hK l hl')))
    simpa using this
  exact ((a1.add' (hM i hi j hj)).add' a3).sub' a4

end PK

#print axioms PK.dn_good
