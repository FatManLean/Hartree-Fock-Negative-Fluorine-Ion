import W_B
open Finset MvPolynomial

noncomputable section

namespace PK

variable {n k : ℕ}

def gP' (n k : ℕ) (s2 h : ℤ) (Kv : ℕ → ℤ) (P Q' dQ : ℕ → ℕ → Q) (R' F1 N : ℕ → ℕ → Q) (i a : ℕ) : Q :=
  N i a + C s2 * (Q' i a + (C h + X 1 ^ 1) * dQ i a) + ∑ b ∈ range k, F1 b i * R' b a - ∑ l ∈ range n, C (Kv l) * P i l * Q' l a

lemma gn_good {R : Lay} {D1 D2 DF : Fin 4 → ℕ} {s2 h : ℤ} {Kv : ℕ → ℤ} {P Q' dQ R' F1 N : ℕ → ℕ → Q} {nP nQ ndQ nR nF nN : ℕ → ℕ → ℤ} {K0 Kd Kf Kc Kn : ℕ}
    (hP : ∀ i < n, ∀ j < n, Good R (P i j) (nP i j) D1 K0) (hQ : ∀ i < n, ∀ a < k, Good R (Q' i a) (nQ i a) D1 K0) (hd : ∀ i < n, ∀ a < k, Good R (dQ i a) (ndQ i a) D1 Kd)
    (hR : ∀ a < k, ∀ b < k, Good R (R' a b) (nR a b) D1 K0) (hF : ∀ a < k, ∀ j < n, Good R (F1 a j) (nF a j) DF Kf) (hN : ∀ i < n, ∀ a < k, Good R (N i a) (nN i a) D2 Kn) (hK : ∀ l < n, (Kv l).natAbs ≤ Kc)
    (h1 : ∀ i, D1 i + D1 i ≤ D2 i) (h2 : ∀ i, (Pi.single 1 1 : Fin 4 → ℕ) i + D1 i ≤ D2 i) (h3 : ∀ i, D1 i + DF i ≤ D2 i) {i a : ℕ} (hi : i < n) (ha : a < k) :
    Good R (gP' n k s2 h Kv P Q' dQ R' F1 N i a) (gn n k s2 (h + 2 ^ (R.w * R.st 1 * 1)) Kv nP nQ ndQ nR nF nN i a) D2
      (Kn + s2.natAbs * (K0 + (h.natAbs + 1) * Kd) + k * (Kf * K0) + n * (Kc * K0 * K0)) := by
  have hD : ∀ i, D1 i ≤ D2 i := fun i => (Nat.le_add_left _ _).trans (h1 i)
  have a1 : Good R (C s2 * (Q' i a + (C h + X 1 ^ 1) * dQ i a)) (s2 * (nQ i a + (h + 2 ^ (R.w * R.st 1 * 1)) * ndQ i a)) D2 (s2.natAbs * (K0 + (h.natAbs + 1) * Kd)) := by
    refine (((hQ i hi a ha).mono hD le_rfl).add' ?_).smul s2
    refine ((((Good.const R h).mono (fun i => Nat.zero_le _) le_rfl).add' (Good.varpow R 1 1)).mul (hd i hi a ha)).mono h2 le_rfl
  have a3 : Good R (∑ b ∈ range k, F1 b i * R' b a) (∑ b ∈ range k, nF b i * nR b a) D2 (k * (Kf * K0)) := by
    have := Good.sum (R := R) (D := D2) (range k) (P := fun b => F1 b i * R' b a) (N := fun b => nF b i * nR b a) (K := fun _ => Kf * K0)
      fun b hb => ((hF b (Finset.mem_range.1 hb) i hi).mul (hR b (Finset.mem_range.1 hb) a ha)).mono (fun i => (add_comm _ _).trans_le (h3 i)) le_rfl
    simpa using this
  have a4 : Good R (∑ l ∈ range n, C (Kv l) * P i l * Q' l a) (∑ l ∈ range n, Kv l * nP i l * nQ l a) D2 (n * (Kc * K0 * K0)) := by
    have := Good.sum (R := R) (D := D2) (range n) (P := fun l => C (Kv l) * P i l * Q' l a) (N := fun l => Kv l * nP i l * nQ l a) (K := fun _ => Kc * K0 * K0)
      fun l hl => by
        have hl' := Finset.mem_range.1 hl
        exact (((hP i hi l hl').smul (Kv l)).mul (hQ l hl' a ha)).mono h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hK l hl')))
    simpa using this
  exact (((hN i hi a ha).add' a1).add' a3).sub' a4

def hP' (n : ℕ) (s3 h : ℤ) (rr : Q) (Kv : ℕ → ℤ) (Q' dR : ℕ → ℕ → Q) (a b : ℕ) : Q :=
  C s3 * ((C h + X 1 ^ 1) * dR a b) - ∑ l ∈ range n, rr * (C (Kv l) * Q' l a) * Q' l b

lemma hn_good {R : Lay} {D1 D2 Dr : Fin 4 → ℕ} {s3 h : ℤ} {rr : Q} {nr : ℤ} {Kv : ℕ → ℤ} {Q' dR : ℕ → ℕ → Q} {nQ ndR : ℕ → ℕ → ℤ} {K0 Kd Kr Kc : ℕ}
    (hQ : ∀ i < n, ∀ a < k, Good R (Q' i a) (nQ i a) D1 K0) (hd : ∀ a < k, ∀ b < k, Good R (dR a b) (ndR a b) D1 Kd) (hr : Good R rr nr Dr Kr) (hK : ∀ l < n, (Kv l).natAbs ≤ Kc)
    (h1 : ∀ i, Dr i + D1 i + D1 i ≤ D2 i) (h2 : ∀ i, (Pi.single 1 1 : Fin 4 → ℕ) i + D1 i ≤ D2 i) {a b : ℕ} (ha : a < k) (hb : b < k) :
    Good R (hP' n s3 h rr Kv Q' dR a b) (hn n s3 (h + 2 ^ (R.w * R.st 1 * 1)) nr Kv nQ ndR a b) D2 (s3.natAbs * ((h.natAbs + 1) * Kd) + n * (Kr * (Kc * K0) * K0)) := by
  have a1 : Good R (C s3 * ((C h + X 1 ^ 1) * dR a b)) (s3 * ((h + 2 ^ (R.w * R.st 1 * 1)) * ndR a b)) D2 (s3.natAbs * ((h.natAbs + 1) * Kd)) :=
    ((((((Good.const R h).mono (fun i => Nat.zero_le _) le_rfl).add' (Good.varpow R 1 1)).mul (hd a ha b hb)).mono h2 le_rfl).smul s3)
  have a4 : Good R (∑ l ∈ range n, rr * (C (Kv l) * Q' l a) * Q' l b) (∑ l ∈ range n, nr * (Kv l * nQ l a) * nQ l b) D2 (n * (Kr * (Kc * K0) * K0)) := by
    have := Good.sum (R := R) (D := D2) (range n) (P := fun l => rr * (C (Kv l) * Q' l a) * Q' l b) (N := fun l => nr * (Kv l * nQ l a) * nQ l b) (K := fun _ => Kr * (Kc * K0) * K0)
      fun l hl => by
        have hl' := Finset.mem_range.1 hl
        exact ((hr.mul ((hQ l hl' a ha).smul (Kv l))).mul (hQ l hl' b hb)).mono h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hK l hl'))))
    simpa using this
  exact a1.sub' a4

/-! ### reading with prepared constants -/

def tn (z : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun m => m) (fun _ => 0) z
lemma tn_eq (z : ℤ) : tn z = z.toNat := by cases z <;> rfl
def ab (z : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun m => m) (fun m => Nat.succ m) z
lemma ab_eq (z : ℤ) : ab z = z.natAbs := by cases z <;> rfl
/-- is the number nonnegative? -/
def ge (z : ℤ) : Bool := Int.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => false) z
lemma ge_eq {z : ℤ} (h : ge z = true) : 0 ≤ z := by
  cases z with
  | ofNat m => exact Int.natCast_nonneg m
  | negSucc m => exact absurd h (by simp [ge])

/-- coefficient norm: `B1 = 2^w - 1`, `H1 = 2^(w-1)`, `H` = all digits `H1` -/
def aK (B1 H1 H : ℕ) (N : ℤ) : ℕ :=
  fN (tn (ia N (Int.ofNat H))) fun M => Nat.mod (tn (ia (Int.ofNat (Nat.mul 2 (Nat.land M (Nat.mul (Nat.div (Nat.land M H) H1) (Nat.sub H1 1))))) (ineg N))) B1
lemma aK_eq {w m H : ℕ} (hH : H * (2 ^ w - 1) = 2 ^ (w - 1) * (2 ^ (w * m) - 1)) (hw : 1 < w) (N : ℤ) : aK (2 ^ w - 1) (2 ^ (w - 1)) H N = asum w m N := by
  have e : H = rep w (2 ^ (w - 1)) m := by
    have p : 0 < 2 ^ w - 1 := by
      have : 2 ^ 1 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hw
      omega
    exact Nat.eq_of_mul_eq_mul_right p (hH.trans (rep_mul w _ m).symm)
  rw [aK, fN_eq]
  simp only [tn_eq, ia_eq, ineg_eq, asum, posp, e, ← sub_eq_add_neg]
  congr 1

/-- constant digit of the diagonal -/
def dgt (B H1 H T : ℕ) (N : ℤ) : ℤ := ia (Int.ofNat (Nat.mod (Nat.div (tn (ia N (Int.ofNat H))) T) B)) (ineg (Int.ofNat H1))
/-- diagonal minus the rest: pair (constant, rest); the test `ln * x <= ld * (c - rest - e)` -/
def rowT (B B1 H1 H T cm : ℕ) (N : ℤ) (ld : ℤ) (e x : ℤ) : Bool :=
  fI N fun N => fI (dgt B H1 H T N) fun c => and (Nat.ble (ab c) cm)
    (ge (ia (im ld (ia (ia c (ineg (Int.ofNat (aK B1 H1 H (ia N (ineg (im c (Int.ofNat T)))))))) (ineg e))) (ineg x)))

theorem rowT_sound {R : Lay} {m i : ℕ} (hi : i < m) {e : ℕ → Q} (h0 : ∀ j < m, ∀ u ∈ (e j).support, u 2 = 0) {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ}
    (h : Good R (rowP m e) N D K) (hD : ∀ i, D i < R.d i) (hD2 : i ≤ D 2) (hw : 1 < R.w) {H cm : ℕ} (hH : H * (2 ^ R.w - 1) = 2 ^ (R.w - 1) * (2 ^ (R.w * R.size) - 1))
    (hK : K + cm < 2 ^ (R.w - 1)) {ld er xx : ℤ} (hld : 0 < ld)
    (ck : rowT (2 ^ R.w) (2 ^ R.w - 1) (2 ^ (R.w - 1)) H (2 ^ (R.w * R.st 2 * i)) cm N ld er xx = true) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    (er : ℝ) + (xx : ℝ) / ld ≤ evr x (e i) - ∑ j ∈ (range m).erase i, |evr x (e j)| := by
  rw [rowT, fI_eq, fI_eq] at ck
  set c := dgt (2 ^ R.w) (2 ^ (R.w - 1)) H (2 ^ (R.w * R.st 2 * i)) N
  obtain ⟨c1, c2⟩ := (Bool.and_eq_true_iff).1 ck
  have c1' : c.natAbs ≤ cm := by rw [← ab_eq]; exact Nat.le_of_ble_eq_true c1
  have c2' := ge_eq c2
  simp only [aK_eq hH hw, ia_eq, im_eq, ineg_eq] at c2'
  have r := row_diag hi h0 h hD hD2 hw (c := c) (by omega) hx
  refine le_trans ?_ r
  have e1 : N + -(c * Int.ofNat (2 ^ (R.w * R.st 2 * i))) = N - c * 2 ^ (R.w * R.st 2 * i) := by simp [sub_eq_add_neg]
  rw [e1] at c2'
  set A := asum R.w R.size (N - c * 2 ^ (R.w * R.st 2 * i))
  have ld' : (0 : ℝ) < ld := by exact_mod_cast hld
  have c3 : (0 : ℝ) ≤ ld * (c - A - er) - xx := by
    have : (0 : ℤ) ≤ ld * (c - A - er) - xx := by
      have : ld * (c + -Int.ofNat A + -er) + -xx = ld * (c - A - er) - xx := by simp only [Int.ofNat_eq_natCast]; ring
      rw [← this]; exact c2'
    exact_mod_cast this
  have : (xx : ℝ) / ld ≤ c - A - er := by rw [div_le_iff₀ ld']; linarith
  linarith

end PK

#print axioms PK.rowT_sound
