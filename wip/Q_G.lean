import Q_F
open Finset

/-! ### positivity of the end matrices -/
namespace PU
open PK
noncomputable section

/-- entries of a list of integer rows -/
def nlz' (l : List ℤ) (k : ℕ) : ℤ := List.rec (motive := fun _ => ℕ → ℤ) (fun _ => Int.ofNat 0) (fun a _ ih k => Nat.rec (motive := fun _ => ℤ) a (fun j _ => ih j) k) l k
def rwZ (T : List (List ℤ)) (i : ℕ) : List ℤ := List.rec (motive := fun _ => ℕ → List ℤ) (fun _ => []) (fun a _ ih k => Nat.rec (motive := fun _ => List ℤ) a (fun j _ => ih j) k) T i
/-- product of two rows -/
def dtZ (a : List ℤ) : List ℤ → ℤ :=
  List.rec (motive := fun _ => List ℤ → ℤ) (fun _ => Int.ofNat 0) (fun x _ ih b => List.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun y b' _ => ia (im x y) (ih b')) b) a
lemma dtZ_eq : ∀ (a b : List ℤ) (n : ℕ), a.length ≤ n → dtZ a b = ∑ k ∈ range n, nlz' a k * nlz' b k
  | [], b, n, _ => by
    symm; exact Finset.sum_eq_zero fun k _ => by show (0 : ℤ) * _ = 0; rw [zero_mul]
  | x :: a, [], n, _ => by
    symm; exact Finset.sum_eq_zero fun k _ => by show _ * (0 : ℤ) = 0; rw [mul_zero]
  | x :: a, y :: b, 0, h => absurd h (by simp)
  | x :: a, y :: b, n + 1, h => by
    show ia (im x y) (dtZ a b) = _
    rw [ia_eq, im_eq, dtZ_eq a b n (by simpa using h), Finset.sum_range_succ', add_comm]
    rfl

/-- one entry of the test `T - s1 = L Lᵀ` up to `e` -/
def ch1 (T : List (List ℕ)) (L : List (List ℤ)) (s1 e i j : ℕ) : Bool :=
  Nat.ble (ab (ia (im (ia (Int.ofNat (nlt (rwT T i) j)) (Int.negSucc (Nat.add 1099511627775 (Bool.rec (motive := fun _ => ℕ) 0 s1 (Nat.beq i j))))) (Int.ofNat (Nat.pow 2 26))) (ineg (dtZ (rwZ L i) (rwZ L j))))) e
/-- **test of positivity** of the leading block -/
def chB (n : ℕ) (T : List (List ℕ)) (L : List (List ℤ)) (s1 e : ℕ) : Bool := alR n fun i => and (Nat.ble (rwZ L i).length n) (alR n fun j => ch1 T L s1 e i j)

lemma ineg_eq (a : ℤ) : ineg a = -a := by
  cases a with
  | ofNat m => show nz m = -(m : ℤ); cases m <;> rfl
  | negSucc m => rfl

lemma chB_is {n : ℕ} {T : List (List ℕ)} {L : List (List ℤ)} {s1 e : ℕ} (ck : chB n T L s1 e = true) (w : ℕ → ℝ) :
    (s1 / 2 ^ 34 - n * (e / 2 ^ 60)) * ∑ i ∈ range n, w i ^ 2 ≤ ∑ i ∈ range n, ∑ j ∈ range n, tR T i j * w i * w j := by
  have H : ∀ i < n, ∀ j < n, |tR T i j - (if i = j then (s1 : ℝ) / 2 ^ 34 else 0) - ∑ k ∈ range n, (nlz' (rwZ L i) k : ℝ) / 2 ^ 30 * ((nlz' (rwZ L j) k : ℝ) / 2 ^ 30)| ≤ (e : ℝ) / 2 ^ 60 := fun i hi j hj => by
    obtain ⟨l1, c⟩ := (Bool.and_eq_true_iff).1 (alR_is ck i hi)
    have := alR_is c j hj
    unfold ch1 at this
    have h := Nat.le_of_ble_eq_true this
    rw [ab_eq, ia_eq, im_eq, ia_eq, ineg_eq, dtZ_eq _ _ n (Nat.le_of_ble_eq_true l1)] at h
    have hz : |((nlt (rwT T i) j : ℤ) - 2 ^ 40 - (if i = j then (s1 : ℤ) else 0)) * 2 ^ 26 - ∑ k ∈ range n, nlz' (rwZ L i) k * nlz' (rwZ L j) k| ≤ (e : ℤ) := by
      rw [← Int.natCast_natAbs]
      refine le_trans (le_of_eq ?_) (Int.ofNat_le.2 h)
      congr 2
      have e1 : Int.negSucc (Nat.add 1099511627775 (Bool.rec (motive := fun _ => ℕ) 0 s1 (Nat.beq i j))) = -(2 ^ 40) - (if i = j then (s1 : ℤ) else 0) := by
        have g : ∀ b : ℕ, Int.negSucc (Nat.add 1099511627775 b) = -(2 ^ 40) - (b : ℤ) := fun b => by
          rw [Int.negSucc_eq, show Nat.add 1099511627775 b = 1099511627775 + b from rfl]
          push_cast; ring
        rw [g]
        by_cases q : i = j
        · subst q
          rw [if_pos rfl, show Nat.beq i i = true from Nat.beq_refl i]
        · have : Nat.beq i j = false := by
            cases h : Nat.beq i j
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h) q
          rw [if_neg q, this]; rfl
      rw [e1]
      show _ = ((nlt (rwT T i) j : ℤ) + (-(2 ^ 40) - if i = j then (s1 : ℤ) else 0)) * ((2 ^ 26 : ℕ) : ℤ) + -_
      push_cast; ring
    have hr : |((nlt (rwT T i) j : ℝ) - 2 ^ 40 - (if i = j then (s1 : ℝ) else 0)) * 2 ^ 26 - ∑ k ∈ range n, (nlz' (rwZ L i) k : ℝ) * nlz' (rwZ L j) k| ≤ (e : ℝ) := by
      have := (Int.cast_le (R := ℝ)).2 hz
      push_cast at this
      refine le_trans (le_of_eq ?_) this
      norm_num
    have e2 : tR T i j - (if i = j then (s1 : ℝ) / 2 ^ 34 else 0) - ∑ k ∈ range n, (nlz' (rwZ L i) k : ℝ) / 2 ^ 30 * ((nlz' (rwZ L j) k : ℝ) / 2 ^ 30) =
        (((nlt (rwT T i) j : ℝ) - 2 ^ 40 - (if i = j then (s1 : ℝ) else 0)) * 2 ^ 26 - ∑ k ∈ range n, (nlz' (rwZ L i) k : ℝ) * nlz' (rwZ L j) k) / 2 ^ 60 := by
      have s : ∑ k ∈ range n, (nlz' (rwZ L i) k : ℝ) / 2 ^ 30 * ((nlz' (rwZ L j) k : ℝ) / 2 ^ 30) = (∑ k ∈ range n, (nlz' (rwZ L i) k : ℝ) * nlz' (rwZ L j) k) / 2 ^ 60 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [s]; unfold tR
      split_ifs <;> ring
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 60)]
    exact div_le_div_of_nonneg_right hr (by positivity)
  set l : ℕ → ℕ → ℝ := fun i k => (nlz' (rwZ L i) k : ℝ) / 2 ^ 30 with hl
  set ε : ℝ := e / 2 ^ 60 with hε
  have p : ∀ i ∈ range n, ∀ j ∈ range n, ((if i = j then (s1 : ℝ) / 2 ^ 34 else 0) + ∑ k ∈ range n, l i k * l j k) * w i * w j - ε / 2 * (w i ^ 2 + w j ^ 2) ≤ tR T i j * w i * w j := fun i hi j hj => by
    obtain ⟨a1, a2⟩ := abs_le.1 (H i (mem_range.1 hi) j (mem_range.1 hj))
    set X := tR T i j - (if i = j then (s1 : ℝ) / 2 ^ 34 else 0) - ∑ k ∈ range n, l i k * l j k with hX
    have e : tR T i j = (if i = j then (s1 : ℝ) / 2 ^ 34 else 0) + ∑ k ∈ range n, l i k * l j k + X := by rw [hX]; ring
    rw [e]
    nlinarith [mul_nonneg (by linarith : 0 ≤ ε + X) (sq_nonneg (w i + w j)), mul_nonneg (by linarith : 0 ≤ ε - X) (sq_nonneg (w i - w j))]
  refine le_trans ?_ (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => p i hi j hj)
  have e1 : ∑ i ∈ range n, ∑ j ∈ range n, (((if i = j then (s1 : ℝ) / 2 ^ 34 else 0) + ∑ k ∈ range n, l i k * l j k) * w i * w j - ε / 2 * (w i ^ 2 + w j ^ 2)) =
      (s1 / 2 ^ 34 - n * ε) * ∑ i ∈ range n, w i ^ 2 + ∑ k ∈ range n, (∑ i ∈ range n, l i k * w i) ^ 2 := by
    have q1 : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then (s1 : ℝ) / 2 ^ 34 else 0) * w i * w j = s1 / 2 ^ 34 * ∑ i ∈ range n, w i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hi, if_true]; ring
    have q2 : ∑ i ∈ range n, ∑ j ∈ range n, (∑ k ∈ range n, l i k * l j k) * w i * w j = ∑ k ∈ range n, (∑ i ∈ range n, l i k * w i) ^ 2 := by
      have : ∀ k, (∑ i ∈ range n, l i k * w i) ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, l i k * l j k * w i * w j := fun k => by
        rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [this, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    have q3 : ∑ i ∈ range n, ∑ j ∈ range n, ε / 2 * (w i ^ 2 + w j ^ 2) = n * ε * ∑ i ∈ range n, w i ^ 2 := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]; ring
    simp only [Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, q1, q2, q3]; ring
  rw [e1]
  have : 0 ≤ ∑ k ∈ range n, (∑ i ∈ range n, l i k * w i) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith
end
end PU
#print axioms PU.chB_is
