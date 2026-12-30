import T_M
open Finset

/-! ### the table of the angular coefficients as a list -/
namespace PU
open PK

noncomputable section

lemma zp_min {α β γ : Type} (F : α → β → γ) : ∀ (a b : ℕ) (f : ℕ → α) (g : ℕ → β), zp F (lst a f) (lst b g) = lst (min a b) fun i => F (f i) (g i)
  | 0, b, f, g => by rw [Nat.zero_min]; rfl
  | a + 1, 0, f, g => by rw [Nat.min_zero, lst_succ]; rfl
  | a + 1, b + 1, f, g => by
    rw [Nat.succ_min_succ, lst_succ, lst_succ, lst_succ, ← zp_min F a b (fun i => f (i + 1)) fun i => g (i + 1)]; rfl

lemma cons0 (n : ℕ) (f : ℕ → ℤ) : Int.ofNat 0 :: lst n f = lst (n + 1) fun i => if i = 0 then 0 else f (i - 1) := by
  rw [lst_succ]; congr 1

lemma tS_eq (P : ℕ) {na n : ℕ} (hn : n < na) (α v : ℕ → ℤ) : tS P (lst na α) (lst (n + 1) v) = lst n fun i => iq (tXi α v i) P := by
  unfold tS
  have d : dp 1 (lst (n + 1) v) = lst n fun i => v (i + 1) := by rw [lst_succ]; rfl
  rw [d, cons0, cons0, zp_min, zp_min, zp_min, show min na n = n by omega, show min (na + 1) (n + 1 + 1) = n + 2 by omega, show min n (n + 2) = n by omega]
  refine lst_congr fun i _ => ?_
  rw [ia_eq, im_eq, im_eq]; congr 1
  unfold tXi
  rcases i with _ | i
  · simp
  · simp

lemma tQ_eq (P : ℕ) {na n : ℕ} (hn : n < na) (α v0 : ℕ → ℤ) (j : ℕ) :
    tQ P (lst na α) j (lst (n + 1) (vs P α v0 (j + 1))) (lst (n + 2) (vs P α v0 j)) = lst n (vs P α v0 (j + 2)) := by
  unfold tQ
  rw [tS_eq P hn, zp_min, show min n (n + 2) = n by omega]
  refine lst_congr fun i _ => ?_
  rw [ia_eq, ineg_eq, im_eq, im_eq, ← sub_eq_add_neg]; rfl

/-- **the lists are the vectors of the recursion** -/
theorem tT'_eq {β : Type} (P : ℕ) (F : List ℤ → β) {na : ℕ} (α v0 : ℕ → ℤ) : ∀ (J j n : ℕ), n + J < na →
    tT' P (lst na α) F J j (lst (n + J + 1) (vs P α v0 j)) (lst (n + J) (vs P α v0 (j + 1))) = lst J fun i => F (lst (n + J + 1 - i) (vs P α v0 (j + i)))
  | 0, _, _, _ => rfl
  | 1, j, n, h => by
    conv_rhs => rw [lst_succ]
    rfl
  | J + 2, j, n, h => by
    conv_rhs => rw [lst_succ]
    show F (lst (n + (J + 2) + 1) (vs P α v0 j)) :: tT' P (lst na α) F (J + 1) (j + 1) (lst (n + (J + 2)) (vs P α v0 (j + 1))) (tQ P (lst na α) j (lst (n + (J + 2)) (vs P α v0 (j + 1))) (lst (n + (J + 2) + 1) (vs P α v0 j))) = _
    rw [show n + (J + 2) = (n + (J + 1)) + 1 by omega, tQ_eq P (by omega : n + (J + 1) < na), tT'_eq P F α v0 (J + 1) (j + 1) n (by omega)]
    refine congrArg₂ _ rfl (lst_congr fun i hi => ?_)
    rw [show n + (J + 1) + 1 - i = n + (J + 1) + 1 + 1 - (i + 1) by omega, show j + 1 + i = j + (i + 1) by omega]

/-- square roots by a check of whole numbers -/
lemma aq_chk {s m k : ℕ} {α : ℕ} (h : m ≤ k + 1) (h1 : α ^ 2 * ((2 * k + 1) * (2 * k + 3)) ≤ 2 ^ (2 * s) * ((k + 1) ^ 2 - m ^ 2)) (h2 : 2 ^ (2 * s) * ((k + 1) ^ 2 - m ^ 2) ≤ (α + 1) ^ 2 * ((2 * k + 1) * (2 * k + 3))) :
    |2 ^ s * HR.aq m k - (α : ℤ)| ≤ 1 := by
  have sq := HR.aq_sq h
  have a0 := HR.aq_nn m k
  have p : (0 : ℝ) < (2 * k + 1) * (2 * k + 3) := by positivity
  have mk : m ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left h 2
  have h1' : (α : ℝ) ^ 2 * ((2 * k + 1) * (2 * k + 3)) ≤ 2 ^ (2 * s) * (((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).2 h1; push_cast [Nat.cast_sub mk] at this; exact this
  have h2' : 2 ^ (2 * s) * (((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2) ≤ ((α : ℝ) + 1) ^ 2 * ((2 * k + 1) * (2 * k + 3)) := by
    have := (Nat.cast_le (α := ℝ)).2 h2; push_cast [Nat.cast_sub mk] at this; exact this
  rw [← sq] at h1' h2'
  have e : (2 : ℝ) ^ (2 * s) * (HR.aq m k ^ 2 * ((2 * k + 1) * (2 * k + 3))) = (2 ^ s * HR.aq m k) ^ 2 * ((2 * k + 1) * (2 * k + 3)) := by rw [mul_pow, ← pow_mul, mul_comm s 2]; ring
  rw [e] at h1' h2'
  have g1 := le_of_mul_le_mul_right h1' p
  have g2 := le_of_mul_le_mul_right h2' p
  have b0 : 0 ≤ 2 ^ s * HR.aq m k := by positivity
  have u1 : (α : ℝ) ≤ 2 ^ s * HR.aq m k := le_of_sq_le_sq₀ g1 b0
  have u2 : 2 ^ s * HR.aq m k ≤ α + 1 := le_of_sq_le_sq₀ g2 (by positivity)
  rw [Int.cast_natCast, abs_le]; constructor <;> linarith
where
  le_of_sq_le_sq₀ {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by nlinarith [abs_le_abs_of_sq h, sq_nonneg (a - b)]
  abs_le_abs_of_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := sq_le_sq.1 h

end
end PU
#print axioms PU.tT'_eq
#print axioms PU.aq_chk
