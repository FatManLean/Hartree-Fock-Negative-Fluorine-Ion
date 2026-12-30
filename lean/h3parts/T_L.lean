import T_K
open Finset

/-! ### the table of the angular coefficients, computed with whole numbers -/
namespace PU
open PK

/-- division of an integer by a natural number, towards zero -/
noncomputable def iq (z : ℤ) (d : ℕ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun a => Int.ofNat (Nat.div a d)) (fun a => ineg (Int.ofNat (Nat.div (Nat.succ a) d))) z
/-- one application of the tridiagonal matrix; the result is one entry shorter -/
noncomputable def tS (P : ℕ) (A V : List ℤ) : List ℤ :=
  zp (fun a b => iq (ia a b) P) (zp im A (dp 1 V)) (zp im (Int.ofNat 0 :: A) (Int.ofNat 0 :: V))
/-- one step of the Legendre recursion -/
noncomputable def tQ (P : ℕ) (A : List ℤ) (j : ℕ) (V1 V0 : List ℤ) : List ℤ :=
  zp (fun x v => iq (ia (im (Int.ofNat (Nat.add (Nat.mul 2 j) 3)) x) (ineg (im (Int.ofNat (Nat.succ j)) v))) (Nat.add j 2)) (tS P A V1) V0
/-- the vectors of the orders `j, j+1, ...` -/
noncomputable def tT' {α : Type} (P : ℕ) (A : List ℤ) (F : List ℤ → α) (n : ℕ) : ℕ → List ℤ → List ℤ → List α :=
  Nat.rec (motive := fun _ => ℕ → List ℤ → List ℤ → List α) (fun _ _ _ => []) (fun _ ih j V0 V1 => F V0 :: ih (Nat.succ j) V1 (tQ P A j V1 V0)) n

noncomputable section

lemma iq_err (z : ℤ) {d : ℕ} (hd : 0 < d) : |(z : ℝ) / d - iq z d| ≤ 1 := by
  have pd : (0 : ℝ) < d := by exact_mod_cast hd
  have key : ∀ a : ℕ, |(a : ℝ) / d - ((a / d : ℕ) : ℝ)| ≤ 1 := fun a => by
    have h := Nat.div_add_mod a d
    have e : (a : ℝ) = d * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) := by exact_mod_cast h.symm
    have r : ((a % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt a hd).le
    have e2 : (a : ℝ) / d - ((a / d : ℕ) : ℝ) = ((a % d : ℕ) : ℝ) / d := by
      rw [eq_div_iff pd.ne', sub_mul, div_mul_cancel₀ _ pd.ne']; linarith
    rw [e2, abs_of_nonneg (by positivity), div_le_one pd]; exact r
  cases z with
  | ofNat a =>
    show |(((a : ℕ) : ℤ) : ℝ) / d - (((a / d : ℕ) : ℤ) : ℝ)| ≤ 1
    rw [Int.cast_natCast, Int.cast_natCast]; exact key a
  | negSucc a =>
    have := key (a + 1)
    show |((Int.negSucc a : ℤ) : ℝ) / d - ((ineg (((a + 1) / d : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 1
    rw [ineg_eq, Int.negSucc_eq, show (-((a : ℤ) + 1)) = -(((a + 1 : ℕ) : ℤ)) by push_cast; ring, Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast, neg_div, neg_sub_neg, abs_sub_comm]
    exact this

/-- integer version of the tridiagonal matrix -/
def tXi (α v : ℕ → ℤ) (i : ℕ) : ℤ := α i * v (i + 1) + (if i = 0 then 0 else α (i - 1) * v (i - 1))

/-- the recursion for functions -/
def vs (P : ℕ) (α v0 : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => v0
  | 1 => fun i => iq (tXi α v0 i) P
  | j + 2 => fun i => iq ((((2 * j + 3 : ℕ) : ℤ)) * iq (tXi α (vs P α v0 (j + 1)) i) P - ((j + 1 : ℕ) : ℤ) * vs P α v0 j i) (j + 2)

section err
variable {s : ℕ} {a : ℕ → ℝ} {α : ℕ → ℤ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hα : ∀ i, |2 ^ s * a i - α i| ≤ 1)
include ha0 ha1 hα

lemma tr1 {i : ℕ} {M : ℝ} {v : ℤ} {E B : ℝ} (hM : |M| ≤ B) (hv : |2 ^ s * M - v| ≤ E) (hE : E ≤ 2 ^ s) : |2 ^ s * (a i * M) - (α i * v : ℤ) / 2 ^ s| ≤ E + B + 1 := by
  have p : (0 : ℝ) < 2 ^ s := by positivity
  have e : 2 ^ s * (a i * M) - (α i * v : ℤ) / 2 ^ s = a i * (2 ^ s * M - v) + (2 ^ s * a i - α i) * v / 2 ^ s := by
    push_cast; field_simp; ring
  have v1 : |(v : ℝ)| ≤ 2 ^ s * B + E := by
    have : (v : ℝ) = 2 ^ s * M - (2 ^ s * M - v) := by ring
    rw [this]
    refine (abs_sub _ _).trans (add_le_add ?_ hv)
    rw [abs_mul, abs_of_pos p]; exact mul_le_mul_of_nonneg_left hM p.le
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 : |a i * (2 ^ s * M - v)| ≤ E := by
    rw [abs_mul, abs_of_nonneg (ha0 i)]; exact (mul_le_of_le_one_left (abs_nonneg _) (ha1 i)).trans hv
  have h2 : |(2 ^ s * a i - α i) * v / 2 ^ s| ≤ B + 1 := by
    rw [abs_div, abs_mul, abs_of_pos p, div_le_iff₀ p]
    calc _ ≤ 1 * |(v : ℝ)| := mul_le_mul_of_nonneg_right (hα i) (abs_nonneg _)
      _ ≤ (B + 1) * 2 ^ s := by linarith
  linarith

lemma trX {i : ℕ} {M : ℕ → ℝ} {v : ℕ → ℤ} {E B : ℝ} (hB : 0 ≤ B) (hE0 : 0 ≤ E) (hM : ∀ i, |M i| ≤ B) (hv : ∀ k ≤ i + 1, |2 ^ s * M k - v k| ≤ E) (hE : E ≤ 2 ^ s) :
    |2 ^ s * (a i * M (i + 1) + (if i = 0 then 0 else a (i - 1) * M (i - 1))) - iq (tXi α v i) (2 ^ s)| ≤ 2 * E + 2 * B + 3 := by
  have h1 := tr1 ha0 ha1 hα (i := i) (hM (i + 1)) (hv (i + 1) le_rfl) hE
  have h3 := iq_err (tXi α v i) (d := 2 ^ s) (by positivity)
  push_cast at h3
  rcases i with _ | i
  · simp only [if_true, add_zero, tXi] at h3 ⊢
    have := abs_add_le (2 ^ s * (a 0 * M (0 + 1)) - ((α 0 * v (0 + 1) : ℤ) : ℝ) / 2 ^ s) (((α 0 * v (0 + 1) : ℤ) : ℝ) / 2 ^ s - iq (α 0 * v (0 + 1)) (2 ^ s))
    rw [sub_add_sub_cancel] at this
    linarith
  · have h2 := tr1 ha0 ha1 hα (i := i) (hM i) (hv i (by omega)) hE
    have e : tXi α v (i + 1) = α (i + 1) * v (i + 1 + 1) + α i * v i := by unfold tXi; rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    rw [e] at h3 ⊢
    have t := abs_add_le (2 ^ s * (a (i + 1) * M (i + 1 + 1)) - ((α (i + 1) * v (i + 1 + 1) : ℤ) : ℝ) / 2 ^ s) (2 ^ s * (a i * M i) - ((α i * v i : ℤ) : ℝ) / 2 ^ s)
    have u := abs_add_le (2 ^ s * (a (i + 1) * M (i + 1 + 1)) - ((α (i + 1) * v (i + 1 + 1) : ℤ) : ℝ) / 2 ^ s + (2 ^ s * (a i * M i) - ((α i * v i : ℤ) : ℝ) / 2 ^ s))
      (((α (i + 1) * v (i + 1 + 1) + α i * v i : ℤ) : ℝ) / 2 ^ s - iq (α (i + 1) * v (i + 1 + 1) + α i * v i) (2 ^ s))
    have eq : 2 ^ s * (a (i + 1) * M (i + 1 + 1)) - ((α (i + 1) * v (i + 1 + 1) : ℤ) : ℝ) / 2 ^ s + (2 ^ s * (a i * M i) - ((α i * v i : ℤ) : ℝ) / 2 ^ s) +
        (((α (i + 1) * v (i + 1 + 1) + α i * v i : ℤ) : ℝ) / 2 ^ s - iq (α (i + 1) * v (i + 1 + 1) + α i * v i) (2 ^ s)) =
        2 ^ s * (a (i + 1) * M (i + 1 + 1) + a i * M i) - iq (α (i + 1) * v (i + 1 + 1) + α i * v i) (2 ^ s) := by push_cast; ring
    rw [eq] at u
    linarith

/-- **error of the table** -/
theorem vs_err {M : ℕ → ℕ → ℝ} {v0 : ℕ → ℤ} {n : ℕ} (hs : 3 * (6 : ℝ) ^ n ≤ 2 ^ s) (h0 : ∀ i, 2 ^ s * M 0 i = v0 i) (b0 : ∀ i, |M 0 i| ≤ 1)
    (h1 : ∀ i, M 1 i = a i * M 0 (i + 1) + (if i = 0 then 0 else a (i - 1) * M 0 (i - 1)))
    (hr : ∀ (j i : ℕ), ((j : ℝ) + 2) * M (j + 2) i = (2 * j + 3) * (a i * M (j + 1) (i + 1) + (if i = 0 then 0 else a (i - 1) * M (j + 1) (i - 1))) - (j + 1) * M j i) :
    ∀ j : ℕ, (∀ i, |M j i| ≤ 5 ^ j) ∧ ∀ i, i + j ≤ n → |2 ^ s * M j i - vs (2 ^ s) α v0 j i| ≤ 3 * 6 ^ j := by
  have tb : ∀ {f : ℕ → ℝ} {B : ℝ}, 0 ≤ B → (∀ i, |f i| ≤ B) → ∀ i, |a i * f (i + 1) + (if i = 0 then 0 else a (i - 1) * f (i - 1))| ≤ 2 * B := fun {f B} hB hf i => by
    have x : ∀ k l, |a k * f l| ≤ B := fun k l => by rw [abs_mul, abs_of_nonneg (ha0 k)]; exact (mul_le_of_le_one_left (abs_nonneg _) (ha1 k)).trans (hf l)
    refine (abs_add_le _ _).trans ?_
    split_ifs
    · rw [abs_zero]; linarith [x i (i + 1)]
    · linarith [x i (i + 1), x (i - 1) (i - 1)]
  have le6 : ∀ {j : ℕ}, j ≤ n → 3 * (6 : ℝ) ^ j ≤ 2 ^ s := fun {j} hj => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by norm_num)).trans hs
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · exact ⟨by simpa using b0, fun i _ => by rw [h0]; simp [vs]⟩
    · refine ⟨fun i => by rw [h1]; have := tb zero_le_one b0 i; norm_num; linarith, fun i hi => ?_⟩
      have := trX ha0 ha1 hα (i := i) (M := M 0) (v := v0) (E := 0) (B := 1) zero_le_one le_rfl b0 (fun k _ => by rw [h0]; simp) (by positivity)
      rw [h1]
      refine this.trans ?_; norm_num
    · obtain ⟨b1, e1⟩ := ih (j + 1) (by omega)
      obtain ⟨b2, e2⟩ := ih j (by omega)
      have pj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have c1 : (2 * (j : ℝ) + 3) / (j + 2) ≤ 2 := by rw [div_le_iff₀ pj]; linarith
      have c2 : ((j : ℝ) + 1) / (j + 2) ≤ 1 := by rw [div_le_one pj]; linarith
      have f5 : (0 : ℝ) < 5 ^ j := by positivity
      have f6 : (5 : ℝ) ^ j ≤ 6 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have one6 : (1 : ℝ) ≤ 6 ^ j := one_le_pow₀ (by norm_num)
      have rec' : ∀ i, M (j + 2) i = (2 * j + 3) / (j + 2) * (a i * M (j + 1) (i + 1) + (if i = 0 then 0 else a (i - 1) * M (j + 1) (i - 1))) - (j + 1) / (j + 2) * M j i := fun i => by
        have := hr j i
        field_simp; linarith
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rw [rec' i]
        have t1 := tb (by positivity) b1 i
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 * j + 3) / (j + 2) by positivity), abs_of_nonneg (show (0 : ℝ) ≤ (j + 1) / (j + 2) by positivity)]
        have u1 := mul_le_mul c1 t1 (abs_nonneg _) (by norm_num)
        have u2 := mul_le_mul c2 (b2 i) (abs_nonneg _) (by norm_num)
        rw [pow_succ, pow_succ] at *
        linarith
      · set X : ℝ := a i * M (j + 1) (i + 1) + (if i = 0 then 0 else a (i - 1) * M (j + 1) (i - 1)) with hX
        set xi : ℤ := iq (tXi α (vs (2 ^ s) α v0 (j + 1)) i) (2 ^ s) with hxi
        have t := trX ha0 ha1 hα (i := i) (M := M (j + 1)) (v := vs (2 ^ s) α v0 (j + 1)) (E := 3 * 6 ^ (j + 1)) (B := 5 ^ (j + 1)) (by positivity) (by positivity) b1 (fun k hk => e1 k (by omega)) (le6 (by omega))
        rw [← hX, ← hxi] at t
        have o := e2 i (by omega)
        have q := iq_err (((2 * j + 3 : ℕ) : ℤ) * xi - ((j + 1 : ℕ) : ℤ) * vs (2 ^ s) α v0 j i) (d := j + 2) (by omega)
        show |2 ^ s * M (j + 2) i - (iq (((2 * j + 3 : ℕ) : ℤ) * xi - ((j + 1 : ℕ) : ℤ) * vs (2 ^ s) α v0 j i) (j + 2) : ℤ)| ≤ _
        set w := iq (((2 * j + 3 : ℕ) : ℤ) * xi - ((j + 1 : ℕ) : ℤ) * vs (2 ^ s) α v0 j i) (j + 2)
        have e : 2 ^ s * M (j + 2) i - w = (2 * j + 3) / (j + 2) * (2 ^ s * X - xi) - (j + 1) / (j + 2) * (2 ^ s * M j i - vs (2 ^ s) α v0 j i) +
            (((((2 * j + 3 : ℕ) : ℤ) * xi - ((j + 1 : ℕ) : ℤ) * vs (2 ^ s) α v0 j i : ℤ) : ℝ) / ((j + 2 : ℕ) : ℝ) - w) := by
          rw [rec' i]; push_cast; field_simp; ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        have a1 := abs_sub ((2 * (j : ℝ) + 3) / (j + 2) * (2 ^ s * X - xi)) ((j + 1) / (j + 2) * (2 ^ s * M j i - vs (2 ^ s) α v0 j i))
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 * j + 3) / (j + 2) by positivity), abs_of_nonneg (show (0 : ℝ) ≤ (j + 1) / (j + 2) by positivity)] at a1
        have u1 := mul_le_mul c1 t (abs_nonneg _) (by norm_num)
        have u2 := mul_le_mul c2 o (abs_nonneg _) (by norm_num)
        rw [pow_succ, pow_succ] at *
        linarith
end err

end
end PU
#print axioms PU.vs_err
