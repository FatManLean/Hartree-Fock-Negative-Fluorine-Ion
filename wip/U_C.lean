import U_B
open Finset

/-! ### blocks of packed numbers -/
namespace PU
open PK

lemma dv_sum (u : ℕ) (c : ℕ → ℕ) (n : ℕ) : dv u c n = ∑ i ∈ range n, c i * (2 ^ u) ^ i := by
  have := dv_int u n c
  exact_mod_cast this

lemma dv_lt (u : ℕ) (c : ℕ → ℕ) : ∀ n, (∀ i < n, c i < 2 ^ u) → dv u c n < 2 ^ (u * n) := by
  intro n
  induction n generalizing c with
  | zero => intro _; simp [dv]
  | succ n ih =>
    intro h
    have h1 := ih (fun i => c (i + 1)) fun i hi => h (i + 1) (by omega)
    have h0 := h 0 (by omega)
    rw [dv, Nat.mul_succ, pow_add]
    have : 2 ^ u * dv u (fun i => c (i + 1)) n + 2 ^ u ≤ 2 ^ u * 2 ^ (u * n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    rw [mul_comm (2 ^ (u * n))]; omega

lemma bk_eq (u A i : ℕ) : bk u (2 ^ u - 1) A i = A / 2 ^ (u * i) % 2 ^ u := by
  show A >>> (i * u) &&& (2 ^ u - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, mul_comm]

lemma bk_dv {u n : ℕ} {c : ℕ → ℕ} (h : ∀ i < n, c i < 2 ^ u) {i : ℕ} (hi : i < n) : bk u (2 ^ u - 1) (dv u c n) i = c i := by
  rw [bk_eq]; exact dig_dv n c h i hi

/-- the digit sum by casting out -/
lemma mod_dv {u n : ℕ} {c : ℕ → ℕ} (h : ∑ i ∈ range n, c i < 2 ^ u - 1) : dv u c n % (2 ^ u - 1) = ∑ i ∈ range n, c i := by
  have p : 1 ≤ 2 ^ u := Nat.one_le_two_pow
  have e : dv u c n ≡ ∑ i ∈ range n, c i [MOD (2 ^ u - 1)] := by
    rw [dv_sum]
    have h1 : 2 ^ u ≡ 1 [MOD (2 ^ u - 1)] := by
      have : 2 ^ u = 1 + (2 ^ u - 1) := by omega
      conv_lhs => rw [this]
      exact Nat.add_modEq_right
    have h2 : ∀ i, c i * (2 ^ u) ^ i ≡ c i [MOD (2 ^ u - 1)] := fun i => by
      have := (h1.pow i).mul_left (c i)
      simpa using this
    clear h
    induction n with
    | zero => exact Nat.ModEq.refl _
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact ih.add (h2 n)
  have e' : dv u c n % (2 ^ u - 1) = (∑ i ∈ range n, c i) % (2 ^ u - 1) := e
  rw [e', Nat.mod_eq_of_lt h]

lemma dv_add (u : ℕ) (c d : ℕ → ℕ) (n : ℕ) : dv u c n + dv u d n = dv u (fun i => c i + d i) n := by
  rw [dv_sum, dv_sum, dv_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

lemma dv_mono (u : ℕ) {c d : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, c i ≤ d i) : dv u c n ≤ dv u d n := by
  rw [dv_sum, dv_sum]; exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (h i (Finset.mem_range.1 hi))

/-- splitting into the first `n` blocks and the rest -/
lemma dv_split (u : ℕ) (c : ℕ → ℕ) (n k : ℕ) : dv u c (n + k) = dv u c n + 2 ^ (u * n) * dv u (fun i => c (n + i)) k := by
  rw [dv_sum, dv_sum, dv_sum, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_add, pow_mul]; ring

lemma low_dv {u n k : ℕ} {c : ℕ → ℕ} (h : ∀ i < n, c i < 2 ^ u) : dv u c (n + k) % 2 ^ (u * n) = dv u c n := by
  rw [dv_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (dv_lt u c n h)]

lemma high_dv {u n k : ℕ} {c : ℕ → ℕ} (h : ∀ i < n, c i < 2 ^ u) : dv u c (n + k) / 2 ^ (u * n) = dv u (fun i => c (n + i)) k := by
  rw [dv_split, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (dv_lt u c n h), zero_add]

/-- rows of a matrix stored row by row -/
lemma dv_rows (u N : ℕ) (f : ℕ → ℕ) : ∀ m, dv u f (m * N) = dv (u * N) (fun r => dv u (fun c => f (r * N + c)) N) m
  | 0 => by simp [dv]
  | m + 1 => by
    have h1 := dv_split u f (m * N) N
    have h2 := dv_split (u * N) (fun r => dv u (fun c => f (r * N + c)) N) m 1
    rw [Nat.succ_mul, h1, dv_rows u N f m, h2]
    congr 1
    simp only [dv, mul_zero, zero_add, add_zero]
    rw [mul_comm m N, mul_assoc]

/-- one row -/
lemma row_get {u N m : ℕ} {f : ℕ → ℕ} (h : ∀ j < m * N, f j < 2 ^ u) {r : ℕ} (hr : r < m) :
    bk (u * N) (2 ^ (u * N) - 1) (dv u f (m * N)) r = dv u (fun c => f (r * N + c)) N := by
  rw [dv_rows]
  refine bk_dv (fun i hi => dv_lt u _ N fun c hc => h _ ?_) hr
  calc i * N + c < i * N + N := by omega
    _ = (i + 1) * N := by ring
    _ ≤ m * N := Nat.mul_le_mul_right _ hi

/-- packed polynomials from packed coefficients -/
lemma dv_poly (u w p : ℕ) (d : ℕ → ℕ → ℕ) (m : ℕ) : ∑ a ∈ range p, dv u (d a) m * (2 ^ w) ^ a = dv u (fun j => ∑ a ∈ range p, d a j * (2 ^ w) ^ a) m := by
  simp only [dv_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

/-- sparse digits: one mask bounds all of them -/
lemma mask_dv {u b m z : ℕ} (hb : b + 1 ≤ u) (hz : z < 2 ^ (u * m)) (hm : z &&& rep u (2 ^ u - 2 ^ (b + 1)) m = 0) :
    z = dv u (fun i => z / 2 ^ (u * i) % 2 ^ u) m ∧ ∀ i < m, z / 2 ^ (u * i) % 2 ^ u < 2 ^ (b + 1) := by
  rcases m with _ | q
  · simp at hz; subst hz; simp [dv]
  · obtain ⟨h1, h2⟩ := leaf_digits (w := u) (b := b) (q := q) hb hz hm
    exact ⟨h2, h1⟩

lemma rep_sum (u m : ℕ) (n : ℕ) : rep u m n = ∑ i ∈ range n, m * (2 ^ u) ^ i := by rw [rep_dv, dv_sum]

/-- closed form of a constant digit string -/
lemma rep_div {u : ℕ} (hu : 0 < u) (m n : ℕ) : m * ((2 ^ (u * n) - 1) / (2 ^ u - 1)) = rep u m n := by
  have p : 0 < 2 ^ u - 1 := by
    have : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    omega
  have e := rep_mul u 1 n
  rw [one_mul] at e
  rw [← e, Nat.mul_div_cancel _ p, rep_sum, rep_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### the product of one row -/

/-- removing the shifts -/
lemma unbias (L : ℕ) (a B : ℕ → ℤ) (t C : ℤ) : ∑ i ∈ range L, a i * B i =
    ∑ i ∈ range L, (a i + t) * (B i + C) - t * ∑ i ∈ range L, (B i + C) - C * ∑ i ∈ range L, (a i + t) + L * t * C := by
  simp only [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : ∑ i ∈ range L, t * B i = t * ∑ i ∈ range L, B i := by rw [Finset.mul_sum]
  have e2 : ∑ i ∈ range L, a i * C = C * ∑ i ∈ range L, a i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e3 : ∑ i ∈ range L, C * a i = C * ∑ i ∈ range L, a i := by rw [Finset.mul_sum]
  rw [e1, e2, e3]; ring

theorem row_mul {u L : ℕ} {a b : ℕ → ℕ} (ha : ∀ i < L, a i < 2 ^ u) (hs : ∑ i ∈ range L, a i < 2 ^ u - 1) :
    ∑ i ∈ range L, bk u (2 ^ u - 1) (dv u a L) i * b i = ∑ i ∈ range L, a i * b i ∧ dv u a L % (2 ^ u - 1) = ∑ i ∈ range L, a i :=
  ⟨Finset.sum_congr rfl fun i hi => by rw [bk_dv ha (Finset.mem_range.1 hi)], mod_dv hs⟩

end PU

#print axioms PU.row_mul
