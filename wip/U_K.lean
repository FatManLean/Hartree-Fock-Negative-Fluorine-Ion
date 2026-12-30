import U_J
open Finset MvPolynomial

/-! ### soundness of the cell test -/
namespace PU
open PK

noncomputable section
variable {c : UC} {KA KG kb dA dG : ℕ}

lemma tk_lst {α : Type} {n N : ℕ} (h : n ≤ N) (f : ℕ → α) : tk n (lst N f) = lst n f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact tk_eq n k f
lemma dp_lst {α : Type} {n N : ℕ} (h : n ≤ N) (f : ℕ → α) : dp n (lst N f) = lst (N - n) fun i => f (n + i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; rw [dp_eq, Nat.add_sub_cancel_left]

/-- **soundness**: a cell that passes gives symmetric polynomials whose residual is diagonally dominant on the whole cell, with the prescribed reserves -/
theorem uck_sound (hf : Fit c KA KG kb dA dG) {K S Gsn gtn As er : ℕ → ℕ} (hK : ∀ k < c.n, K k ≤ kb) {Ap Gp : ℕ → ℕ → Q} {an gn : ℕ → ℕ → ℤ}
    (hA : ∀ i < c.N, ∀ j < c.N, ∀ m, Good (lay c m) (Ap i j) (an i j) (dg dA) KA) (hG : ∀ a < c.ka, ∀ j < c.N, ∀ m, Good (lay c m) (Gp a j) (gn a j) (dg dG) KG)
    (hAs : ∀ r < c.N, (As r : ℤ) = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j + c.AB)
    (hGs : ∀ a < c.ka, (Gsn a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + c.C)
    {gd : ℕ → ℕ → ℕ} (hgd : ∀ r < c.N, ∀ a < c.ka, gd r a ≤ 2 ^ (c.b + 1) * c.e1 ∧ (gd r a : ℤ) = gn a r + c.bb) (hgt : ∀ r < c.N, gtn r = dv c.u (gd r) c.ka)
    (ck : uck c (lst c.n K) (lst (c.p + 1) S) (lst c.ka Gsn) (lst c.N gtn) (lst c.N As) (lst c.N er) = true) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) ∧ (∀ a < c.p + 1, S a = dv c.u (d a) (c.N * c.N)) ∧
      (∀ i < c.N, ∀ j < c.N, ∀ a < c.p + 1, d a (i * c.N + j) = d a (j * c.N + i)) ∧
      ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ 1) →
        (∀ r < c.n, (c.ld : ℝ) * er r + c.ld * ∑ j ∈ (range c.n).erase r, |evr y (Xp c d K Ap Gp r j)| + c.ln * ∑ j ∈ range (c.N - c.n), |evr y (Xp c d K Ap Gp r (c.n + j))| ≤ c.ld * evr y (Xp c d K Ap Gp r r)) ∧
        (∀ i < c.N - c.n, (c.ln : ℝ) * er (c.n + i) + c.ld * ∑ j ∈ range c.n, |evr y (Xp c d K Ap Gp (c.n + i) j)| + c.ln * ∑ j ∈ (range (c.N - c.n)).erase i, |evr y (Xp c d K Ap Gp (c.n + i) (c.n + j))| ≤
          c.ln * evr y (Xp c d K Ap Gp (c.n + i) (c.n + i))) := by
  have hnN := hf.nN; have hnk := hf.nk; have n0 := hf.n0
  have hw : 0 < c.w := w0 hf
  have hD : 0 < c.Dx := D0 hf
  unfold uck at ck
  obtain ⟨t1, ck⟩ := and_t ck
  obtain ⟨d, hd, hS⟩ := msk_ok c hw hD hf.b t1
  obtain ⟨r1, r2⟩ := rows_ok hf hd hS
  have r1' : rws c (pN (Nat.pow 2 c.w) (lst (c.p + 1) S)) (io c.N 0) = _ := r1
  have r2' : rws c (pD (Nat.pow 2 c.w) (dp 1 (lst (c.p + 1) S)) 1) (io c.N 0) = _ := r2
  rw [r1', r2'] at ck
  obtain ⟨f1, f2⟩ := facs_ok hf hd K Gsn gtn hgt
  rw [f1, f2] at ck
  obtain ⟨t2, ck⟩ := and_t ck
  have sy := smt_ok hf hd t2
  refine ⟨d, hd, hS, sy, ?_⟩
  have L0 : 0 < c.L := by show 0 < c.n + (c.ka + c.ka); omega
  have eb : pD (Nat.pow 2 c.w) (dp 1 (mp (fun _ => Nat.pow 2 c.b) (lst (c.p + 1) S))) 1 = dbb c := by
    rw [mp_eq, add_comm c.p 1, dp_eq, pD_eq]; rfl
  rw [eb, dl_pad L0 hf.L39, mp_eq, sN_eq] at ck
  have eN : Nat.sub c.N c.n = c.N - c.n := rfl
  rw [eN] at ck
  obtain ⟨t3, t4⟩ := and_t ck
  rw [io_eq] at t3 t4
  rw [tk_lst (by omega), tk_lst (by omega), tk_lst (by omega), tk_lst (by omega), tk_lst (by omega), tk_lst (by omega), tk_lst (by omega), rl_eq] at t3
  rw [dp_lst (by omega), dp_lst (by omega), dp_lst (by omega), dp_lst (by omega), dp_lst (by omega), tk_lst (by omega), dp_lst (by omega), rl_eq] at t4
  have T3 := tst_eq _ _ _ _ _ t3
  have T4 := tst_eq _ _ _ _ _ t4
  clear t1 t2 t3 t4 ck
  -- one row
  have row : ∀ r < c.N, _ := fun r hr => part_ok hf (x := xx c d K an gn r) (X := Xp c d K Ap Gp r) (fun j hj m => Xp_good hf hd hK hA hG hr hj m) hf.size
  have pr : ∀ r < c.N, _ := fun r hr => abf_sum hf hd hgd hr
  have M1 : c.M = 2 ^ c.u - 1 := rfl
  have ri := fun r (hr : r < c.N) => Rw_int hf hd (an := an) hK hGs hgd (Ab := As r) (a := dv c.u (abf c d gd r) c.L) (T := ∑ i ∈ range c.L, bk c.u c.M (dv c.u (abf c d gd r) c.L) i * bfn c d K Gsn i) hr (hAs r hr)
    (by rw [M1]; exact (row_mul (b := bfn c d K Gsn) (pr r hr).1 (pr r hr).2).2) (by rw [M1]; exact (row_mul (b := bfn c d K Gsn) (pr r hr).1 (pr r hr).2).1) (row r hr).1
  intro y hy
  constructor
  · intro r hr
    have hr' : r < c.N := by omega
    obtain ⟨⟨a1, a2⟩, ⟨a3, -⟩⟩ := (row r hr').2 _ ((ri r hr').1 hr) y hy
    have tt := ble_t (T3 r hr)
    have a2' := a2 r hr
    rw [zero_add] at tt
    set R := Rw c (QC c (dbb c) (∑ i ∈ range c.L, bfn c d K Gsn i)) (As r) (dv c.u (db c d r) c.N) (dv c.u (vb c d r) c.N) (dv c.u (abf c d gd r) c.L) (∑ i ∈ range c.L, bk c.u c.M (dv c.u (abf c d gd r) c.L) i * bfn c d K Gsn i) with hR
    have tt' : c.ld * (asN c c.n (R % c.Wn) + er r) + c.ln * asN c (c.N - c.n) (R / c.Wn) + 2 * c.ld * c.h1 ≤ 2 * c.ld * (R % c.Wn / 2 ^ (c.w * (c.Dx * r)) % 2 ^ c.w) := tt
    have ttr : (c.ld : ℝ) * (asN c c.n (R % c.Wn) + er r) + c.ln * asN c (c.N - c.n) (R / c.Wn) + 2 * c.ld * c.h1 ≤ 2 * c.ld * ((R % c.Wn / 2 ^ (c.w * (c.Dx * r)) % 2 ^ c.w : ℕ) : ℝ) := by exact_mod_cast tt'
    have b1 := mul_le_mul_of_nonneg_left a2' (Nat.cast_nonneg (α := ℝ) c.ld)
    have b2 := mul_le_mul_of_nonneg_left a3 (Nat.cast_nonneg (α := ℝ) c.ln)
    rw [mul_sub, mul_sub, mul_sub] at b1
    linarith
  · intro i hi
    have hr' : c.n + i < c.N := by omega
    obtain ⟨⟨a1, -⟩, ⟨a3, a4⟩⟩ := (row (c.n + i) hr').2 _ ((ri (c.n + i) hr').2 (by omega)) y hy
    have tt := ble_t (T4 i hi)
    have a4' := a4 i hi
    rw [zero_add] at tt
    set R := Rs c (QC c (dbb c) (∑ i ∈ range c.L, bfn c d K Gsn i)) (As (c.n + i)) (dv c.u (db c d (c.n + i)) c.N) (dv c.u (vb c d (c.n + i)) c.N) (dv c.u (abf c d gd (c.n + i)) c.L) (∑ q ∈ range c.L, bk c.u c.M (dv c.u (abf c d gd (c.n + i)) c.L) q * bfn c d K Gsn q) with hR
    have tt' : c.ld * asN c c.n (R % c.Wn) + c.ln * (asN c (c.N - c.n) (R / c.Wn) + er (c.n + i)) + 2 * c.ln * c.h1 ≤ 2 * c.ln * (R / c.Wn / 2 ^ (c.w * (c.Dx * i)) % 2 ^ c.w) := tt
    have ttr : (c.ld : ℝ) * asN c c.n (R % c.Wn) + c.ln * (asN c (c.N - c.n) (R / c.Wn) + er (c.n + i)) + 2 * c.ln * c.h1 ≤ 2 * c.ln * ((R / c.Wn / 2 ^ (c.w * (c.Dx * i)) % 2 ^ c.w : ℕ) : ℝ) := by exact_mod_cast tt'
    have b1 := mul_le_mul_of_nonneg_left a4' (Nat.cast_nonneg (α := ℝ) c.ln)
    have b2 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) c.ld)
    rw [mul_sub, mul_sub, mul_sub] at b1
    linarith
end
end PU

#print axioms PU.uck_sound
