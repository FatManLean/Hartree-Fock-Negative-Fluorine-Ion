import U_I
open Finset MvPolynomial

/-! ### soundness of the cell test: conclusion -/
namespace PU
open PK

lemma and_t {a b : Bool} (h : and a b = true) : a = true ∧ b = true := (Bool.and_eq_true_iff).1 h
lemma ble_t {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

/-- digits from the mask -/
theorem msk_ok (c : UC) (hw : 0 < c.w) (hD : 0 < c.Dx) (hb : c.b + 1 < c.w) {S : ℕ → ℕ} {m : ℕ} (h : msk c (lst m S) = true) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < m, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) ∧ ∀ a < m, S a = dv c.u (d a) (c.N * c.N) := by
  obtain ⟨h1, h2⟩ := and_t h
  have h1' : orl (lst m S) 0 < 2 ^ (c.u * (c.N * c.N)) := ble_t h1
  have h2' : orl (lst m S) 0 &&& ((2 ^ c.u - 2 ^ (c.b + 1)) * c.jn (c.N * c.N)) = 0 := Nat.eq_of_beq_eq_true h2
  have r : (2 ^ c.u - 2 ^ (c.b + 1)) * c.jn (c.N * c.N) = rep c.u (2 ^ c.u - 2 ^ (c.b + 1)) (c.N * c.N) := rep_div (Nat.mul_pos hw hD) _ _
  rw [r] at h2'
  have k1 := (orl_eq m S 0 _ h2').2
  have k2 := (orl_le m S 0).2
  have ub : c.b + 1 ≤ c.u := by
    have : c.w * 1 ≤ c.w * c.Dx := Nat.mul_le_mul_left _ hD
    show c.b + 1 ≤ c.w * c.Dx; omega
  refine ⟨fun a j => S a / 2 ^ (c.u * j) % 2 ^ c.u, fun a ha j hj => ?_, fun a ha => ?_⟩
  · exact (mask_dv ub ((k2 a ha).trans_lt h1') (k1 a ha)).2 j hj
  · exact (mask_dv ub ((k2 a ha).trans_lt h1') (k1 a ha)).1

lemma lst_get {α : Type} : ∀ {m : ℕ} {f g : ℕ → α}, lst m f = lst m g → ∀ i < m, f i = g i
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | m + 1, f, g, h, i, hi => by
    rw [lst_succ, lst_succ, List.cons.injEq] at h
    rcases i with _ | i
    · exact h.1
    · exact lst_get h.2 i (by omega)

noncomputable section
variable {c : UC} {KA KG kb dA dG : ℕ}

/-- the rows of values and derivatives -/
lemma rows_ok (hf : Fit c KA KG kb dA dG) {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) {S : ℕ → ℕ} (hS : ∀ a < c.p + 1, S a = dv c.u (d a) (c.N * c.N)) :
    rws c (pN (2 ^ c.w) (lst (c.p + 1) S)) (io c.N 0) = lst c.N (fun r => dv c.u (vb c d r) c.N) ∧
    rws c (pD (2 ^ c.w) (dp 1 (lst (c.p + 1) S)) 1) (io c.N 0) = lst c.N (fun r => dv c.u (db c d r) c.N) := by
  have hN : 0 < c.N := by have := hf.nN; omega
  have split : ∀ j < c.N * c.N, j / c.N < c.N ∧ j % c.N < c.N ∧ j / c.N * c.N + j % c.N = j := fun j hj =>
    ⟨Nat.div_lt_of_lt_mul hj, Nat.mod_lt _ hN, by rw [mul_comm]; exact Nat.div_add_mod j c.N⟩
  have e1 : pN (2 ^ c.w) (lst (c.p + 1) S) = dv c.u (fun j => ∑ a ∈ range (c.p + 1), d a j * (2 ^ c.w) ^ a) (c.N * c.N) := by
    rw [pN_eq, ← dv_poly]; exact Finset.sum_congr rfl fun a ha => by rw [hS a (Finset.mem_range.1 ha)]
  have e2 : pD (2 ^ c.w) (dp 1 (lst (c.p + 1) S)) 1 = dv c.u (fun j => ∑ a ∈ range c.p, (1 + a) * d (1 + a) j * (2 ^ c.w) ^ a) (c.N * c.N) := by
    rw [add_comm c.p 1, dp_eq, pD_eq, ← dv_poly]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hS (1 + a) (by have := Finset.mem_range.1 ha; omega), dv_mul]
  constructor
  · unfold rws; rw [io_eq, mp_eq]
    refine lst_congr fun r hr => ?_
    rw [zero_add, e1]
    exact row_get (f := fun j => ∑ a ∈ range (c.p + 1), d a j * (2 ^ c.w) ^ a) (fun j hj => by
      obtain ⟨s1, s2, s3⟩ := split j hj
      have := (vb_lt hf hd s1 s2).1
      unfold vb at this; rwa [s3] at this) hr
  · unfold rws; rw [io_eq, mp_eq]
    refine lst_congr fun r hr => ?_
    rw [zero_add, e2]
    exact row_get (f := fun j => ∑ a ∈ range c.p, (1 + a) * d (1 + a) j * (2 ^ c.w) ^ a) (fun j hj => by
      obtain ⟨s1, s2, s3⟩ := split j hj
      have := db_lt hf hd s1 s2
      unfold db at this; rwa [s3] at this) hr

/-- the lists of factors -/
lemma facs_ok (hf : Fit c KA KG kb dA dG) {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) (K Gsn gtn : ℕ → ℕ) {gd : ℕ → ℕ → ℕ} (hgt : ∀ r < c.N, gtn r = dv c.u (gd r) c.ka) :
    bl c (lst c.n K) (lst c.N fun r => dv c.u (vb c d r) c.N) (lst c.ka Gsn) = lst c.L (bfn c d K Gsn) ∧
    al c (lst c.N fun r => dv c.u (vb c d r) c.N) (lst c.N gtn) = lst c.N fun r => dv c.u (abf c d gd r) c.L := by
  have hnN := hf.nN; have hnk := hf.nk
  have L1 : c.L = c.n + (c.ka + c.ka) := rfl
  constructor
  · obtain ⟨q, hq⟩ : ∃ q, c.N = c.n + (c.ka + q) := ⟨c.N - c.n - c.ka, by omega⟩
    have t1 : tk c.n (lst c.N fun r => dv c.u (vb c d r) c.N) = lst c.n fun r => dv c.u (vb c d r) c.N := by
      conv_lhs => rw [show lst c.N = lst (c.n + (c.ka + q)) from by rw [← hq]]
      exact tk_eq _ _ _
    have t2 : tk c.ka (dp c.n (lst c.N fun r => dv c.u (vb c d r) c.N)) = lst c.ka fun a => dv c.u (vb c d (c.n + a)) c.N := by
      conv_lhs => rw [show lst c.N = lst (c.n + (c.ka + q)) from by rw [← hq]]
      rw [dp_eq, tk_eq]
    unfold bl
    rw [t1, t2, zp_eq, mp_eq, app_eq, app_eq, L1]
    refine lst_congr fun i hi => ?_
    unfold bfn
    by_cases h1 : i < c.n
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : i - c.n < c.ka
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega), show c.n + (i - c.n - c.ka) = i - c.ka by omega]; rfl
  · unfold al; rw [zp_eq]
    refine lst_congr fun r hr => ?_
    have low : dv c.u (vb c d r) c.N % 2 ^ (c.u * (c.n + c.ka)) = dv c.u (vb c d r) (c.n + c.ka) := by
      have := low_dv (u := c.u) (n := c.n + c.ka) (k := c.N - (c.n + c.ka)) (c := vb c d r) fun i hi => (vb_lt hf hd hr (by omega)).1
      rwa [show c.n + c.ka + (c.N - (c.n + c.ka)) = c.N by omega] at this
    show dv c.u (vb c d r) c.N % 2 ^ (c.u * (c.n + c.ka)) + gtn r * 2 ^ (c.u * (c.n + c.ka)) = _
    rw [low, hgt r hr, L1, ← add_assoc, dv_split c.u (abf c d gd r) (c.n + c.ka) c.ka, mul_comm (2 ^ (c.u * (c.n + c.ka)))]
    congr 1
    · exact dv_congr _ fun i hi => by unfold abf; rw [if_pos hi]
    · congr 1; exact dv_congr _ fun i hi => by unfold abf; rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- symmetry of the digits -/
lemma smt_ok (hf : Fit c KA KG kb dA dG) {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1))
    (h : smt c (lst c.N fun r => dv c.u (vb c d r) c.N) (io c.N 0) = true) : ∀ i < c.N, ∀ j < c.N, ∀ a < c.p + 1, d a (i * c.N + j) = d a (j * c.N + i) := by
  have hN : 0 < c.N := by have := hf.nN; omega
  unfold smt at h
  rw [tl_pad hN hf.N43, io_eq, mp_eq, mp_eq, zp_eq] at h
  have h1 := andl_eq _ _ h
  have blk : ∀ i < c.N, ∀ j < c.N, vb c d i j = vb c d j i := fun i hi j hj => by
    have e := Nat.eq_of_beq_eq_true (h1 j hj)
    have e' : ∑ k ∈ range c.N, vb c d k j * (2 ^ c.u) ^ k = dv c.u (vb c d j) c.N := by
      rw [← e]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have : Nat.land (Nat.shiftRight (dv c.u (vb c d k) c.N) (Nat.mul (0 + j) c.u)) c.M = vb c d k j := by
        rw [zero_add]; exact bk_dv (fun q hq => (vb_lt hf hd hk' hq).1) hj
      rw [this, ← pow_mul, mul_comm c.u k]
    rw [← dv_sum] at e'
    have g1 := bk_dv (fun q hq => (vb_lt hf hd hq hj).1) hi (c := fun k => vb c d k j)
    have g2 := bk_dv (fun q hq => (vb_lt hf hd hj hq).1) hi (c := vb c d j)
    rw [e'] at g1
    rw [← g1, g2]
  intro i hi j hj a ha
  have e := blk i hi j hj
  unfold vb at e
  rw [← dv_sum c.w (fun a => d a (i * c.N + j)), ← dv_sum c.w (fun a => d a (j * c.N + i))] at e
  have hb := hf.b
  have k : ∀ i' < c.N, ∀ j' < c.N, ∀ a < c.p + 1, d a (i' * c.N + j') < 2 ^ c.w := fun i' hi' j' hj' a ha =>
    (hd a ha _ (idx hd hi' hj')).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have g1 := bk_dv (k i hi j hj) ha
  have g2 := bk_dv (k j hj i hi) ha
  rw [e] at g1
  rw [← g1, g2]

/-- the shifted row splits into its two parts -/
theorem part_ok (hf : Fit c KA KG kb dA dG) {x : ℕ → ℤ} {X : ℕ → Q} {Kx : ℕ} (g : ∀ j < c.N, ∀ m, Good (lay c m) (X j) (x j) (dg (c.Dx - 1)) Kx) (hKx : c.N * Kx < 2 ^ (c.w - 1)) :
    0 ≤ ∑ j ∈ range c.N, x j * ((2 : ℤ) ^ c.u) ^ j + c.H c.N ∧ ∀ R : ℕ, (R : ℤ) = ∑ j ∈ range c.N, x j * ((2 : ℤ) ^ c.u) ^ j + c.H c.N → ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ 1) →
      (∑ j ∈ range c.n, |evr y (X j)| ≤ asN c c.n (R % c.Wn) ∧ ∀ i < c.n, 2 * ((R % c.Wn / 2 ^ (c.w * (c.Dx * i)) % 2 ^ c.w : ℕ) : ℝ) - 2 * c.h1 - asN c c.n (R % c.Wn) ≤ evr y (X i) - ∑ j ∈ (range c.n).erase i, |evr y (X j)|) ∧
      (∑ j ∈ range (c.N - c.n), |evr y (X (c.n + j))| ≤ asN c (c.N - c.n) (R / c.Wn) ∧
        ∀ i < c.N - c.n, 2 * ((R / c.Wn / 2 ^ (c.w * (c.Dx * i)) % 2 ^ c.w : ℕ) : ℝ) - 2 * c.h1 - asN c (c.N - c.n) (R / c.Wn) ≤ evr y (X (c.n + i)) - ∑ j ∈ (range (c.N - c.n)).erase i, |evr y (X (c.n + j))|) := by
  have hnN := hf.nN; have n0 := hf.n0; have hw := hf.w; have hDx := hf.Dx
  have w0' : 0 < c.w := by omega
  -- one part
  have part : ∀ (m s : ℕ), 0 < m → s + m ≤ c.N → ∃ M : ℕ, (M : ℤ) = ∑ j ∈ range m, x (s + j) * ((2 : ℤ) ^ c.u) ^ j + c.H m ∧ M < 2 ^ (c.u * m) ∧ ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ 1) →
      (∑ j ∈ range m, |evr y (X (s + j))| ≤ asN c m M ∧ ∀ i < m, 2 * ((M / 2 ^ (c.w * (c.Dx * i)) % 2 ^ c.w : ℕ) : ℝ) - 2 * c.h1 - asN c m M ≤ evr y (X (s + i)) - ∑ j ∈ (range m).erase i, |evr y (X (s + j))|) := by
    intro m s m0 hs
    have h0 : ∀ j < m, ∀ u ∈ (X (s + j)).support, u 2 = 0 := fun j hj u hu => by
      have := (g (s + j) (by omega) m).deg u hu 2
      simpa [dg, Pi.single_apply] using this
    have rg := row_good (R := lay c m) (D := dg (c.Dx - 1)) (by simp [dg, Pi.single_apply]) m (e := fun j => X (s + j)) (N := fun j => x (s + j)) (K := Kx) fun j hj => g (s + j) (by omega) m
    have hD : ∀ i, (Function.update (dg (c.Dx - 1)) 2 (m - 1)) i < (lay c m).d i := fun i => by
      fin_cases i <;> simp [dg, lay, Function.update, Pi.single_apply] <;> omega
    have hKm : m * Kx < 2 ^ ((lay c m).w - 1) := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hKx
    have hH : c.H m = rep (lay c m).w (2 ^ ((lay c m).w - 1)) (lay c m).size := by rw [lay_size]; exact H_eq c w0' m
    have eN : ∑ j ∈ range m, x (s + j) * (2 : ℤ) ^ ((lay c m).w * (lay c m).st 2 * j) = ∑ j ∈ range m, x (s + j) * ((2 : ℤ) ^ c.u) ^ j := Finset.sum_congr rfl fun j _ => by
      rw [(lay_st c m).2, ← pow_mul]; rfl
    rw [eN] at rg
    have nn : 0 ≤ ∑ j ∈ range m, x (s + j) * ((2 : ℤ) ^ c.u) ^ j + c.H m := by
      obtain ⟨cc, h1, h2, -⟩ := digits2 rg hD
      rw [h1, hH, rep_sum]; push_cast; rw [← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun i hi => ?_
      have b1 := (h2 i (Finset.mem_range.1 hi)).trans_lt hKm
      have b2 : ((cc i).natAbs : ℤ) < 2 ^ ((lay c m).w - 1) := by exact_mod_cast b1
      have b3 := Int.abs_eq_natAbs (cc i)
      have : 0 ≤ cc i + 2 ^ ((lay c m).w - 1) := by linarith [neg_abs_le (cc i)]
      have p : (0 : ℤ) ≤ (2 ^ (lay c m).w) ^ i := by positivity
      nlinarith
    refine ⟨(∑ j ∈ range m, x (s + j) * ((2 : ℤ) ^ c.u) ^ j + c.H m).toNat, Int.toNat_of_nonneg nn, ?_, fun y hy => ?_⟩
    · have := (row_read h0 rg hD hw hKm hH (Int.toNat_of_nonneg nn) (x := fun _ => 0) (fun _ => by simp)).2.1
      rw [lay_size] at this
      convert this using 2
      show c.w * c.Dx * m = c.w * (c.Dx * m); ring
    · obtain ⟨r1, -, r3⟩ := row_read h0 rg hD hw hKm hH (Int.toNat_of_nonneg nn) hy
      have ea : asN c m (∑ j ∈ range m, x (s + j) * ((2 : ℤ) ^ c.u) ^ j + c.H m).toNat = PK.asum (lay c m).w (lay c m).size (∑ j ∈ range m, x (s + j) * ((2 : ℤ) ^ c.u) ^ j) := by
        rw [lay_size]; exact asN_eq c w0' m _ (Int.toNat_of_nonneg nn)
      rw [ea]
      refine ⟨r1, fun i hi => ?_⟩
      have := r3 i hi (by simpa [lay] using hi)
      rw [(lay_st c m).2] at this
      have h1e : (c.h1 : ℝ) = 2 ^ ((lay c m).w - 1) := by show ((2 ^ (c.w - 1) : ℕ) : ℝ) = _; push_cast; rfl
      rw [h1e]; exact this
  obtain ⟨M1, a1, a2, a3⟩ := part c.n 0 n0 (by omega)
  obtain ⟨M2, b1, b2, b3⟩ := part (c.N - c.n) c.n (by omega) (by omega)
  simp only [zero_add] at a1 a3
  -- put together
  have hHs : (c.H c.N : ℤ) = c.H c.n + (2 : ℤ) ^ (c.u * c.n) * c.H (c.N - c.n) := by
    rw [H_eq c w0', H_eq c w0', H_eq c w0', rep_dv, rep_dv, rep_dv, show c.Dx * c.N = c.Dx * c.n + c.Dx * (c.N - c.n) by rw [← mul_add]; congr 1; omega, dv_split]
    push_cast
    have : c.w * (c.Dx * c.n) = c.u * c.n := by show _ = c.w * c.Dx * c.n; ring
    rw [this]
  have tot : ∑ j ∈ range c.N, x j * ((2 : ℤ) ^ c.u) ^ j + c.H c.N = ((M1 + 2 ^ (c.u * c.n) * M2 : ℕ) : ℤ) := by
    rw [hHs]; push_cast; rw [a1, b1]
    have : ∑ j ∈ range c.N, x j * ((2 : ℤ) ^ c.u) ^ j = ∑ j ∈ range c.n, x j * ((2 : ℤ) ^ c.u) ^ j + 2 ^ (c.u * c.n) * ∑ j ∈ range (c.N - c.n), x (c.n + j) * ((2 : ℤ) ^ c.u) ^ j := by
      conv_lhs => rw [show c.N = c.n + (c.N - c.n) by omega, Finset.sum_range_add]
      rw [Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [pow_add, ← pow_mul]; ring
    rw [this]; ring
  refine ⟨by rw [tot]; exact Int.natCast_nonneg _, fun R hR y hy => ?_⟩
  have hR' : R = M1 + 2 ^ (c.u * c.n) * M2 := by rw [tot] at hR; exact_mod_cast hR
  have W : c.Wn = 2 ^ (c.u * c.n) := rfl
  have m1 : R % c.Wn = M1 := by rw [hR', W, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a2]
  have m2 : R / c.Wn = M2 := by rw [hR', W, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a2, zero_add]
  rw [m1, m2]
  exact ⟨a3 y hy, b3 y hy⟩
end
end PU

#print axioms PU.part_ok
