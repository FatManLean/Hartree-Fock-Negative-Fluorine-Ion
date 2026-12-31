import S_N
open Finset MvPolynomial

/-! ### the test of a cell with the real size of the source fields -/
namespace PU
open PK
noncomputable section
/-- sum of the digits of one entry of the certificate -/
def sbd (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := ∑ a ∈ range (c.p + 1), ((d a (i * c.N + j) : ℤ) - 2 ^ c.b).natAbs

section
variable {n k : ℕ}

set_option maxHeartbeats 2000000 in
/-- the inequality for the true functions from dominance of the polynomial residual (the coordinate runs over `[-1,0]`) -/
theorem cell_core2 {c : UC} (hnN : c.n < c.N) (hn : c.n = n) (hN : c.N = n + k) (hka : c.ka ≤ k) (hld : 0 < c.ld) (hln : 0 < c.ln) (hh : 0 < c.h)
    {K er : ℕ → ℕ} {Ap Gp : ℕ → ℕ → Q} {d : ℕ → ℕ → ℕ} (hd : ∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1))
    (hsym : ∀ i < c.N, ∀ j < c.N, ∀ a < c.p + 1, d a (i * c.N + j) = d a (j * c.N + i))
    (hdom : ∀ y : Fin 4 → ℝ, (∀ i, |y i| ≤ 1) →
        (∀ r < c.n, (c.ld : ℝ) * er r + c.ld * ∑ j ∈ (range c.n).erase r, |evr y (Xp c d K Ap Gp r j)| + c.ln * ∑ j ∈ range (c.N - c.n), |evr y (Xp c d K Ap Gp r (c.n + j))| ≤ c.ld * evr y (Xp c d K Ap Gp r r)) ∧
        (∀ i < c.N - c.n, (c.ln : ℝ) * er (c.n + i) + c.ld * ∑ j ∈ range c.n, |evr y (Xp c d K Ap Gp (c.n + i) j)| + c.ln * ∑ j ∈ (range (c.N - c.n)).erase i, |evr y (Xp c d K Ap Gp (c.n + i) (c.n + j))| ≤
          c.ln * evr y (Xp c d K Ap Gp (c.n + i) (c.n + i))))
    {ρ : ℝ} (hρ : 0 < ρ) {A : ℝ → Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ} {G : ℝ → ℕ → Fin n ⊕ Fin k → ℝ} {Kr : Fin n → ℝ} (hKr : ∀ i : Fin n, Kr i = K i / 2 ^ c.e)
    (sA : ∀ r i j, A r i j = A r j i) {δA : ℕ → ℕ → ℝ} {δG : ℕ → ℕ → ℝ}
    (mA : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i j, |2 ^ (2 * c.s + c.e) * A (ρ * (1 + x / c.h)) i j - evr (yp x) (Ap (ix n i) (ix n j))| ≤ δA (ix n i) (ix n j))
    (mG : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ a < c.ka, ∀ j, |2 ^ (c.s + c.e) * G (ρ * (1 + x / c.h)) a j - evr (yp x) (Gp a (ix n j))| ≤ δG a (ix n j))
    (bud : ∀ i < c.N, ∑ j ∈ range c.N, (δA i j + (∑ a ∈ range c.ka, (sbd c d i (c.n + a) : ℝ) * δG a j + ∑ a ∈ range c.ka, (sbd c d (c.n + a) j : ℝ) * δG a i)) * (if j < c.n then (c.ld : ℝ) else c.ln) ≤ er i * (if i < c.n then (c.ld : ℝ) else c.ln)) :
    (∀ i < c.N, ∀ j < c.N, ∀ r, sR c d ρ i j r = sR c d ρ j i r) ∧
      ∀ r ∈ Set.Icc (ρ * (1 - 1 / c.h)) ρ, ∀ z, 0 ≤ HU.Xq r (A r) (fun i j => sR c d ρ (ix n i) (ix n j) r) (fun i j => dRr c d ρ (ix n i) (ix n j) r)
        (fun i j => Sum.elim (fun _ => 0) (fun a : Fin k => if (a : ℕ) < c.ka then G r a j else 0) i) (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim Kr fun _ => 0) z := by
  classical
  have sy : ∀ i < c.N, ∀ j < c.N, ∀ x, sE c d i j x = sE c d j i x := fun i hi j hj x => by
    unfold sE; congr 1; exact Finset.sum_congr rfl fun a ha => by rw [hsym i hi j hj a (Finset.mem_range.1 ha)]
  have sdy : ∀ i < c.N, ∀ j < c.N, ∀ x, dE c d i j x = dE c d j i x := fun i hi j hj x => by
    unfold dE; congr 1; exact Finset.sum_congr rfl fun a ha => by rw [hsym i hi j hj (a + 1) (by have := Finset.mem_range.1 ha; omega)]
  have ixN : ∀ i : Fin n ⊕ Fin k, ix n i < c.N := fun i => by
    rcases i with i | a
    · show (i : ℕ) < c.N; omega
    · show n + (a : ℕ) < c.N; omega
  refine ⟨fun i hi j hj r => sy i hi j hj _, fun r hr z => ?_⟩
  have hh' : (0 : ℝ) < c.h := by exact_mod_cast hh
  -- the local coordinate
  set x : ℝ := c.h * (r / ρ - 1) with hx
  have rx : r = ρ * (1 + x / c.h) := by rw [hx]; field_simp; ring
  have xm : x ∈ Set.Icc (-1 : ℝ) 0 := by
    have a1 : r / ρ ≤ 1 := by rw [div_le_iff₀ hρ, one_mul]; exact hr.2
    have a2 : 1 - 1 / c.h ≤ r / ρ := by rw [le_div_iff₀ hρ, mul_comm]; exact hr.1
    have e : (c.h : ℝ) * (-(1 / c.h)) = -1 := by field_simp
    have : (c.h : ℝ) * (-(1 / c.h)) ≤ c.h * (r / ρ - 1) := mul_le_mul_of_nonneg_left (by linarith) hh'.le
    exact ⟨by rw [hx]; linarith, by rw [hx]; exact mul_nonpos_of_nonneg_of_nonpos hh'.le (by linarith)⟩
  have x1 : |x| ≤ 1 := abs_le.2 ⟨xm.1, xm.2.trans zero_le_one⟩
  obtain ⟨D1, D2⟩ := hdom (yp x) (yp_le x1)
  set Gm : Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ := fun i j => Sum.elim (fun _ => 0) (fun a : Fin k => if (a : ℕ) < c.ka then G r a j else 0) i with hGm
  set Sm : Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ := fun i j => sR c d ρ (ix n i) (ix n j) r with hSm
  have sS : ∀ i j, Sm i j = Sm j i := fun i j => sy _ (ixN i) _ (ixN j) _
  rw [HU.Xq_eq sS]
  -- weights
  let w : Fin n ⊕ Fin k → ℝ := fun i => if ix n i < c.n then (c.ld : ℝ) else c.ln
  have w0 : ∀ i, 0 < w i := fun i => by
    show 0 < (if ix n i < c.n then (c.ld : ℝ) else c.ln); split_ifs
    · exact_mod_cast hld
    · exact_mod_cast hln
  -- values of the certificate are bounded
  have pb : (0 : ℝ) < 2 ^ c.s := by positivity
  have sb : ∀ i < c.N, ∀ j < c.N, |2 ^ c.s * sE c d i j x| ≤ (sbd c d i j : ℝ) := fun i hi j hj => by
    unfold sE; rw [mul_div_cancel₀ _ pb.ne']
    calc _ ≤ ∑ a ∈ range (c.p + 1), |((d a (i * c.N + j) : ℝ) - 2 ^ c.b) * x ^ a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range (c.p + 1), ((((d a (i * c.N + j) : ℤ) - 2 ^ c.b).natAbs : ℕ) : ℝ) := Finset.sum_le_sum fun a ha => by
          rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]; push_cast
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) x1)
      _ = _ := by unfold sbd; push_cast; rfl
  -- each entry
  set T : ℝ := 2 ^ (2 * c.s + c.e) with hT
  have T0 : 0 < T := by positivity
  let E : ℕ → ℕ → ℝ := fun i j => δA i j + (∑ a ∈ range c.ka, (sbd c d i (c.n + a) : ℝ) * δG a j + ∑ a ∈ range c.ka, (sbd c d (c.n + a) j : ℝ) * δG a i)
  have sumk : ∀ F : ℕ → ℝ, ∑ q : Fin n ⊕ Fin k, Sum.elim (fun _ => 0) (fun a : Fin k => if (a : ℕ) < c.ka then F a else 0) q = ∑ a ∈ range c.ka, F a := fun F => by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun a => if a < c.ka then F a else 0) k, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have ent : ∀ i j, |T * HU.Xm r (A r) Sm (fun i j => dRr c d ρ (ix n i) (ix n j) r) Gm (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim Kr fun _ => 0) i j - evr (yp x) (Xp c d K Ap Gp (ix n i) (ix n j))| ≤ E (ix n i) (ix n j) := fun i j => by
    obtain ⟨g1, g2⟩ := evr_S c d (ix n i) (ix n j) x
    have eT : T = 2 ^ c.s * 2 ^ c.s * 2 ^ c.e := by rw [hT, ← pow_add, ← pow_add]; congr 1; ring
    -- the parts
    have q1 : ∑ q, Sm i q * Gm q j = ∑ a ∈ range c.ka, sE c d (ix n i) (c.n + a) x * G r a j := by
      rw [← sumk fun a => sE c d (ix n i) (c.n + a) x * G r a j]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases q with q | q
      · simp [hGm]
      · simp only [hGm, hSm, Sum.elim_inr, sR, ix]; split_ifs
        · rw [hn]
        · rw [mul_zero]
    have q2 : ∑ q, Gm q i * Sm q j = ∑ a ∈ range c.ka, G r a i * sE c d (c.n + a) (ix n j) x := by
      rw [← sumk fun a => G r a i * sE c d (c.n + a) (ix n j) x]
      refine Finset.sum_congr rfl fun q _ => ?_
      rcases q with q | q
      · simp [hGm]
      · simp only [hGm, hSm, Sum.elim_inr, sR, ix]; split_ifs
        · rw [hn]
        · rw [zero_mul]
    have q3 : ∑ q, Sm i q * ((Sum.elim Kr fun _ => 0 : Fin n ⊕ Fin k → ℝ) q * Sm q j) = ∑ q ∈ range c.n, sE c d (ix n i) q x * (K q / 2 ^ c.e * sE c d q (ix n j) x) := by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hn, ← Fin.sum_univ_eq_sum_range (fun q => sE c d (ix n i) q x * (K q / 2 ^ c.e * sE c d q (ix n j) x)) n]
      exact Finset.sum_congr rfl fun q _ => by rw [hKr q]; rfl
    have rd : r * dRr c d ρ (ix n i) (ix n j) r = (c.h + x) * dE c d (ix n i) (ix n j) x := by
      unfold dRr; rw [← hx, hx]; field_simp; ring
    have dl : ((dl1 c (ix n i) (ix n j) : ℤ) : ℝ) = (Sum.elim (fun _ => 1) fun _ => 0 : Fin n ⊕ Fin k → ℝ) i + (Sum.elim (fun _ => 1) fun _ => 0 : Fin n ⊕ Fin k → ℝ) j - 1 := by
      have f : ∀ q : Fin n ⊕ Fin k, ((if ix n q < c.n then 1 else 0 : ℤ) : ℝ) = (Sum.elim (fun _ => 1) fun _ => 0 : Fin n ⊕ Fin k → ℝ) q := fun q => by
        rcases q with q | q
        · have : ix (k := k) n (Sum.inl q) < c.n := by show (q : ℕ) < c.n; omega
          rw [if_pos this]; simp
        · have : ¬ ix (k := k) n (Sum.inr q) < c.n := by show ¬ n + (q : ℕ) < c.n; omega
          rw [if_neg this]; simp
      unfold dl1; push_cast; rw [← f i, ← f j]; push_cast; ring
    have e1 : evr (yp x) (Xp c d K Ap Gp (ix n i) (ix n j)) = evr (yp x) (Ap (ix n i) (ix n j)) + T * ((c.h + x) * dE c d (ix n i) (ix n j) x + (dl1 c (ix n i) (ix n j) : ℤ) * sE c d (ix n i) (ix n j) x) -
        T * ∑ q ∈ range c.n, sE c d (ix n i) q x * (K q / 2 ^ c.e * sE c d q (ix n j) x) +
        ∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * evr (yp x) (Gp a (ix n j)) + ∑ a ∈ range c.ka, evr (yp x) (Gp a (ix n i)) * (2 ^ c.s * sE c d (c.n + a) (ix n j) x) := by
      unfold Xp
      simp only [map_add, map_mul, map_sum, evr_C, evr_X, g1, g2]
      have y1 : yp x 1 = x := by simp [yp]
      rw [y1]
      have s1 : ∑ q ∈ range c.n, evr (yp x) (Sp c d (ix n i) q) * (((-(K q : ℤ) : ℤ) : ℝ) * evr (yp x) (Sp c d q (ix n j))) = -(T * ∑ q ∈ range c.n, sE c d (ix n i) q x * (K q / 2 ^ c.e * sE c d q (ix n j) x)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [(evr_S c d (ix n i) q x).1, (evr_S c d q (ix n j) x).1, eT]
        have : (2 : ℝ) ^ c.e ≠ 0 := by positivity
        push_cast; field_simp
      have s2 : ∑ a ∈ range c.ka, evr (yp x) (Sp c d (ix n i) (c.n + a)) * evr (yp x) (Gp a (ix n j)) = ∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * evr (yp x) (Gp a (ix n j)) :=
        Finset.sum_congr rfl fun a _ => by rw [(evr_S c d (ix n i) (c.n + a) x).1]
      have s3 : ∑ a ∈ range c.ka, evr (yp x) (Gp a (ix n i)) * evr (yp x) (Sp c d (c.n + a) (ix n j)) = ∑ a ∈ range c.ka, evr (yp x) (Gp a (ix n i)) * (2 ^ c.s * sE c d (c.n + a) (ix n j) x) :=
        Finset.sum_congr rfl fun a _ => by rw [(evr_S c d (c.n + a) (ix n j) x).1]
      rw [s1, s2, s3, eT]; push_cast; rw [pow_add]; ring
    have e2 : T * HU.Xm r (A r) Sm (fun i j => dRr c d ρ (ix n i) (ix n j) r) Gm (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim Kr fun _ => 0) i j - evr (yp x) (Xp c d K Ap Gp (ix n i) (ix n j)) =
        (T * A r i j - evr (yp x) (Ap (ix n i) (ix n j))) + ∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * (2 ^ (c.s + c.e) * G r a j - evr (yp x) (Gp a (ix n j))) +
          ∑ a ∈ range c.ka, (2 ^ (c.s + c.e) * G r a i - evr (yp x) (Gp a (ix n i))) * (2 ^ c.s * sE c d (c.n + a) (ix n j) x) := by
      unfold HU.Xm
      rw [q1, q2, q3, rd, ← dl, e1]
      have t1 : T * ∑ a ∈ range c.ka, sE c d (ix n i) (c.n + a) x * G r a j = ∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * (2 ^ (c.s + c.e) * G r a j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [eT, pow_add]; ring
      have t2 : T * ∑ a ∈ range c.ka, G r a i * sE c d (c.n + a) (ix n j) x = ∑ a ∈ range c.ka, 2 ^ (c.s + c.e) * G r a i * (2 ^ c.s * sE c d (c.n + a) (ix n j) x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [eT, pow_add]; ring
      have u1 : ∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * (2 ^ (c.s + c.e) * G r a j - evr (yp x) (Gp a (ix n j))) = ∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * (2 ^ (c.s + c.e) * G r a j) - ∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * evr (yp x) (Gp a (ix n j)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
      have u2 : ∑ a ∈ range c.ka, (2 ^ (c.s + c.e) * G r a i - evr (yp x) (Gp a (ix n i))) * (2 ^ c.s * sE c d (c.n + a) (ix n j) x) = ∑ a ∈ range c.ka, 2 ^ (c.s + c.e) * G r a i * (2 ^ c.s * sE c d (c.n + a) (ix n j) x) - ∑ a ∈ range c.ka, evr (yp x) (Gp a (ix n i)) * (2 ^ c.s * sE c d (c.n + a) (ix n j) x) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [u1, u2, ← t1, ← t2]
      have : Sm i j = sE c d (ix n i) (ix n j) x := rfl
      rw [this]; ring
    rw [e2]
    have cN : ∀ a ∈ range c.ka, c.n + a < c.N := fun a ha => by have := Finset.mem_range.1 ha; omega
    have a0 : |T * A r i j - evr (yp x) (Ap (ix n i) (ix n j))| ≤ δA (ix n i) (ix n j) := by have := mA x xm i j; rwa [← rx] at this
    have g' : ∀ a ∈ range c.ka, ∀ j, |2 ^ (c.s + c.e) * G r a j - evr (yp x) (Gp a (ix n j))| ≤ δG a (ix n j) := fun a ha j => by have := mG x xm a (Finset.mem_range.1 ha) j; rwa [← rx] at this
    have a1 : |∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * (2 ^ (c.s + c.e) * G r a j - evr (yp x) (Gp a (ix n j)))| ≤ ∑ a ∈ range c.ka, (sbd c d (ix n i) (c.n + a) : ℝ) * δG a (ix n j) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => by
        rw [abs_mul]; exact mul_le_mul (sb _ (ixN i) _ (cN a ha)) (g' a ha j) (abs_nonneg _) (Nat.cast_nonneg _))
    have a2 : |∑ a ∈ range c.ka, (2 ^ (c.s + c.e) * G r a i - evr (yp x) (Gp a (ix n i))) * (2 ^ c.s * sE c d (c.n + a) (ix n j) x)| ≤ ∑ a ∈ range c.ka, (sbd c d (c.n + a) (ix n j) : ℝ) * δG a (ix n i) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => by
        rw [abs_mul, mul_comm]; exact mul_le_mul (sb _ (cN a ha) _ (ixN j)) (g' a ha i) (abs_nonneg _) (Nat.cast_nonneg _))
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a0 a1)) a2)
      _ = _ := by show _ = δA (ix n i) (ix n j) + (∑ a ∈ range c.ka, (sbd c d (ix n i) (c.n + a) : ℝ) * δG a (ix n j) + ∑ a ∈ range c.ka, (sbd c d (c.n + a) (ix n j) : ℝ) * δG a (ix n i)); ring
  -- sums over the states
  have sumN : ∀ F : ℕ → ℝ, ∑ q : Fin n ⊕ Fin k, F (ix n q) = ∑ j ∈ range c.N, F j := fun F => by
    rw [Fintype.sum_sum_type, hN, Finset.sum_range_add]
    simp only [ix, Sum.elim_inl, Sum.elim_inr]
    rw [Fin.sum_univ_eq_sum_range (fun q => F q) n, Fin.sum_univ_eq_sum_range (fun q => F (n + q)) k]
  set M := HU.Xm r (A r) Sm (fun i j => dRr c d ρ (ix n i) (ix n j) r) Gm (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim Kr fun _ => 0) with hM
  have ixi : Function.Injective (ix (k := k) n) := fun a b h => by
    rcases a with a | a <;> rcases b with b | b <;> simp only [ix, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (Fin.ext h)
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))
  refine HU.dom (d := w) w0 (fun i j => ?_) (fun i => ?_) z
  · -- symmetry
    simp only [hM, HU.Xm]
    have t1 : ∑ q, Sm i q * Gm q j + ∑ q, Gm q i * Sm q j = ∑ q, Sm j q * Gm q i + ∑ q, Gm q j * Sm q i := by
      rw [add_comm]; congr 1
      · exact Finset.sum_congr rfl fun q _ => by rw [sS q j]; ring
      · exact Finset.sum_congr rfl fun q _ => by rw [sS i q]; ring
    have t2 : ∑ q, Sm i q * ((Sum.elim Kr fun _ => 0 : Fin n ⊕ Fin k → ℝ) q * Sm q j) = ∑ q, Sm j q * ((Sum.elim Kr fun _ => 0 : Fin n ⊕ Fin k → ℝ) q * Sm q i) :=
      Finset.sum_congr rfl fun q _ => by rw [sS i q, sS q j]; ring
    have t3 : dRr c d ρ (ix n i) (ix n j) r = dRr c d ρ (ix n j) (ix n i) r := by unfold dRr; rw [sdy _ (ixN i) _ (ixN j)]
    rw [sA r i j, sS i j, t3, t2]
    linarith
  · -- dominance
    have row : ∑ j ∈ univ.erase i, |evr (yp x) (Xp c d K Ap Gp (ix n i) (ix n j))| * w j + er (ix n i) * w i ≤ evr (yp x) (Xp c d K Ap Gp (ix n i) (ix n i)) * w i := by
      have full : ∑ j ∈ univ.erase i, |evr (yp x) (Xp c d K Ap Gp (ix n i) (ix n j))| * w j = ∑ j ∈ (range c.N).erase (ix n i), |evr (yp x) (Xp c d K Ap Gp (ix n i) j)| * (if j < c.n then (c.ld : ℝ) else c.ln) := by
        have h1 := sumN fun j => |evr (yp x) (Xp c d K Ap Gp (ix n i) j)| * (if j < c.n then (c.ld : ℝ) else c.ln)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (range c.N) _ (Finset.mem_range.2 (ixN i))] at h1
        exact add_left_cancel h1
      rw [full]
      by_cases hi : ix n i < c.n
      · have wi : w i = c.ld := if_pos hi
        rw [sp1 (fun j => |evr (yp x) (Xp c d K Ap Gp (ix n i) j)|) c.ld c.ln hi (by omega), wi]
        exact lin1 (D1 (ix n i) hi)
      · have wi : w i = c.ln := if_neg hi
        obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
        have hq' : q < c.N - c.n := by have := ixN i; omega
        rw [wi, hq, sp2 (fun j => |evr (yp x) (Xp c d K Ap Gp (c.n + q) j)|) c.ld c.ln hq']
        exact lin1 (D2 q hq')
    have bd := bud (ix n i) (ixN i)
    have bd' : ∑ j : Fin n ⊕ Fin k, E (ix n i) (ix n j) * w j ≤ er (ix n i) * w i := by rw [sumN fun j => E (ix n i) j * (if j < c.n then (c.ld : ℝ) else c.ln)]; exact bd
    exact row_err (fun j => M i j) (fun j => evr (yp x) (Xp c d K Ap Gp (ix n i) (ix n j))) (fun j => E (ix n i) (ix n j)) w i T0 w0 (ent i) bd' row

end
section
variable {c : UC}

/-- **meaning of the test**: on the cell the matrix inequality holds for the true functions -/
theorem cell_go2 {q q0 KA KG KT kb dA dG dT : ℕ} (hf : FitQ c q KA KG KT kb dA dG dT) {n : ℕ} (hn : c.n = n) {K V As er Gb : ℕ → ℕ} {gq : ℕ → ℕ → ℕ} {C2 cg : ℕ} (hK : ∀ k < c.n, K k ≤ kb)
    {an gn : ℕ → ℕ → ℤ} {fA fG : ℕ → ℕ → ℝ → ℝ} {δA δG : ℕ → ℕ → ℕ}
    (hA : ∀ i < c.N, ∀ j < c.N, Mo c.w (dA + 1) (2 * c.s + c.e) (fA i j) (an i j) KA (δA i j)) (hG : ∀ a < q, ∀ j < c.N, Mo c.w (dG + 1) (c.s + c.e) (fG a j) (gn a j) KG (δG a j))
    (hAs : ∀ r < c.N, (As r : ℤ) = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j + c.AB)
    (hGb : ∀ a < q, (Gb a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + C2)
    (hgq : ∀ i < q0, ∀ a < q, (gq i a : ℤ) = gn a i + cg) (hg0 : ∀ i, q0 ≤ i → ∀ a < q, gn a i = 0)
    (ck : ucv c C2 cg q (lst c.n K) (lst c.N V) (lst q Gb) (lst c.N fun i => if i < q0 then lst q (gq i) else []) (lst c.N As) (lst c.N er) = true)
    {ρ : ℝ} (hρ : 0 < ρ) {A : ℝ → Fin n ⊕ Fin q → Fin n ⊕ Fin q → ℝ} {G : ℝ → ℕ → Fin n ⊕ Fin q → ℝ} {Kr : Fin n → ℝ} (hKr : ∀ i : Fin n, Kr i = K i / 2 ^ c.e)
    (sA : ∀ r i j, A r i j = A r j i)
    (mA : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i j, A (ρ * (1 + x / c.h)) i j = fA (ix n i) (ix n j) x) (mG : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ a < q, ∀ j, G (ρ * (1 + x / c.h)) a j = fG a (ix n j) x)
    (bud : ∀ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) → (∀ r < c.N, V r = dv c.u (vb c d r) c.N) → (∀ i < c.N, ∀ j < c.N, ∀ a < c.p + 1, d a (i * c.N + j) = d a (j * c.N + i)) → ∀ i < c.N, ∑ j ∈ range c.N, (δA i j + (∑ a ∈ range q, sbd c d i (c.n + a) * δG a j + ∑ a ∈ range q, sbd c d (c.n + a) j * δG a i)) * (if j < c.n then c.ld else c.ln) ≤ er i * (if i < c.n then c.ld else c.ln)) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) ∧ (∀ r < c.N, V r = dv c.u (vb c d r) c.N) ∧ (∀ i < c.N, ∀ j < c.N, ∀ r, sR c d ρ i j r = sR c d ρ j i r) ∧
      ∀ r ∈ Set.Icc (ρ * (1 - 1 / c.h)) ρ, ∀ z, 0 ≤ HU.Xq r (A r) (fun i j => sR c d ρ (ix n i) (ix n j) r) (fun i j => dRr c d ρ (ix n i) (ix n j) r)
        (fun i j => Sum.elim (fun _ => 0) (fun a : Fin q => G r a j) i) (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim Kr fun _ => 0) z := by
  have f := hf.fit
  have hN := hf.N
  have hq := hf.q0
  have hDx := f.Dx
  obtain ⟨t1, ck⟩ := and_t ck
  obtain ⟨d, hd, hV⟩ := mkr_ok (w0 f) (by omega) f.b.le (by omega) t1
  obtain ⟨t2, ck⟩ := and_t ck
  rw [lst_congr hV] at t2
  obtain ⟨A', eA, hA'⟩ := acp_ok f hq hf.q39 hN hf.qs hd hAs hGb hgq hg0 t2
  have ck' : ukc c (lst c.n K) (lst c.N V) (drL c (lst c.N V)) [] (mp (fun _ => 0) (lst c.N V)) (lst c.N A') (lst c.N er) (dq0 c) = true := by
    rw [← eA, ← lst_congr hV]; exact ck
  choose Ap a1 a2 using fun (i : Fin c.N) (j : Fin c.N) => (hA i i.2 j j.2).good
  choose Gp g1 g2 using fun (a : Fin q) (j : Fin c.N) => (hG a a.2 j j.2).good
  let Aq : ℕ → ℕ → Q := fun i j => if h : i < c.N ∧ j < c.N then Ap ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  let Gqq : ℕ → ℕ → Q := fun a j => if h : a < q ∧ j < c.N then Gp ⟨a, h.1⟩ ⟨j, h.2⟩ else 0
  have eAq : ∀ i (hi : i < c.N) j (hj : j < c.N), Aq i j = Ap ⟨i, hi⟩ ⟨j, hj⟩ := fun i hi j hj => dif_pos ⟨hi, hj⟩
  have eGq : ∀ i (hi : i < q) j (hj : j < c.N), Gqq i j = Gp ⟨i, hi⟩ ⟨j, hj⟩ := fun i hi j hj => dif_pos ⟨hi, hj⟩
  have hAc : ∀ i < c.N, ∀ j < c.N, ∀ m, Good (lay c m) (Acp c d q Aq Gqq i j) (acp c d q an gn i j) (dg dT) KT := fun i hi j hj m =>
    (Acp_good hd (by omega) hf.dA hf.dG (KA := KA) (KG := KG) (fun i hi j hj m => by rw [eAq i hi j hj]; exact a1 _ _ c m rfl) (fun a ha j hj m => by rw [eGq a ha j hj]; exact g1 _ _ c m rfl) hi hj m).mono (fun _ => le_rfl) hf.KT
  obtain ⟨sy, dom⟩ := ucw_sound f hf.ka hf.p hK hAc (Z := fun _ _ => 0) hA' hd hV ck'
  have ixN : ∀ i : Fin n ⊕ Fin q, ix n i < c.N := fun i => by
    rcases i with i | a
    · show (i : ℕ) < c.N; omega
    · show n + (a : ℕ) < c.N; omega
  have := cell_core2 (c := wka c q) (n := n) (k := q) (K := K) (er := er) (Ap := Aq) (Gp := Gqq) (d := d) (show c.n < c.N by omega) hn (show c.N = n + q by omega) le_rfl hf.ld hf.ln hf.h hd sy
    (fun y hy => by have h := dom y hy; simp only [Xp_wka hf.ka] at h; exact h) hρ (A := A) (G := G) (Kr := Kr) hKr sA (δA := fun i j => δA i j) (δG := fun i j => δG i j)
    (fun x hx i j => by
      have e := a2 ⟨ix n i, ixN i⟩ ⟨ix n j, ixN j⟩ x (abs_le.2 ⟨hx.1, hx.2.trans zero_le_one⟩)
      rw [show A (ρ * (1 + x / (wka c q).h)) i j = _ from mA x hx i j, eAq _ (ixN i) _ (ixN j)]; exact e)
    (fun x hx a ha j => by
      have e := g2 ⟨a, ha⟩ ⟨ix n j, ixN j⟩ x (abs_le.2 ⟨hx.1, hx.2.trans zero_le_one⟩)
      rw [show G (ρ * (1 + x / (wka c q).h)) a j = _ from mG x hx a ha j, eGq a ha _ (ixN j)]; exact e)
    (fun i hi => by
      have := bud d hd hV sy i hi
      have h2 : ((∑ j ∈ range c.N, (δA i j + (∑ a ∈ range q, sbd c d i (c.n + a) * δG a j + ∑ a ∈ range q, sbd c d (c.n + a) j * δG a i)) * (if j < c.n then c.ld else c.ln) : ℕ) : ℝ) ≤ ((er i * (if i < c.n then c.ld else c.ln) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2
      exact h2)
  refine ⟨d, hd, hV, this.1, fun r hr z => ?_⟩
  have h := this.2 r hr z
  have eG : (fun i j => Sum.elim (fun _ => (0 : ℝ)) (fun a : Fin q => if (a : ℕ) < (wka c q).ka then G r a j else 0) i : Fin n ⊕ Fin q → Fin n ⊕ Fin q → ℝ) = fun i j => Sum.elim (fun _ => 0) (fun a : Fin q => G r a j) i := by
    funext i j; rcases i with i | a
    · rfl
    · exact if_pos a.2
  rw [eG] at h
  exact h
end
end
end PU
#print axioms PU.cell_core2
#print axioms PU.cell_go2
