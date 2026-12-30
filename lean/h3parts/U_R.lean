import U_K
import U_A
open Finset MvPolynomial

/-! ### from the kernel test to the inequality for the true functions on the cell -/
namespace PU
open PK
noncomputable section

/-- local coordinate of the cell as a point of the unit box -/
def yp (x : ℝ) : Fin 4 → ℝ := Function.update (fun _ => 0) 1 x
lemma yp_le {x : ℝ} (hx : |x| ≤ 1) : ∀ i, |yp x i| ≤ 1 := fun i => by
  unfold yp; by_cases h : i = 1
  · subst h; simpa using hx
  · rw [Function.update_of_ne h]; simp

/-- entries of the certificate as functions of the local coordinate -/
def sE (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) (x : ℝ) : ℝ := (∑ a ∈ range (c.p + 1), ((d a (i * c.N + j) : ℝ) - 2 ^ c.b) * x ^ a) / 2 ^ c.s
def dE (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) (x : ℝ) : ℝ := (∑ a ∈ range c.p, ((a : ℝ) + 1) * ((d (a + 1) (i * c.N + j) : ℝ) - 2 ^ c.b) * x ^ a) / 2 ^ c.s

lemma evr_C (y : Fin 4 → ℝ) (z : ℤ) : evr y (C z) = z := by rw [evr, coe_eval₂Hom, eval₂_C]; simp
lemma evr_X (y : Fin 4 → ℝ) (i : Fin 4) : evr y (X i) = y i := by rw [evr, coe_eval₂Hom, eval₂_X]

lemma evr_S (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) (x : ℝ) : evr (yp x) (Sp c d i j) = 2 ^ c.s * sE c d i j x ∧ evr (yp x) (dSp c d i j) = 2 ^ c.s * dE c d i j x := by
  have p : (2 : ℝ) ^ c.s ≠ 0 := by positivity
  obtain ⟨h1, h2⟩ := ent_deriv c.p (fun a => C ((d a (i * c.N + j) : ℤ) - 2 ^ c.b)) (fun _ => (0 : ℝ)) (fun a t => by rw [evr_C, evr_C]) x
  constructor
  · unfold sE; rw [mul_div_cancel₀ _ p]
    refine h1.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [evr_C]; push_cast; ring
  · unfold dE; rw [mul_div_cancel₀ _ p]
    refine h2.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [evr_C]; push_cast; ring

lemma sE_deriv (c : UC) (d : ℕ → ℕ → ℕ) (i j : ℕ) (x : ℝ) : HasDerivAt (sE c d i j) (dE c d i j x) x := by
  unfold sE dE
  refine HasDerivAt.div_const ?_ _
  have h : HasDerivAt (fun x : ℝ => ∑ a ∈ range (c.p + 1), ((d a (i * c.N + j) : ℝ) - 2 ^ c.b) * x ^ a) (∑ a ∈ range (c.p + 1), ((d a (i * c.N + j) : ℝ) - 2 ^ c.b) * (a * x ^ (a - 1))) x :=
    HasDerivAt.fun_sum fun a _ => (hasDerivAt_pow a x).const_mul _
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun a _ => by push_cast; ring

/-- the same as functions of the radius `r = ρ (1 + x/h)` -/
def sR (c : UC) (d : ℕ → ℕ → ℕ) (ρ : ℝ) (i j : ℕ) (r : ℝ) : ℝ := sE c d i j (c.h * (r / ρ - 1))
def dRr (c : UC) (d : ℕ → ℕ → ℕ) (ρ : ℝ) (i j : ℕ) (r : ℝ) : ℝ := dE c d i j (c.h * (r / ρ - 1)) * (c.h / ρ)

lemma sR_deriv (c : UC) (d : ℕ → ℕ → ℕ) (ρ : ℝ) (i j : ℕ) (r : ℝ) : HasDerivAt (sR c d ρ i j) (dRr c d ρ i j r) r := by
  have h1 : HasDerivAt (fun r : ℝ => (c.h : ℝ) * (r / ρ - 1)) (c.h / ρ) r := by
    have := (((hasDerivAt_id r).div_const ρ).sub_const 1).const_mul (c.h : ℝ)
    refine this.congr_deriv ?_; ring
  exact (sE_deriv c d i j _).comp r h1

variable {n k : ℕ}
/-- numbering of the states -/
def ix (n : ℕ) : Fin n ⊕ Fin k → ℕ := Sum.elim (fun i => i) fun a => n + a

/-- a weighted row sum without the diagonal, state row -/
lemma sp1 (f : ℕ → ℝ) (a b : ℝ) {n N i : ℕ} (hi : i < n) (hn : n ≤ N) :
    ∑ j ∈ (range N).erase i, f j * (if j < n then a else b) = a * ∑ j ∈ (range n).erase i, f j + b * ∑ j ∈ range (N - n), f (n + j) := by
  have h2 := Finset.sum_range_add (fun j => f j * (if j < n then a else b)) n (N - n)
  rw [show n + (N - n) = N by omega, ← Finset.add_sum_erase (range N) _ (Finset.mem_range.2 (hi.trans_le hn)), ← Finset.add_sum_erase (range n) _ (Finset.mem_range.2 hi), add_assoc] at h2
  have h3 := add_left_cancel h2
  rw [h3, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))]; ring
  · exact Finset.sum_congr rfl fun j _ => by rw [if_neg (by omega)]; ring

/-- the same for a row of a constant -/
lemma sp2 (f : ℕ → ℝ) (a b : ℝ) {n N q : ℕ} (hq : q < N - n) :
    ∑ j ∈ (range N).erase (n + q), f j * (if j < n then a else b) = a * ∑ j ∈ range n, f j + b * ∑ j ∈ (range (N - n)).erase q, f (n + j) := by
  have h2 := Finset.sum_range_add (fun j => f j * (if j < n then a else b)) n (N - n)
  rw [show n + (N - n) = N by omega, ← Finset.add_sum_erase (range N) _ (Finset.mem_range.2 (show n + q < N by omega)), ← Finset.add_sum_erase (range (N - n)) _ (Finset.mem_range.2 hq), add_left_comm] at h2
  have h3 := add_left_cancel h2
  rw [h3, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]; ring
  · exact Finset.sum_congr rfl fun j _ => by rw [if_neg (by omega)]; ring

/-- dominance of a row survives the model errors -/
lemma row_err {ι : Type*} [Fintype ι] [DecidableEq ι] (M X E w : ι → ℝ) (i : ι) {T e : ℝ} (hT : 0 < T) (w0 : ∀ j, 0 < w j)
    (h : ∀ j, |T * M j - X j| ≤ E j) (hE : ∑ j, E j * w j ≤ e * w i) (hr : ∑ j ∈ univ.erase i, |X j| * w j + e * w i ≤ X i * w i) :
    ∑ j ∈ univ.erase i, |M j| * w j ≤ M i * w i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hE
  refine le_of_mul_le_mul_left ?_ hT
  have l1 : T * ∑ j ∈ univ.erase i, |M j| * w j ≤ ∑ j ∈ univ.erase i, |X j| * w j + ∑ j ∈ univ.erase i, E j * w j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := h j
    have h2 : T * |M j| ≤ |X j| + E j := by
      have : T * |M j| = |T * M j| := by rw [abs_mul, abs_of_pos hT]
      rw [this]
      have h3 := abs_sub_abs_le_abs_sub (T * M j) (X j)
      linarith
    calc T * (|M j| * w j) = T * |M j| * w j := by ring
      _ ≤ (|X j| + E j) * w j := mul_le_mul_of_nonneg_right h2 (w0 j).le
      _ = _ := by ring
  have l2 : X i * w i - E i * w i ≤ T * (M i * w i) := by
    have h1 := (abs_le.1 (h i)).1
    calc _ = (X i - E i) * w i := by ring
      _ ≤ (T * M i) * w i := mul_le_mul_of_nonneg_right (by linarith) (w0 i).le
      _ = _ := by ring
  linarith

lemma lin1 {d e a b x : ℝ} (h : d * e + a + b ≤ d * x) : a + b + e * d ≤ x * d := by nlinarith

set_option maxHeartbeats 2000000 in
/-- **cell theorem**: if the test passes and the models are close enough, the residual of the true functions is nonnegative on the cell -/
theorem cell_ok {c : UC} {KA KG kb dA dG : ℕ} (hf : Fit c KA KG kb dA dG) (hn : c.n = n) (hN : c.N = n + k) (hka : c.ka ≤ k) (hld : 0 < c.ld) (hln : 0 < c.ln) (hh : 0 < c.h)
    {K S Gsn gtn As er : ℕ → ℕ} (hK : ∀ k < c.n, K k ≤ kb) {Ap Gp : ℕ → ℕ → Q} {an gn : ℕ → ℕ → ℤ}
    (hA : ∀ i < c.N, ∀ j < c.N, ∀ m, Good (lay c m) (Ap i j) (an i j) (dg dA) KA) (hG : ∀ a < c.ka, ∀ j < c.N, ∀ m, Good (lay c m) (Gp a j) (gn a j) (dg dG) KG)
    (hAs : ∀ r < c.N, (As r : ℤ) = ∑ j ∈ range c.N, an r j * ((2 : ℤ) ^ c.u) ^ j + c.AB) (hGs : ∀ a < c.ka, (Gsn a : ℤ) = ∑ j ∈ range c.N, gn a j * ((2 : ℤ) ^ c.u) ^ j + c.C)
    {gd : ℕ → ℕ → ℕ} (hgd : ∀ r < c.N, ∀ a < c.ka, gd r a ≤ 2 ^ (c.b + 1) * c.e1 ∧ (gd r a : ℤ) = gn a r + c.bb) (hgt : ∀ r < c.N, gtn r = dv c.u (gd r) c.ka)
    (ck : uck c (lst c.n K) (lst (c.p + 1) S) (lst c.ka Gsn) (lst c.N gtn) (lst c.N As) (lst c.N er) = true)
    {ρ : ℝ} (hρ : 0 < ρ) {A : ℝ → Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ} {G : ℝ → ℕ → Fin n ⊕ Fin k → ℝ} {Kr : Fin n → ℝ} (hKr : ∀ i : Fin n, Kr i = K i / 2 ^ c.e)
    (sA : ∀ r i j, A r i j = A r j i) {δA : ℕ → ℕ → ℝ} {δG : ℕ → ℕ → ℝ}
    (mA : ∀ x : ℝ, |x| ≤ 1 → ∀ i j, |2 ^ (2 * c.s + c.e) * A (ρ * (1 + x / c.h)) i j - evr (yp x) (Ap (ix n i) (ix n j))| ≤ δA (ix n i) (ix n j))
    (mG : ∀ x : ℝ, |x| ≤ 1 → ∀ a < c.ka, ∀ j, |2 ^ (c.s + c.e) * G (ρ * (1 + x / c.h)) a j - evr (yp x) (Gp a (ix n j))| ≤ δG a (ix n j))
    (bud : ∀ i < c.N, ∑ j ∈ range c.N, (δA i j + (c.p + 1) * 2 ^ c.b * (∑ a ∈ range c.ka, δG a j + ∑ a ∈ range c.ka, δG a i)) * (if j < c.n then (c.ld : ℝ) else c.ln) ≤ er i * (if i < c.n then (c.ld : ℝ) else c.ln)) :
    ∃ d : ℕ → ℕ → ℕ, (∀ a < c.p + 1, ∀ j < c.N * c.N, d a j < 2 ^ (c.b + 1)) ∧ (∀ a < c.p + 1, S a = dv c.u (d a) (c.N * c.N)) ∧ (∀ i < c.N, ∀ j < c.N, ∀ r, sR c d ρ i j r = sR c d ρ j i r) ∧
      ∀ r ∈ Set.Icc (ρ * (1 - 1 / c.h)) (ρ * (1 + 1 / c.h)), ∀ z, 0 ≤ HU.Xq r (A r) (fun i j => sR c d ρ (ix n i) (ix n j) r) (fun i j => dRr c d ρ (ix n i) (ix n j) r)
        (fun i j => Sum.elim (fun _ => 0) (fun a : Fin k => if (a : ℕ) < c.ka then G r a j else 0) i) (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim Kr fun _ => 0) z := by
  classical
  obtain ⟨d, hd, hS, hsym, hdom⟩ := uck_sound hf hK hA hG hAs hGs hgd hgt ck
  have hnN := hf.nN
  have sy : ∀ i < c.N, ∀ j < c.N, ∀ x, sE c d i j x = sE c d j i x := fun i hi j hj x => by
    unfold sE; congr 1; exact Finset.sum_congr rfl fun a ha => by rw [hsym i hi j hj a (Finset.mem_range.1 ha)]
  have sdy : ∀ i < c.N, ∀ j < c.N, ∀ x, dE c d i j x = dE c d j i x := fun i hi j hj x => by
    unfold dE; congr 1; exact Finset.sum_congr rfl fun a ha => by rw [hsym i hi j hj (a + 1) (by have := Finset.mem_range.1 ha; omega)]
  have ixN : ∀ i : Fin n ⊕ Fin k, ix n i < c.N := fun i => by
    rcases i with i | a
    · show (i : ℕ) < c.N; omega
    · show n + (a : ℕ) < c.N; omega
  refine ⟨d, hd, hS, fun i hi j hj r => sy i hi j hj _, fun r hr z => ?_⟩
  have hh' : (0 : ℝ) < c.h := by exact_mod_cast hh
  -- the local coordinate
  set x : ℝ := c.h * (r / ρ - 1) with hx
  have rx : r = ρ * (1 + x / c.h) := by rw [hx]; field_simp; ring
  have x1 : |x| ≤ 1 := by
    have a1 : r / ρ ≤ 1 + 1 / c.h := by rw [div_le_iff₀ hρ, mul_comm]; exact hr.2
    have a2 : 1 - 1 / c.h ≤ r / ρ := by rw [le_div_iff₀ hρ, mul_comm]; exact hr.1
    rw [hx, abs_le]
    constructor
    · have : (c.h : ℝ) * (-(1 / c.h)) ≤ c.h * (r / ρ - 1) := mul_le_mul_of_nonneg_left (by linarith) hh'.le
      have e : (c.h : ℝ) * (-(1 / c.h)) = -1 := by field_simp
      linarith
    · have : (c.h : ℝ) * (r / ρ - 1) ≤ c.h * (1 / c.h) := mul_le_mul_of_nonneg_left (by linarith) hh'.le
      have e : (c.h : ℝ) * (1 / c.h) = 1 := by field_simp
      linarith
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
  have sb : ∀ i < c.N, ∀ j < c.N, |2 ^ c.s * sE c d i j x| ≤ (c.p + 1) * 2 ^ c.b := fun i hi j hj => by
    unfold sE; rw [mul_div_cancel₀ _ pb.ne']
    calc _ ≤ ∑ a ∈ range (c.p + 1), |((d a (i * c.N + j) : ℝ) - 2 ^ c.b) * x ^ a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ range (c.p + 1), (2 : ℝ) ^ c.b := Finset.sum_le_sum fun a ha => by
          have h1 : ((d a (i * c.N + j) : ℕ) : ℝ) ≤ 2 * 2 ^ c.b := by
            have := (hd a (Finset.mem_range.1 ha) _ (idx hd hi hj)).le
            have h2 : ((d a (i * c.N + j) : ℕ) : ℝ) ≤ ((2 ^ (c.b + 1) : ℕ) : ℝ) := by exact_mod_cast this
            rw [pow_succ] at h2; push_cast at h2; linarith
          have h0 : (0 : ℝ) ≤ ((d a (i * c.N + j) : ℕ) : ℝ) := Nat.cast_nonneg _
          rw [abs_mul, abs_pow]
          refine mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) x1) |>.trans ?_
          rw [abs_le]; constructor <;> linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- each entry
  set T : ℝ := 2 ^ (2 * c.s + c.e) with hT
  have T0 : 0 < T := by positivity
  let E : ℕ → ℕ → ℝ := fun i j => δA i j + (c.p + 1) * 2 ^ c.b * (∑ a ∈ range c.ka, δG a j + ∑ a ∈ range c.ka, δG a i)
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
    have a0 : |T * A r i j - evr (yp x) (Ap (ix n i) (ix n j))| ≤ δA (ix n i) (ix n j) := by have := mA x x1 i j; rwa [← rx] at this
    have g' : ∀ a ∈ range c.ka, ∀ j, |2 ^ (c.s + c.e) * G r a j - evr (yp x) (Gp a (ix n j))| ≤ δG a (ix n j) := fun a ha j => by have := mG x x1 a (Finset.mem_range.1 ha) j; rwa [← rx] at this
    have a1 : |∑ a ∈ range c.ka, 2 ^ c.s * sE c d (ix n i) (c.n + a) x * (2 ^ (c.s + c.e) * G r a j - evr (yp x) (Gp a (ix n j)))| ≤ (c.p + 1) * 2 ^ c.b * ∑ a ∈ range c.ka, δG a (ix n j) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      rw [abs_mul]; exact mul_le_mul (sb _ (ixN i) _ (cN a ha)) (g' a ha j) (abs_nonneg _) (by positivity)
    have a2 : |∑ a ∈ range c.ka, (2 ^ (c.s + c.e) * G r a i - evr (yp x) (Gp a (ix n i))) * (2 ^ c.s * sE c d (c.n + a) (ix n j) x)| ≤ (c.p + 1) * 2 ^ c.b * ∑ a ∈ range c.ka, δG a (ix n i) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
      rw [abs_mul, mul_comm]; exact mul_le_mul (sb _ (cN a ha) _ (ixN j)) (g' a ha i) (abs_nonneg _) (by positivity)
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a0 a1)) a2)
      _ = _ := by show _ = δA (ix n i) (ix n j) + (c.p + 1) * 2 ^ c.b * (∑ a ∈ range c.ka, δG a (ix n j) + ∑ a ∈ range c.ka, δG a (ix n i)); ring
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
end PU

#print axioms PU.cell_ok
