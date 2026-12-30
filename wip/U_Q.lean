import U_P
open Finset

/-! ### exponential and inverse as models -/
namespace PU
open PK
noncomputable section
variable {c : MC} {f g : ℝ → ℝ} {a b : MD}

/-- a computed model bounds its function -/
lemma Is_le (h : c.Is f a) (o : a.ok = true) {x : ℝ} (hx : |x| ≤ 1) : |f x| ≤ (a.B + a.d : ℕ) / 2 ^ c.s := by
  obtain ⟨P, -, h2, h3⟩ := h o
  have p : (0 : ℝ) < 2 ^ c.s := by positivity
  rw [le_div_iff₀ p]
  have e : f x * 2 ^ c.s = (2 ^ c.s * f x - ∑ i ∈ range c.q, (P i : ℝ) * x ^ i) + ∑ i ∈ range c.q, (P i : ℝ) * x ^ i := by ring
  calc |f x| * 2 ^ c.s = |f x * 2 ^ c.s| := by rw [abs_mul, abs_of_pos p]
    _ ≤ a.d + a.B := by rw [e]; exact (abs_add_le _ _).trans (add_le_add (h3 x hx) (pol_le h2 hx))
    _ = _ := by push_cast; ring

/-- the coefficient sum recomputed -/
def mn (c : MC) (a : MD) : MD := rnd c.w c.q c.q 0 a
lemma mn_is (hc : c.OK) (h : c.Is f a) : c.Is f (mn c a) := by
  have := rnd_is hc.w (q := c.q) (q' := c.q) (s := c.s) (d := 0) le_rfl (Nat.zero_le _) (by have := hc.w; omega) h
  rw [Nat.sub_zero] at this; exact this

/-- coefficients of `10! * sum_{k<=10} (-y)^k/k!`, highest first -/
def exl : List ℤ := [1, -10, 90, -720, 5040, -30240, 151200, -604800, 1814400, -3628800, 3628800]

lemma exl_val (y : ℝ) : hv y exl / 3628800 = ∑ m ∈ range 11, (-y) ^ m / (Nat.factorial m) := by
  simp only [hv, exl, List.foldl, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- `exp(-y)` for a model of `y` in `[0,1/4]`; `z` is `2^60/14175` rounded -/
def mex (c : MC) (y : MD) : MD := mw 65536 (mr c 81334850413181 60 (mr c 1 8 (hl c y exl)))

theorem mex_is (hc : c.OK) (hs : c.s = 60) (h : c.Is f a) (h0 : ∀ x, |x| ≤ 1 → 0 ≤ f x ∧ f x ≤ 1 / 4) : c.Is (fun x => Real.exp (-f x)) (mex c a) := by
  have t := mr_is hc 81334850413181 (e := 60) (by omega) (mr_is hc 1 (e := 8) (by omega) (hl_is hc h exl))
  refine mw_is t fun x hx => ?_
  obtain ⟨y0, y1⟩ := h0 x hx
  set y := f x
  have e1 := exl_val y
  have b := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg y0]; linarith) (n := 11) (by norm_num)
  rw [← e1, abs_neg, abs_of_nonneg y0] at b
  have b' : |Real.exp (-y) - hv y exl / 3628800| ≤ 1 / 2 ^ 46 := by
    refine b.trans ?_
    have : y ^ 11 ≤ (1 / 4) ^ 11 := pow_le_pow_left₀ y0 y1 11
    calc y ^ 11 * _ ≤ (1 / 4) ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * 11)) := mul_le_mul_of_nonneg_right (by simpa using this) (by positivity)
      _ ≤ _ := by simp only [Nat.factorial]; norm_num
  have hb : |hv y exl| ≤ 2 * 3628800 := by
    have e2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e3 := Real.exp_pos (-y)
    obtain ⟨l1, l2⟩ := abs_le.1 b'
    have : |hv y exl / 3628800| ≤ 2 := by rw [abs_le]; constructor <;> [skip; skip] <;> norm_num at l1 l2 ⊢ <;> linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3628800), div_le_iff₀ (by norm_num)] at this
    exact this
  rw [hs]
  have e4 : Real.exp (-y) - ((81334850413181 : ℤ) : ℝ) * (((1 : ℤ) : ℝ) * hv y exl / 2 ^ 8) / 2 ^ 60 = (Real.exp (-y) - hv y exl / 3628800) + hv y exl * (1 / 3628800 - 81334850413181 / (2 ^ 8 * 2 ^ 60)) := by push_cast; ring
  rw [e4]
  calc _ ≤ 1 / 2 ^ 46 + |hv y exl| * |(1 / 3628800 - 81334850413181 / (2 ^ 8 * 2 ^ 60) : ℝ)| := (abs_add_le _ _).trans (add_le_add b' (le_of_eq (abs_mul _ _)))
    _ ≤ 1 / 2 ^ 46 + 2 * 3628800 * (1 / 2 ^ 68) := by
        refine add_le_add le_rfl (mul_le_mul hb ?_ (abs_nonneg _) (by norm_num))
        rw [abs_le]; constructor <;> norm_num
    _ ≤ _ := by norm_num

/-- a polynomial given by its integer coefficients -/
def mpl (c : MC) (l : List ℤ) : MD := ⟨pI (Int.ofNat (Nat.pow 2 c.w)) l, List.rec 0 (fun z _ ih => Nat.add (ab z) ih) l, 0, true⟩

lemma mpl_is (P : ℕ → ℤ) : c.Is (fun x => (∑ i ∈ range c.q, (P i : ℝ) * x ^ i) / 2 ^ c.s) (mpl c (lst c.q P)) := fun _ => by
  have e2 : ∀ (m : ℕ) (Q : ℕ → ℤ), (List.rec 0 (fun z _ ih => Nat.add (ab z) ih) (lst m Q) : ℕ) = ∑ i ∈ range m, (Q i).natAbs := by
    intro m
    induction m with
    | zero => intro Q; rfl
    | succ m ih =>
      intro Q; rw [lst_succ, Finset.sum_range_succ']
      show ab (Q 0) + _ = _
      rw [ih, ab_eq, add_comm]
  refine ⟨P, ?_, ?_, fun x _ => ?_⟩
  · show pI (Int.ofNat (2 ^ c.w)) (lst c.q P) = _
    rw [pI_eq]; simp
  · exact (e2 _ _).ge
  · have : (2 : ℝ) ^ c.s * ((∑ i ∈ range c.q, (P i : ℝ) * x ^ i) / 2 ^ c.s) = ∑ i ∈ range c.q, (P i : ℝ) * x ^ i := by field_simp
    rw [this]; simp [mpl]

/-- `1/f` from a candidate `v`: `r0 / 2^s` is a lower bound of `f` -/
def mi (c : MC) (r v : MD) (r0 : ℕ) : MD :=
  (fun e => mw (Nat.succ (Nat.div (Nat.mul (Nat.add e.B e.d) (Nat.pow 2 c.s)) r0)) ⟨v.N, v.B, v.d, and v.ok (and e.ok (Nat.ble 1 r0))⟩) (mn c (madd (mm c r v) (mc (Int.negSucc (Nat.sub (Nat.pow 2 c.s) 1)))))

theorem mi_is (hc : c.OK) {v : ℝ → ℝ} (h : c.Is f a) (h' : c.Is v b) {r0 : ℕ} (hr : ∀ x, |x| ≤ 1 → (r0 : ℝ) / 2 ^ c.s ≤ f x) : c.Is (fun x => (f x)⁻¹) (mi c a b r0) := by
  have p : (0 : ℝ) < 2 ^ c.s := by positivity
  have one : c.Is (fun _ => (-1 : ℝ)) (mc (Int.negSucc (Nat.sub (Nat.pow 2 c.s) 1))) := by
    refine (mc_is hc _).congr fun x _ => ?_
    have : ((Int.negSucc (Nat.sub (Nat.pow 2 c.s) 1) : ℤ) : ℝ) = -2 ^ c.s := by
      have h1 : (Int.negSucc (Nat.sub (Nat.pow 2 c.s) 1) : ℤ) = -((2 ^ c.s : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]
        have : (1 : ℕ) ≤ 2 ^ c.s := Nat.one_le_two_pow
        show -((((2 ^ c.s - 1 : ℕ) : ℤ)) + 1) = _
        rw [Nat.cast_sub this]; push_cast; ring
      rw [h1]; push_cast; ring
    rw [this]; field_simp
  have e := mn_is hc (madd_is (mm_is hc h h') one)
  set E := mn c (madd (mm c a b) (mc (Int.negSucc (Nat.sub (Nat.pow 2 c.s) 1)))) with hE
  intro o
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 (show and b.ok (and E.ok (Nat.ble 1 r0)) = true from o)
  obtain ⟨o3, o4⟩ := (Bool.and_eq_true_iff).1 o2
  have r1 : (1 : ℕ) ≤ r0 := Nat.le_of_ble_eq_true o4
  have r1' : (0 : ℝ) < r0 := by exact_mod_cast r1
  refine mw_is (f := v) (g := fun x => (f x)⁻¹) (a := ⟨b.N, b.B, b.d, and b.ok (and E.ok (Nat.ble 1 r0))⟩) (fun _ => h' o1) (fun x hx => ?_) o
  have b1 := Is_le e o3 hx
  have fp : 0 < f x := (div_pos r1' p).trans_le (hr x hx)
  have e2 : (f x)⁻¹ - v x = -((f x * v x + -1) * (f x)⁻¹) := by field_simp; ring
  rw [e2, abs_neg, abs_mul, abs_inv, abs_of_pos fp]
  have i1 : (f x)⁻¹ ≤ 2 ^ c.s / r0 := by
    rw [inv_le_comm₀ fp (by positivity), inv_div]; exact hr x hx
  calc _ ≤ ((E.B + E.d : ℕ) : ℝ) / 2 ^ c.s * (2 ^ c.s / r0) := mul_le_mul b1 i1 (by positivity) (by positivity)
    _ = (((E.B + E.d) * 2 ^ c.s : ℕ) : ℝ) / r0 / 2 ^ c.s := by push_cast; field_simp
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right ?_ p.le
      rw [div_le_iff₀ r1']
      have := Nat.lt_div_mul_add (a := (E.B + E.d) * 2 ^ c.s) (b := r0) (by omega)
      show _ ≤ (((E.B + E.d) * 2 ^ c.s / r0 + 1 : ℕ) : ℝ) * r0
      have h2 : (E.B + E.d) * 2 ^ c.s ≤ ((E.B + E.d) * 2 ^ c.s / r0 + 1) * r0 := by rw [Nat.succ_mul]; exact this.le
      exact_mod_cast h2
end
end PU

#print axioms PU.mex_is
#print axioms PU.mi_is
