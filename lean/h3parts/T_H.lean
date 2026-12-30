import T_G
open Finset

/-! ### the radius of a cell and exponentials with a smaller scale -/
namespace PU
open PK
noncomputable section

/-- the radius `ρ (1 + x/h)`; `p` approximates `2^s ρ` -/
def mR (w p h : ℕ) : ℤ := Int.ofNat (Nat.add p (Nat.mul (Nat.div p h) (Nat.pow 2 w)))

theorem mR_is {w s p h e : ℕ} (hh : 0 < h) {ρ : ℝ} (hp : |2 ^ s * ρ - p| ≤ e) {B : ℕ} (hB : p + p / h ≤ B) :
    Mo w 2 s (fun x => ρ * (1 + x / h)) (mR w p h) B (2 * e + 1) := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0 : ℝ) < h := by linarith
  have q0 : ((p / h : ℕ) : ℝ) ≤ p / h := Nat.cast_div_le
  have q1 : (p : ℝ) / h ≤ ((p / h : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ h0]
    have := Nat.lt_div_mul_add (a := p) (b := h) hh
    have h' : (p : ℝ) ≤ ((p / h * h + h : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at h' ⊢; linarith
  unfold mR
  show Mo w 2 s _ (Int.ofNat (p + p / h * 2 ^ w)) B _
  generalize p / h = t at *
  refine ⟨fun i => if i = 0 then (p : ℤ) else (t : ℤ), ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Int.ofNat_eq_natCast]; push_cast; simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; simpa using hB
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [if_true, pow_zero, mul_one, zero_add, pow_one, if_neg one_ne_zero]
    have e1 : 2 ^ s * (ρ * (1 + x / h)) - (((p : ℤ) : ℝ) + ((t : ℤ) : ℝ) * x) = (2 ^ s * ρ - p) * (1 + x / h) + ((p : ℝ) / h - t) * x := by push_cast; field_simp; ring
    rw [e1]
    have x2 : |1 + x / h| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_div, abs_of_pos h0]
      have : |x| / h ≤ 1 := by rw [div_le_one h0]; linarith
      linarith
    have a1 : |(2 ^ s * ρ - p) * (1 + x / h)| ≤ e * 2 := by rw [abs_mul]; exact mul_le_mul hp x2 (abs_nonneg _) (Nat.cast_nonneg _)
    have a2 : |((p : ℝ) / h - t) * x| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) hx
    push_cast
    linarith [abs_add_le ((2 ^ s * ρ - p) * (1 + x / h)) (((p : ℝ) / h - t) * x)]

variable {c : MC} {f g : ℝ → ℝ} {a b : MD}

/-- `exp(-y)` for a model of `y` in `[0,1/4]`, scale 48 -/
def me (c : MC) (y : MD) : MD := mw 16 (mr c 1 12 (mr c 81334850413181 48 (mr c 1 8 (hl c y exl))))

theorem me_is (hc : c.OK) (hs : c.s = 48) (h : c.Is f a) (h0 : ∀ x, |x| ≤ 1 → 0 ≤ f x ∧ f x ≤ 1 / 4) : c.Is (fun x => Real.exp (-f x)) (me c a) := by
  have t := mr_is hc 1 (e := 12) (by omega) (mr_is hc 81334850413181 (e := 48) (by omega) (mr_is hc 1 (e := 8) (by omega) (hl_is hc h exl)))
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
  have e4 : Real.exp (-y) - ((1 : ℤ) : ℝ) * (((81334850413181 : ℤ) : ℝ) * (((1 : ℤ) : ℝ) * hv y exl / 2 ^ 8) / 2 ^ 48) / 2 ^ 12 = (Real.exp (-y) - hv y exl / 3628800) + hv y exl * (1 / 3628800 - 81334850413181 / (2 ^ 8 * 2 ^ 60)) := by push_cast; ring
  rw [e4]
  calc _ ≤ 1 / 2 ^ 46 + |hv y exl| * |(1 / 3628800 - 81334850413181 / (2 ^ 8 * 2 ^ 60) : ℝ)| := (abs_add_le _ _).trans (add_le_add b' (le_of_eq (abs_mul _ _)))
    _ ≤ 1 / 2 ^ 46 + 2 * 3628800 * (1 / 2 ^ 68) := by
        refine add_le_add le_rfl (mul_le_mul hb ?_ (abs_nonneg _) (by norm_num))
        rw [abs_le]; constructor <;> norm_num
    _ ≤ _ := by norm_num

/-- the same at scale 60, for arguments up to `1/8` -/
def mx (c : MC) (y : MD) : MD := mw 16 (mr c 1 16 (mr c 5330360756678259148 60 (mr c 1 8 (hl c y exl))))

theorem mx_is (hc : c.OK) (hs : c.s = 60) (h : c.Is f a) (h0 : ∀ x, |x| ≤ 1 → 0 ≤ f x ∧ f x ≤ 1 / 8) : c.Is (fun x => Real.exp (-f x)) (mx c a) := by
  have t := mr_is hc 1 (e := 16) (by omega) (mr_is hc 5330360756678259148 (e := 60) (by omega) (mr_is hc 1 (e := 8) (by omega) (hl_is hc h exl)))
  refine mw_is t fun x hx => ?_
  obtain ⟨y0, y1⟩ := h0 x hx
  set y := f x
  have e1 := exl_val y
  have b := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg y0]; linarith) (n := 11) (by norm_num)
  rw [← e1, abs_neg, abs_of_nonneg y0] at b
  have b' : |Real.exp (-y) - hv y exl / 3628800| ≤ 1 / 2 ^ 57 := by
    refine b.trans ?_
    have : y ^ 11 ≤ (1 / 8) ^ 11 := pow_le_pow_left₀ y0 y1 11
    calc y ^ 11 * _ ≤ (1 / 8) ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * 11)) := mul_le_mul_of_nonneg_right (by simpa using this) (by positivity)
      _ ≤ _ := by simp only [Nat.factorial]; norm_num
  have hb : |hv y exl| ≤ 2 * 3628800 := by
    have e2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e3 := Real.exp_pos (-y)
    obtain ⟨l1, l2⟩ := abs_le.1 b'
    have : |hv y exl / 3628800| ≤ 2 := by rw [abs_le]; constructor <;> [skip; skip] <;> norm_num at l1 l2 ⊢ <;> linarith
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3628800), div_le_iff₀ (by norm_num)] at this
    exact this
  rw [hs]
  have e4 : Real.exp (-y) - ((1 : ℤ) : ℝ) * (((5330360756678259148 : ℤ) : ℝ) * (((1 : ℤ) : ℝ) * hv y exl / 2 ^ 8) / 2 ^ 60) / 2 ^ 16 = (Real.exp (-y) - hv y exl / 3628800) + hv y exl * (1 / 3628800 - 5330360756678259148 / (2 ^ 8 * 2 ^ 76)) := by push_cast; ring
  rw [e4]
  calc _ ≤ 1 / 2 ^ 57 + |hv y exl| * |(1 / 3628800 - 5330360756678259148 / (2 ^ 8 * 2 ^ 76) : ℝ)| := (abs_add_le _ _).trans (add_le_add b' (le_of_eq (abs_mul _ _)))
    _ ≤ 1 / 2 ^ 57 + 2 * 3628800 * (1 / 2 ^ 84) := by
        refine add_le_add le_rfl (mul_le_mul hb ?_ (abs_nonneg _) (by norm_num))
        rw [abs_le]; constructor <;> norm_num
    _ ≤ _ := by norm_num

/-- exponentials multiply -/
lemma mm_exp (hc : c.OK) {p q : ℝ} (h : c.Is (fun x => Real.exp (-(p * f x))) a) (h' : c.Is (fun x => Real.exp (-(q * f x))) b) {t : ℝ} (ht : p + q = t) :
    c.Is (fun x => Real.exp (-(t * f x))) (mm c a b) :=
  (mm_is hc h h').congr fun x _ => by rw [← Real.exp_add]; congr 1; rw [← ht]; ring

/-- a valid model within given bounds -/
def okm (BE dE : ℕ) (m : MD) : Bool := and m.ok (and (Nat.ble m.B BE) (Nat.ble m.d dE))
lemma okm_is {BE dE : ℕ} (h : c.Is f a) (o : okm BE dE a = true) : Mo c.w c.q c.s f a.N BE dE := by
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 o
  obtain ⟨o3, o4⟩ := (Bool.and_eq_true_iff).1 o2
  exact (h o1).mono (Nat.le_of_ble_eq_true o3) (Nat.le_of_ble_eq_true o4)
end
end PU

#print axioms PU.mR_is
#print axioms PU.me_is
#print axioms PU.mx_is
