import U_O
open Finset

/-! ### algebra of computed models -/
namespace PU
open PK
noncomputable section

/-- constants: bits per slot, slots, scale -/
structure MC where
  w : ℕ
  q : ℕ
  s : ℕ

structure MC.OK (c : MC) : Prop where
  w : 1 < c.w
  q : 1 < c.q
  s : c.s + 1 ≤ c.w

def madd (a b : MD) : MD := ⟨ia a.N b.N, Nat.add a.B b.B, Nat.add a.d b.d, and a.ok b.ok⟩
/-- integer multiple -/
def mz (z : ℤ) (a : MD) : MD := ⟨im z a.N, Nat.mul (ab z) a.B, Nat.mul (ab z) a.d, a.ok⟩
/-- product -/
def mm (c : MC) (a b : MD) : MD :=
  rnd c.w c.q (Nat.add c.q c.q) c.s ⟨im a.N b.N, Nat.mul a.B b.B, Nat.add (Nat.add (Nat.mul a.B b.d) (Nat.mul b.B a.d)) (Nat.mul a.d b.d), and a.ok b.ok⟩
/-- multiple by `z / 2^e` -/
def mr (c : MC) (z : ℤ) (e : ℕ) (a : MD) : MD := rnd c.w c.q c.q e (mz z a)
/-- the constant `a / 2^s` -/
def mc (a : ℤ) : MD := ⟨a, ab a, 0, true⟩
/-- the radius `(a + b x) / 2^s` -/
def mrad (c : MC) (a b : ℕ) : MD := ⟨Int.ofNat (Nat.add a (Nat.mul b (Nat.pow 2 c.w))), Nat.add a b, 0, true⟩
/-- larger error -/
def mw (e : ℕ) (a : MD) : MD := ⟨a.N, a.B, Nat.add a.d e, a.ok⟩

variable {c : MC} {f g : ℝ → ℝ} {a b : MD}

/-- short form of the statement for the fixed constants -/
def MC.Is (c : MC) (f : ℝ → ℝ) (a : MD) : Prop := a.Is c.w c.q c.s f

lemma MC.Is.congr (h : c.Is f a) (e : ∀ x, |x| ≤ 1 → f x = g x) : c.Is g a := fun o => (h o).congr e

lemma madd_is (h : c.Is f a) (h' : c.Is g b) : c.Is (fun x => f x + g x) (madd a b) := fun o => by
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 (show and a.ok b.ok = true from o)
  show Mo _ _ _ _ (ia a.N b.N) _ _
  rw [ia_eq]; exact (h o1).add (h' o2)

lemma mz_is (z : ℤ) (h : c.Is f a) : c.Is (fun x => z * f x) (mz z a) := fun o => by
  show Mo _ _ _ _ (im z a.N) (ab z * a.B) (ab z * a.d)
  rw [im_eq, ab_eq]; exact (h o).smul z

/-- moving a power of two between function and scale -/
lemma scale_mv {w q s e : ℕ} (he : e ≤ s) {m : MD} (h : m.Is w q (s - e) f) : m.Is w q s fun x => f x / 2 ^ e := fun o => by
  obtain ⟨P, h1, h2, h3⟩ := h o
  refine ⟨P, h1, h2, fun x hx => ?_⟩
  have : (2 : ℝ) ^ s * (f x / 2 ^ e) = 2 ^ (s - e) * f x := by
    have : (2 : ℝ) ^ s = 2 ^ (s - e) * 2 ^ e := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [this]; exact h3 x hx

lemma mm_is (hc : c.OK) (h : c.Is f a) (h' : c.Is g b) : c.Is (fun x => f x * g x) (mm c a b) := by
  have hs := hc.s; have hq := hc.q
  have r : MD.Is c.w (c.q + c.q) (c.s + c.s) (fun x => f x * g x) ⟨im a.N b.N, Nat.mul a.B b.B, Nat.add (Nat.add (Nat.mul a.B b.d) (Nat.mul b.B a.d)) (Nat.mul a.d b.d), and a.ok b.ok⟩ := fun o => by
    obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 (show and a.ok b.ok = true from o)
    show Mo _ _ _ _ (im a.N b.N) _ _
    rw [im_eq]; exact (h o1).mul (h' o2)
  have := rnd_is hc.w (q := c.q) (q' := c.q + c.q) (s := c.s + c.s) (d := c.s) (by omega) (by omega) hs r
  rw [Nat.add_sub_cancel] at this
  exact this

lemma mr_is (hc : c.OK) (z : ℤ) {e : ℕ} (he : e ≤ c.s) (h : c.Is f a) : c.Is (fun x => z * f x / 2 ^ e) (mr c z e a) := by
  have hs := hc.s
  exact scale_mv he (rnd_is hc.w le_rfl he (by omega) (mz_is z h))

lemma mc_is (hc : c.OK) (z : ℤ) : c.Is (fun _ => z / 2 ^ c.s) (mc z) := fun _ => by
  show Mo _ _ _ _ z (ab z) 0
  rw [ab_eq]; exact Mo.const c.w c.s (by have := hc.q; omega) z

lemma mrad_is (hc : c.OK) (p t : ℕ) : c.Is (fun x => (p + t * x) / 2 ^ c.s) (mrad c p t) := fun _ => by
  have hq := hc.q
  obtain ⟨k, hk⟩ : ∃ k, c.q = 2 + k := ⟨c.q - 2, by omega⟩
  have sp : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β), (∀ i, F (2 + i) = 0) → ∑ i ∈ range c.q, F i = F 0 + F 1 := fun F h => by
    rw [hk, Finset.sum_range_add, Finset.sum_eq_zero fun i _ => h i, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
  refine ⟨fun i => if i = 0 then p else if i = 1 then t else 0, ?_, ?_, fun x _ => ?_⟩
  · rw [sp _ fun i => by simp only [if_neg (show ¬ 2 + i = 0 by omega), if_neg (show ¬ 2 + i = 1 by omega)]; simp]
    show ((p + t * 2 ^ c.w : ℕ) : ℤ) = _
    simp
  · rw [sp _ fun i => by simp only [if_neg (show ¬ 2 + i = 0 by omega), if_neg (show ¬ 2 + i = 1 by omega)]; simp]; simp [mrad]
  · rw [sp _ fun i => by simp only [if_neg (show ¬ 2 + i = 0 by omega), if_neg (show ¬ 2 + i = 1 by omega)]; simp]
    have : (2 : ℝ) ^ c.s * ((p + t * x) / 2 ^ c.s) = p + t * x := by field_simp
    rw [this]; simp [mrad]

/-- a function close to a modelled one -/
lemma mw_is {e : ℕ} (h : c.Is f a) (n : ∀ x, |x| ≤ 1 → |g x - f x| ≤ e / 2 ^ c.s) : c.Is g (mw e a) := fun o => by
  obtain ⟨P, h1, h2, h3⟩ := h o
  refine ⟨P, h1, h2, fun x hx => ?_⟩
  have p : (0 : ℝ) < 2 ^ c.s := by positivity
  have e1 : 2 ^ c.s * g x - ∑ i ∈ range c.q, (P i : ℝ) * x ^ i = (2 ^ c.s * f x - ∑ i ∈ range c.q, (P i : ℝ) * x ^ i) + 2 ^ c.s * (g x - f x) := by ring
  rw [e1]
  show _ ≤ ((a.d + e : ℕ) : ℝ)
  rw [Nat.cast_add]
  refine (abs_add_le _ _).trans (add_le_add (h3 x hx) ?_)
  rw [abs_mul, abs_of_pos p]
  calc 2 ^ c.s * |g x - f x| ≤ 2 ^ c.s * (e / 2 ^ c.s) := mul_le_mul_of_nonneg_left (n x hx) p.le
    _ = e := by field_simp

/-! ### the exponential -/

/-- Horner scheme with integer coefficients, highest first -/
def hl (c : MC) (y : MD) (l : List ℤ) : MD := List.rec (motive := fun _ => MD → MD) (fun T => T) (fun z _ ih T => ih (madd (mm c y T) (mz z (mc (Int.ofNat (Nat.pow 2 c.s)))))) l (mz 0 (mc 0))

/-- value of the scheme -/
def hv (y : ℝ) (l : List ℤ) : ℝ := List.foldl (fun (T : ℝ) (z : ℤ) => y * T + (z : ℝ)) 0 l

lemma hl_is (hc : c.OK) {y : MD} (h : c.Is f y) (l : List ℤ) : c.Is (fun x => hv (f x) l) (hl c y l) := by
  have one : ∀ z : ℤ, c.Is (fun _ => (z : ℝ)) (mz z (mc (Int.ofNat (Nat.pow 2 c.s)))) := fun z => by
    refine (mz_is z (mc_is hc (Int.ofNat (Nat.pow 2 c.s)))).congr fun x _ => ?_
    have : ((Int.ofNat (Nat.pow 2 c.s) : ℤ) : ℝ) = 2 ^ c.s := by show (((2 ^ c.s : ℕ) : ℤ) : ℝ) = _; push_cast; rfl
    rw [this]; field_simp
  have gen : ∀ (l : List ℤ) (T : MD) (t : ℝ → ℝ), c.Is t T → c.Is (fun x => List.foldl (fun (T : ℝ) (z : ℤ) => f x * T + (z : ℝ)) (t x) l) (List.rec (motive := fun _ => MD → MD) (fun T => T) (fun z _ ih T => ih (madd (mm c y T) (mz z (mc (Int.ofNat (Nat.pow 2 c.s)))))) l T) := by
    intro l
    induction l with
    | nil => intro T t h; exact h
    | cons z l ih => intro T t ht; exact ih _ _ (madd_is (mm_is hc h ht) (one z))
  refine gen l _ (fun _ => 0) ?_
  refine (mz_is 0 (mc_is hc 0)).congr fun x _ => by simp

end
end PU

#print axioms PU.mm_is
#print axioms PU.hl_is
