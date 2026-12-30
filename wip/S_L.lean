import S_K
open Finset

/-! ### the check of the penalties of a cell -/
namespace HR
/-- convexity of the reciprocal -/
lemma inv_cvx {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : s + t = 1) : 1 / (s * a + t * b) ≤ s / a + t / b := by
  have p : 0 < s * a + t * b := by
    rcases hs.lt_or_eq with k | k
    · have : 0 ≤ t * b := by positivity
      have : 0 < s * a := by positivity
      linarith
    · have : t = 1 := by linarith
      rw [← k, this]; linarith
  rw [div_add_div _ _ ha.ne' hb.ne', div_le_div_iff₀ p (by positivity)]
  have e : (s * b + a * t) * (s * a + t * b) - 1 * (a * b) = s * t * (a - b) ^ 2 + ((s + t) ^ 2 - 1) * (a * b) := by ring
  have n : 0 ≤ s * t * (a - b) ^ 2 := by positivity
  rw [h1] at e
  linarith
/-- the value `T²/|T-1|` on a cell is below the linear interpolation of the ends -/
lemma tt_cvx {T0 T1 s t : ℝ} (h : (T0 < 1 ∧ T1 < 1) ∨ (1 < T0 ∧ 1 < T1)) (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : s + t = 1) :
    (s * T0 + t * T1) ^ 2 / |s * T0 + t * T1 - 1| ≤ s * (T0 ^ 2 / |T0 - 1|) + t * (T1 ^ 2 / |T1 - 1|) := by
  have lo : ∀ T : ℝ, T < 1 → T ^ 2 / |T - 1| = 1 / (1 - T) - T - 1 := fun T hT => by
    rw [abs_of_neg (by linarith), show -(T - 1) = 1 - T by ring]
    have : 1 - T ≠ 0 := by linarith
    field_simp; ring
  have hi : ∀ T : ℝ, 1 < T → T ^ 2 / |T - 1| = 1 / (T - 1) + T + 1 := fun T hT => by
    rw [abs_of_pos (by linarith)]
    have : T - 1 ≠ 0 := by linarith
    field_simp; ring
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have c := inv_cvx (a := 1 - T0) (b := 1 - T1) (by linarith) (by linarith) hs ht h1
    have k : s * T0 + t * T1 < 1 := by
      rcases hs.lt_or_eq with k | k
      · have := mul_lt_mul_of_pos_left a k
        have := mul_le_mul_of_nonneg_left b.le ht
        linarith
      · have : t = 1 := by linarith
        rw [← k, this]; linarith
    rw [lo _ k, lo _ a, lo _ b]
    have e : s * (1 - T0) + t * (1 - T1) = 1 - (s * T0 + t * T1) := by linear_combination h1
    rw [e] at c
    have e2 : s * (1 / (1 - T0) - T0 - 1) + t * (1 / (1 - T1) - T1 - 1) = (s / (1 - T0) + t / (1 - T1)) - (s * T0 + t * T1) - (s + t) := by ring
    rw [e2, h1]; linarith
  · have c := inv_cvx (a := T0 - 1) (b := T1 - 1) (by linarith) (by linarith) hs ht h1
    have k : 1 < s * T0 + t * T1 := by
      rcases hs.lt_or_eq with k | k
      · have := mul_lt_mul_of_pos_left a k
        have := mul_le_mul_of_nonneg_left b.le ht
        linarith
      · have : t = 1 := by linarith
        rw [← k, this]; linarith
    rw [hi _ k, hi _ a, hi _ b]
    have e : s * (T0 - 1) + t * (T1 - 1) = s * T0 + t * T1 - 1 := by linear_combination -h1
    rw [e] at c
    have e2 : s * (1 / (T0 - 1) + T0 + 1) + t * (1 / (T1 - 1) + T1 + 1) = (s / (T0 - 1) + t / (T1 - 1)) + (s * T0 + t * T1) + (s + t) := by ring
    rw [e2, h1]; linarith
end HR

namespace PU
open PK
noncomputable section

/-- numbers for the penalties of a cell: kind of the bound, kinetic share, linear lower bound of the potential, its error, the bound, blocks of the tail -/
structure PD where
  kin : Bool
  an : ℕ
  un : ℕ
  vn : ℕ
  cc : ℕ
  Gn : ℕ
  ds : List ℕ

/-- linear lower bound of the potential for the high degrees -/
def linB (m5 : MD) (P : PD) : Bool :=
  (fun E => and E.ok (Nat.ble (Nat.add E.B E.d) P.cc)) (mn MCu (madd m5 (mpl MCu (ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat (Nat.add P.un P.cc))) :: ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat P.vn)) :: []))))
lemma linB_is {m5 : MD} {P : PD} {f : ℝ → ℝ} (h : MCu.Is f m5) (ck : linB m5 P = true) {x : ℝ} (hx : |x| ≤ 1) : ((P.un : ℝ) - 2 ^ 50) + ((P.vn : ℝ) - 2 ^ 50) * x ≤ 2 ^ 44 * f x := by
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 ck
  have e : (ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat (Nat.add P.un P.cc))) :: ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat P.vn)) :: [] : List ℤ) =
      lst 2 fun i => if i = 0 then (2 : ℤ) ^ 50 - (P.un + P.cc) else 2 ^ 50 - P.vn := by
    rw [lst_succ, lst_succ, lst_zero]
    simp only [ia_eq, ineg_eq, if_true, Nat.succ_ne_zero, if_false]
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)
    · simp; ring
    · simp; ring
  rw [e] at o1 o2
  have m := mn_is MCu_ok (madd_is h (mpl_sh (c := MCu) (n := 2) (by decide) fun i => if i = 0 then (2 : ℤ) ^ 50 - (P.un + P.cc) else 2 ^ 50 - P.vn))
  have b := Is_le m o1 hx
  have b2 := Nat.le_of_ble_eq_true o2
  have s : (2 : ℝ) ^ MCu.s = 2 ^ 44 := rfl
  rw [s] at b
  have b3 := b.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 b2) (by positivity : (0 : ℝ) ≤ 2 ^ 44))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at b3
  have b4 := (abs_le.1 b3).1
  have p : (0 : ℝ) < 2 ^ 44 := by positivity
  rw [neg_le_iff_add_nonneg] at b4
  have b5 := mul_nonneg p.le b4
  simp only [if_true, one_ne_zero, if_false, pow_zero, pow_one, mul_one, zero_add] at b5
  push_cast at b5
  have e2 : (2 : ℝ) ^ 44 * (f x + (2 ^ 50 - (P.un + P.cc) + (2 ^ 50 - P.vn) * x) / 2 ^ 44 + P.cc / 2 ^ 44) = 2 ^ 44 * f x + (2 ^ 50 - P.un) + (2 ^ 50 - P.vn) * x := by field_simp; ring
  norm_num at b5 e2 ⊢
  linarith

/-- cost of the kinetic share at the radius `a / (c 2^60)`, times `xn / xd` -/
def kinC (A0 an a c xn xd : ℕ) : ℕ := cd (Nat.mul (Nat.mul a (Nat.add (Nat.add (Nat.mul (Nat.mul an an) A0) (Nat.pow 2 40)) (Nat.mul (Nat.pow 2 21) an))) xn) (Nat.mul (Nat.mul (Nat.mul c (Nat.pow 2 37)) an) xd)
lemma kinC_ge {A0 an a c xn xd : ℕ} (h1 : 0 < an) (h2 : 0 < c) (h3 : 0 < xd) {r : ℝ} (hr : r * (c * 2 ^ 60) ≤ a) :
    2 ^ 44 * ((xn : ℝ) / xd * (r * ((an : ℝ) / 2 ^ 20 * (A0 / 2) + 1 / (2 * ((an : ℝ) / 2 ^ 20)) + 1))) ≤ kinC A0 an a c xn xd := by
  have a0 : (0 : ℝ) < an := by exact_mod_cast h1
  have c0 : (0 : ℝ) < c := by exact_mod_cast h2
  have d0 : (0 : ℝ) < xd := by exact_mod_cast h3
  have h := cd_ge (a := a * (an * an * A0 + 2 ^ 40 + 2 ^ 21 * an) * xn) (b := c * 2 ^ 37 * an * xd) (by positivity)
  refine le_trans ?_ h
  have r1 : r ≤ a / (c * 2 ^ 60) := by rw [le_div_iff₀ (by positivity)]; exact hr
  have F : 0 ≤ (an : ℝ) / 2 ^ 20 * (A0 / 2) + 1 / (2 * ((an : ℝ) / 2 ^ 20)) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r1 F) (show 0 ≤ (xn : ℝ) / xd by positivity)) (show (0 : ℝ) ≤ 2 ^ 44 by positivity)
  refine this.trans (le_of_eq ?_)
  push_cast; field_simp; ring

/-- value of the point charge: `T ≤ a/c`, `|T-1| ≥ b/c` -/
def awC (Y a b c : ℕ) : ℕ := cd (Nat.mul Y (Nat.mul a a)) (Nat.mul c b)
lemma awC_ge {Y a b c : ℕ} (hb : 0 < b) (hc : 0 < c) {T : ℝ} (T0 : 0 < T) (h1 : T ≤ a / c) (h2 : (b : ℝ) / c ≤ |T - 1|) : 2 ^ 44 * ((Y : ℝ) / 2 ^ 43 / 2 * (T ^ 2 / |T - 1|)) ≤ awC Y a b c := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h := cd_ge (a := Y * (a * a)) (b := c * b) (by positivity)
  refine le_trans ?_ h
  have : T ^ 2 / |T - 1| ≤ (a / c) ^ 2 / (b / c) := div_le_div₀ (by positivity) (pow_le_pow_left₀ T0.le h1 2) (by positivity) h2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)).trans (le_of_eq ?_)
  push_cast; field_simp


/-- number `V` with `v ≤ V / 2^44`: ratio of the smaller to the larger radius -/
def vV (C : CI) : ℕ := Bool.rec (motive := fun _ => ℕ) (cd (Nat.mul C.h (Nat.pow 2 88)) (Nat.mul (Nat.sub C.t 1) (Nat.sub C.h 1))) (Nat.succ C.t) C.inn
def qQ (C : CI) : ℕ := cd (Nat.mul (vV C) (vV C)) (Nat.pow 2 44)
/-- cost of the point charge at both ends -/
def cst0 (A0 Y : ℕ) (C : CI) (P : PD) : ℕ := Bool.rec (motive := fun _ => ℕ)
  (Bool.rec (motive := fun _ => ℕ) (awC Y (Nat.succ C.t) (Nat.sub (Nat.sub C.t 1) (Nat.pow 2 44)) (Nat.pow 2 44)) (awC Y (Nat.succ C.t) (Nat.sub (Nat.pow 2 44) (Nat.succ C.t)) (Nat.pow 2 44)) C.inn) (kinC A0 P.an (Nat.succ C.p) 1 1 1) P.kin
def cst1 (A0 Y : ℕ) (C : CI) (P : PD) : ℕ := Bool.rec (motive := fun _ => ℕ)
  (Bool.rec (motive := fun _ => ℕ) (awC Y (Nat.mul (Nat.succ C.t) (Nat.sub C.h 1)) (Nat.sub (Nat.mul (Nat.sub C.t 1) (Nat.sub C.h 1)) (Nat.mul C.h (Nat.pow 2 44))) (Nat.mul C.h (Nat.pow 2 44)))
    (awC Y (Nat.mul (Nat.succ C.t) (Nat.sub C.h 1)) (Nat.sub (Nat.mul C.h (Nat.pow 2 44)) (Nat.mul (Nat.succ C.t) (Nat.sub C.h 1))) (Nat.mul C.h (Nat.pow 2 44))) C.inn) (kinC A0 P.an (Nat.mul (Nat.succ C.p) (Nat.sub C.h 1)) C.h 1 1) P.kin
/-- the cell lies on one side of the charge -/
def sideB (C : CI) : Bool := Bool.rec (motive := fun _ => Bool) (Nat.blt (Nat.mul C.h (Nat.pow 2 44)) (Nat.mul (Nat.sub C.t 1) (Nat.sub C.h 1))) (Nat.blt (Nat.succ C.t) (Nat.pow 2 44)) C.inn
/-- **check of the penalties of a cell** -/
def penB (m L K Y : ℕ) (C : CI) (m5 : MD) (bl : List ℕ) (P : PD) : Bool :=
  and (linB m5 P) (and (allN (Nat.ble 1) bl) (and (Nat.beq (lenN bl) (L + 1 - m)) (and (Nat.ble 1 P.Gn) (and (sideB C) (and (Nat.blt (qQ C) (Nat.pow 2 44)) (and (Nat.blt (vV C) (Nat.pow 2 44)) (and (Nat.ble 2 C.h) (and (Nat.beq (lsB P.ds (L + 2 - m)) K)
    (and (Nat.ble (sgF Y (vV C) (qQ C) L bl m (tgB (qQ C) P.ds (L + 2 - m)) 0) P.Gn) (and (or (not P.kin) (and (Nat.ble 1 P.an) (Nat.ble (Nat.mul P.an (Nat.succ C.p)) (Nat.pow 2 80))))
    (and (Nat.ble (P.Gn + 2 ^ 50 + cst0 ((L + 1) * (L + 2)) Y C P) ((L + 1) * (L + 2) * 2 ^ 43 + P.un)) (Nat.ble (P.Gn + P.vn + cst1 ((L + 1) * (L + 2)) Y C P) ((L + 1) * (L + 2) * 2 ^ 43 + P.un)))))))))))))

/-- the coefficients of the penalties -/
def btF (bl : List ℕ) (m l : ℕ) : ℝ := if nlt bl (l - m) = 0 then 1 else nlt bl (l - m) / 2 ^ 34

set_option maxHeartbeats 1600000 in
theorem penB_is {m L K Y : ℕ} {C : CI} {m5 : MD} {bl : List ℕ} {P : PD} (mL : m ≤ L) (ck : penB m L K Y C m5 bl P = true) (hK : L + 2 ≤ K) {f : ℝ → ℝ} (h5 : MCu.Is f m5) (hY : 0 < Y) {ρ : ℝ} (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1)
    (ht : |2 ^ 44 * (ρ / (Y / 2 ^ 43)) - C.t| ≤ 1) {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) (hW : f x ≤ (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h))) :
    0 < ρ * (1 + x / C.h) ∧ ρ * (1 + x / C.h) ≠ Y / 2 ^ 43 ∧ (∀ l, 0 < btF bl m l) ∧
      (C.inn = true → ρ * (1 + x / C.h) < Y / 2 ^ 43 ∧ ρ * (1 + x / C.h) / (Y / 2 ^ 43) ≤ vV C / 2 ^ 44) ∧ (C.inn = false → Y / 2 ^ 43 < ρ * (1 + x / C.h) ∧ Y / 2 ^ 43 / (ρ * (1 + x / C.h)) ≤ vV C / 2 ^ 44) ∧
      (vV C : ℝ) / 2 ^ 44 < 1 ∧ HR.Sg m L K (btF bl m) (Y / 2 ^ 43) (vV C / 2 ^ 44) ≤ P.Gn / 2 ^ 44 ∧ (0 : ℝ) < P.Gn / 2 ^ 44 ∧ HR.Gty L (ρ * (1 + x / C.h)) (Y / 2 ^ 43) (W (ρ * (1 + x / C.h))) (P.Gn / 2 ^ 44) := by
  unfold penB at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := ck
  have h2 : 2 ≤ C.h := Nat.le_of_ble_eq_true k8
  have nb := Nat.eq_of_beq_eq_true k3
  have G1 : (1 : ℝ) ≤ P.Gn := by exact_mod_cast Nat.le_of_ble_eq_true k4
  have h2' : (2 : ℝ) ≤ C.h := by exact_mod_cast h2
  have hh : (0 : ℝ) < C.h := by linarith
  have hs1 : ((C.h - 1 : ℕ) : ℝ) = C.h - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have Y0 : (0 : ℝ) < Y := by exact_mod_cast hY
  set y : ℝ := Y / 2 ^ 43 with hy
  have y0 : 0 < y := by rw [hy]; positivity
  set T : ℝ := ρ / y with hT
  have T0 : 0 < T := by positivity
  have ry : ρ = T * y := by rw [hT]; field_simp
  obtain ⟨x0, x1⟩ := hx
  have xh : -(1 / 2 : ℝ) ≤ x / C.h := by rw [le_div_iff₀ hh]; nlinarith
  have xh' : x / C.h ≤ 0 := div_nonpos_of_nonpos_of_nonneg x1 hh.le
  have hi : 0 < 1 / (C.h : ℝ) ∧ 1 / (C.h : ℝ) ≤ 1 / 2 := ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h2'⟩
  have r0 : 0 < ρ * (1 + x / C.h) := mul_pos hρ (by linarith)
  have t1 : T * 2 ^ 44 ≤ C.t + 1 := by have := (abs_le.1 ht).2; linarith
  have t2 : (C.t : ℝ) - 1 ≤ T * 2 ^ 44 := by have := (abs_le.1 ht).1; linarith
  have p1 : ρ * 2 ^ 60 ≤ C.p + 1 := by have := (abs_le.1 hp).2; linarith
  set T1 : ℝ := T * (1 - 1 / C.h) with hT1
  have T1p : 0 < T1 := mul_pos T0 (by linarith)
  have rT : ρ * (1 + x / C.h) / y = (1 + x) * T + (-x) * T1 := by rw [ry, hT1]; field_simp; ring
  have s0 : 0 ≤ 1 + x := by linarith
  have s1 : 0 ≤ -x := by linarith
  have V44 : (vV C : ℝ) < 2 ^ 44 := by exact_mod_cast (show vV C < 2 ^ 44 from Nat.le_of_ble_eq_true k7)
  have p44 : (0 : ℝ) < 2 ^ 44 := by positivity
  have v1 : (vV C : ℝ) / 2 ^ 44 < 1 := by rw [div_lt_one p44]; exact V44
  have np44 : 0 < Nat.pow 2 44 := Nat.pow_pos (by norm_num)
  have c44 : ((Nat.pow 2 44 : ℕ) : ℝ) = 2 ^ 44 := by rw [Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]
  have ta : T ≤ ((Nat.succ C.t : ℕ) : ℝ) / ((Nat.pow 2 44 : ℕ) : ℝ) := by rw [c44, le_div_iff₀ p44, Nat.cast_succ]; exact t1
  -- position relative to the charge
  have side : (C.inn = true → T < 1 ∧ T ≤ vV C / 2 ^ 44) ∧ (C.inn = false → 1 < T1 ∧ (1 : ℕ) ≤ C.t ∧ (C.h * 2 ^ 44 : ℝ) < (C.t - 1) * (C.h - 1) ∧ 1 / T1 ≤ vV C / 2 ^ 44) := by
    constructor
    · intro e
      have : C.t + 1 < 2 ^ 44 := by have := k5; unfold sideB at this; rw [e] at this; exact Nat.le_of_ble_eq_true this
      have a : ((C.t : ℝ) + 1) < 2 ^ 44 := by exact_mod_cast this
      have b : vV C = C.t + 1 := by unfold vV; rw [e]
      have c : T ≤ (C.t + 1) / 2 ^ 44 := by rw [le_div_iff₀ p44]; exact t1
      exact ⟨c.trans_lt (by rw [div_lt_one p44]; exact a), by rw [b]; push_cast; exact c⟩
    · intro e
      have a : C.h * 2 ^ 44 < (C.t - 1) * (C.h - 1) := by have := k5; unfold sideB at this; rw [e] at this; exact Nat.le_of_ble_eq_true this
      have ct : 1 ≤ C.t := by
        by_contra q
        have : C.t - 1 = 0 := by omega
        rw [this, zero_mul] at a; exact absurd a (Nat.not_lt_zero _)
      have a' : (C.h * 2 ^ 44 : ℝ) < (C.t - 1) * (C.h - 1) := by
        have := (Nat.cast_lt (α := ℝ)).2 a
        rw [Nat.cast_mul, Nat.cast_mul, hs1, Nat.cast_sub ct] at this
        norm_num at this ⊢; exact this
      have hm : (0 : ℝ) < C.h - 1 := by linarith
      have q : (C.t - 1) * (C.h - 1) ≤ T1 * (C.h * 2 ^ 44) := by
        have : T1 * (C.h * 2 ^ 44) = T * 2 ^ 44 * (C.h - 1) := by rw [hT1]; field_simp
        rw [this]; exact mul_le_mul_of_nonneg_right t2 hm.le
      have pz : (0 : ℝ) < (C.t - 1) * (C.h - 1) := lt_trans (by positivity) a'
      refine ⟨?_, ct, a', ?_⟩
      · have : (C.h * 2 ^ 44 : ℝ) * 1 < (C.h * 2 ^ 44) * T1 := by linarith
        exact lt_of_mul_lt_mul_left this (by positivity)
      · have b : vV C = cd (C.h * 2 ^ 88) ((C.t - 1) * (C.h - 1)) := by unfold vV; rw [e]; rfl
        have g := cd_ge (a := C.h * 2 ^ 88) (b := (C.t - 1) * (C.h - 1)) (lt_of_le_of_lt (Nat.zero_le _) a)
        rw [← b, Nat.cast_mul, Nat.cast_mul, hs1, Nat.cast_sub ct] at g
        push_cast at g
        rw [le_div_iff₀ p44]
        refine le_trans ?_ g
        have : 1 / T1 ≤ (C.h * 2 ^ 44) / ((C.t - 1) * (C.h - 1)) := by
          rw [div_le_div_iff₀ T1p pz]; linarith
        refine (mul_le_mul_of_nonneg_right this p44.le).trans (le_of_eq ?_)
        field_simp; norm_num
  have v0 : (0 : ℝ) ≤ vV C / 2 ^ 44 := by positivity
  have qv : ((vV C : ℝ) / 2 ^ 44) ^ 2 ≤ (qQ C : ℝ) / 2 ^ 44 := by rw [pow_two]; exact up_mul v0 le_rfl le_rfl
  have Q44 : qQ C < 2 ^ 44 := Nat.le_of_ble_eq_true k6
  have bn : ∀ i < L + 1 - m, 0 < nlt bl i := fun i hi => Nat.le_of_ble_eq_true (allN_is bl k2 i (by omega))
  have bp : ∀ l, 0 < btF bl m l := fun l => by
    unfold btF
    split_ifs with q
    · exact one_pos
    · have : 0 < nlt bl (l - m) := Nat.pos_of_ne_zero q
      positivity
  have xT : (1 + x) * T + (-x) * T1 ≤ T ∧ T1 ≤ (1 + x) * T + (-x) * T1 := by
    have : T1 ≤ T := mul_le_of_le_one_right T0.le (by linarith)
    constructor <;> nlinarith
  have Sg1 : HR.Sg m L K (btF bl m) (Y / 2 ^ 43) (vV C / 2 ^ 44) ≤ P.Gn / 2 ^ 44 := by
    have tb := tgB_ge (q := ((vV C : ℝ) / 2 ^ 44) ^ 2) (by positivity) qv Q44 P.ds (L + 2 - m)
    rw [Nat.eq_of_beq_eq_true k9] at tb
    have g := sgF_ge (Y := Y) (m := m) v0 le_rfl qv Q44 hK (by omega) (L + 1 - m) (nlt bl) m (tgB (qQ C) P.ds (L + 2 - m)) 0 (by omega) le_rfl bn tb (btF bl m) (fun k a b => absurd b (by omega))
      (fun i hi => by unfold btF; rw [Nat.add_sub_cancel_left, if_neg (bn i hi).ne']) (by simp)
    have e : bl = lst (L + 1 - m) (nlt bl) := by conv_lhs => rw [list_lst bl, nb]
    rw [← e] at g
    exact g.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_ble_eq_true k10)) p44.le)
  have lin := linB_is h5 k1 (x := x) (abs_le.2 ⟨x0, x1.trans zero_le_one⟩)
  have n0 : (P.Gn : ℝ) + 2 ^ 50 + (cst0 ((L + 1) * (L + 2)) Y C P : ℕ) ≤ ((L : ℝ) + 1) * (L + 2) * 2 ^ 43 + P.un := by exact_mod_cast Nat.le_of_ble_eq_true k12
  have n1 : (P.Gn : ℝ) + P.vn + (cst1 ((L + 1) * (L + 2)) Y C P : ℕ) ≤ ((L : ℝ) + 1) * (L + 2) * 2 ^ 43 + P.un := by exact_mod_cast Nat.le_of_ble_eq_true k13
  -- the common part: a cost `c x` below the interpolation of the ends
  have fin : ∀ c : ℝ, 2 ^ 44 * c ≤ (1 + x) * (cst0 ((L + 1) * (L + 2)) Y C P : ℕ) + (-x) * (cst1 ((L + 1) * (L + 2)) Y C P : ℕ) →
      (P.Gn : ℝ) / 2 ^ 44 ≤ (L + 1) * (L + 2) / 2 + (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)) - c := fun c hc => by
    rw [div_le_iff₀ p44]
    have w := mul_le_mul_of_nonneg_left hW p44.le
    have m0 := mul_le_mul_of_nonneg_left n0 s0
    have m1 := mul_le_mul_of_nonneg_left n1 s1
    have e : ((L + 1) * (L + 2) / 2 + (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)) - c) * 2 ^ 44 = ((L : ℝ) + 1) * (L + 2) * 2 ^ 43 + 2 ^ 44 * ((ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h))) - 2 ^ 44 * c := by ring
    rw [e]
    nlinarith
  refine ⟨r0, ?_, bp, fun e => ?_, fun e => ?_, v1, Sg1, by positivity, ?_⟩
  · intro q
    have : ρ * (1 + x / C.h) / y = 1 := by rw [q, div_self y0.ne']
    rw [rT] at this
    cases e : C.inn
    · have := (side.2 e).1; linarith [xT.2]
    · have := (side.1 e).1; linarith [xT.1]
  · have := side.1 e
    refine ⟨?_, by rw [rT]; linarith [xT.1]⟩
    have q : ρ * (1 + x / C.h) / y < 1 := by rw [rT]; linarith [xT.1]
    exact (div_lt_one y0).1 q
  · have := side.2 e
    have q : 1 < ρ * (1 + x / C.h) / y := by rw [rT]; linarith [xT.2]
    refine ⟨(one_lt_div y0).1 q, ?_⟩
    have : y / (ρ * (1 + x / C.h)) = 1 / (ρ * (1 + x / C.h) / y) := by rw [one_div_div]
    rw [this, rT]
    exact (one_div_le_one_div_of_le T1p xT.2).trans (side.2 e).2.2.2
  · cases kk : P.kin
    · left
      refine fin _ ?_
      have e : (ρ * (1 + x / C.h)) ^ 2 / (2 * |ρ * (1 + x / C.h) - y|) = y / 2 * (((1 + x) * T + (-x) * T1) ^ 2 / |(1 + x) * T + (-x) * T1 - 1|) := by
        have q : ρ * (1 + x / C.h) = ((1 + x) * T + (-x) * T1) * y := by rw [← rT]; field_simp
        have q2 : ρ * (1 + x / C.h) - y = ((1 + x) * T + (-x) * T1 - 1) * y := by rw [q]; ring
        rw [q2, abs_mul, abs_of_pos y0, q]
        field_simp
      have cv := HR.tt_cvx (T0 := T) (T1 := T1) (by
        cases e : C.inn
        · exact Or.inr ⟨(side.2 e).1.trans_le (mul_le_of_le_one_right T0.le (by linarith)), (side.2 e).1⟩
        · exact Or.inl ⟨(side.1 e).1, lt_of_le_of_lt (mul_le_of_le_one_right T0.le (by linarith)) (side.1 e).1⟩) s0 s1 (by ring)
      have c0 : 2 ^ 44 * (y / 2 * (T ^ 2 / |T - 1|)) ≤ (cst0 ((L + 1) * (L + 2)) Y C P : ℕ) := by
        unfold cst0; rw [kk]
        cases e : C.inn
        · obtain ⟨a1, a2, a3, -⟩ := side.2 e
          have tb : (2 : ℝ) ^ 44 < C.t - 1 := by nlinarith
          have tb' : 2 ^ 44 < C.t - 1 := by have : ((2 ^ 44 : ℕ) : ℝ) < ((C.t - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub a2, Nat.cast_pow]; norm_num at tb ⊢; exact tb
                                            exact_mod_cast this
          refine awC_ge (Nat.sub_pos_of_lt tb') np44 T0 ta ?_
          have T1' : 1 < T := a1.trans_le (mul_le_of_le_one_right T0.le (by linarith))
          show (((C.t - 1 - 2 ^ 44 : ℕ)) : ℝ) / ((2 ^ 44 : ℕ) : ℝ) ≤ _
          rw [abs_of_pos (by linarith), Nat.cast_sub tb'.le, Nat.cast_sub a2, div_le_iff₀ (by positivity)]
          push_cast; linarith
        · obtain ⟨a1, -⟩ := side.1 e
          have lt : C.t + 1 < 2 ^ 44 := by have := k5; unfold sideB at this; rw [e] at this; exact Nat.le_of_ble_eq_true this
          refine awC_ge (Nat.sub_pos_of_lt lt) np44 T0 ta ?_
          show (((2 ^ 44 - (C.t + 1) : ℕ)) : ℝ) / ((2 ^ 44 : ℕ) : ℝ) ≤ _
          rw [abs_of_neg (by linarith), Nat.cast_sub lt.le, div_le_iff₀ (by positivity)]
          push_cast; linarith
      have c1 : 2 ^ 44 * (y / 2 * (T1 ^ 2 / |T1 - 1|)) ≤ (cst1 ((L + 1) * (L + 2)) Y C P : ℕ) := by
        unfold cst1; rw [kk]
        have hc : (0 : ℝ) < C.h * 2 ^ 44 := by positivity
        have e1 : T1 * (C.h * 2 ^ 44) = T * 2 ^ 44 * (C.h - 1) := by rw [hT1]; field_simp
        have hm : (0 : ℝ) < C.h - 1 := by linarith
        have up : T1 * (C.h * 2 ^ 44) ≤ (C.t + 1) * (C.h - 1) := by rw [e1]; exact mul_le_mul_of_nonneg_right t1 hm.le
        have hp0 : 0 < C.h * 2 ^ 44 := Nat.mul_pos (by omega) (by positivity)
        cases e : C.inn
        · obtain ⟨a1, a2, a3, -⟩ := side.2 e
          have lt : C.h * 2 ^ 44 < (C.t - 1) * (C.h - 1) := by have := k5; unfold sideB at this; rw [e] at this; exact Nat.le_of_ble_eq_true this
          refine awC_ge (Nat.sub_pos_of_lt lt) hp0 T1p ?_ ?_
          · show T1 ≤ (((C.t + 1) * (C.h - 1) : ℕ) : ℝ) / ((C.h * 2 ^ 44 : ℕ) : ℝ)
            rw [le_div_iff₀ (by exact_mod_cast hp0), Nat.cast_mul (C.t + 1), hs1]; push_cast; linarith [up]
          · show ((((C.t - 1) * (C.h - 1) - C.h * 2 ^ 44 : ℕ)) : ℝ) / ((C.h * 2 ^ 44 : ℕ) : ℝ) ≤ _
            rw [abs_of_pos (by linarith), Nat.cast_sub lt.le, div_le_iff₀ (by exact_mod_cast hp0), Nat.cast_mul, hs1, Nat.cast_sub a2]
            push_cast
            have : ((C.t : ℝ) - 1) * (C.h - 1) ≤ T1 * (C.h * 2 ^ 44) := by rw [e1]; exact mul_le_mul_of_nonneg_right t2 hm.le
            linarith
        · obtain ⟨a1, -⟩ := side.1 e
          have lt0 : C.t + 1 < 2 ^ 44 := by have := k5; unfold sideB at this; rw [e] at this; exact Nat.le_of_ble_eq_true this
          have lt : (C.t + 1) * (C.h - 1) < C.h * 2 ^ 44 := by
            calc (C.t + 1) * (C.h - 1) ≤ 2 ^ 44 * (C.h - 1) := Nat.mul_le_mul_right _ lt0.le
              _ < 2 ^ 44 * C.h := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
              _ = _ := Nat.mul_comm _ _
          refine awC_ge (Nat.sub_pos_of_lt lt) hp0 T1p ?_ ?_
          · show T1 ≤ (((C.t + 1) * (C.h - 1) : ℕ) : ℝ) / ((C.h * 2 ^ 44 : ℕ) : ℝ)
            rw [le_div_iff₀ (by exact_mod_cast hp0), Nat.cast_mul (C.t + 1), hs1]; push_cast; linarith [up]
          · have T11 : T1 < 1 := lt_of_le_of_lt (mul_le_of_le_one_right T0.le (by linarith)) a1
            show (((C.h * 2 ^ 44 - (C.t + 1) * (C.h - 1) : ℕ)) : ℝ) / ((C.h * 2 ^ 44 : ℕ) : ℝ) ≤ _
            rw [abs_of_neg (by linarith), Nat.cast_sub lt.le, div_le_iff₀ (by exact_mod_cast hp0), Nat.cast_mul ((C.t + 1)), hs1]
            push_cast; linarith
      rw [e]
      have m0 := mul_le_mul_of_nonneg_left c0 s0
      have m1 := mul_le_mul_of_nonneg_left c1 s1
      have mc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cv (show 0 ≤ y / 2 by positivity)) p44.le
      refine mc.trans (le_trans (le_of_eq ?_) (add_le_add m0 m1))
      ring
    · right
      have k11' : (Nat.ble 1 P.an && Nat.ble (Nat.mul P.an (Nat.succ C.p)) (Nat.pow 2 80)) = true := by have := k11; rw [kk] at this; exact this
      obtain ⟨q1, q2⟩ := (Bool.and_eq_true_iff).1 k11'
      have a1 : 0 < P.an := Nat.le_of_ble_eq_true q1
      have a0 : (0 : ℝ) < P.an := by exact_mod_cast a1
      have a2 : (P.an : ℝ) * (C.p + 1) ≤ 2 ^ 80 := by exact_mod_cast (show P.an * (C.p + 1) ≤ 2 ^ 80 from Nat.le_of_ble_eq_true q2)
      have rle : ρ * (1 + x / C.h) ≤ ρ := mul_le_of_le_one_right hρ.le (by linarith)
      refine ⟨P.an / 2 ^ 20, by positivity, ?_, ?_⟩
      · have : (P.an : ℝ) / 2 ^ 20 * (ρ * (1 + x / C.h)) ≤ P.an / 2 ^ 20 * ((C.p + 1) / 2 ^ 60) := mul_le_mul_of_nonneg_left (rle.trans (by rw [le_div_iff₀ (by positivity)]; exact p1)) (by positivity)
        refine this.trans ?_
        rw [div_mul_div_comm, div_le_one (by positivity)]
        exact a2.trans (le_of_eq (by norm_num))
      · set F : ℝ := (P.an : ℝ) / 2 ^ 20 * ((((L + 1) * (L + 2) : ℕ) : ℝ) / 2) + 1 / (2 * ((P.an : ℝ) / 2 ^ 20)) + 1 with hF
        have g := fin (ρ * (1 + x / C.h) * F) ?_
        · refine g.trans (le_of_eq ?_)
          rw [hF]; push_cast; field_simp; ring
        · have c0 : 2 ^ 44 * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * (ρ * F)) ≤ (cst0 ((L + 1) * (L + 2)) Y C P : ℕ) := by
            unfold cst0; rw [kk]
            exact kinC_ge a1 one_pos one_pos (by push_cast; linarith)
          have c1 : 2 ^ 44 * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * (ρ * (1 - 1 / C.h) * F)) ≤ (cst1 ((L + 1) * (L + 2)) Y C P : ℕ) := by
            unfold cst1; rw [kk]
            refine kinC_ge a1 (by omega) one_pos ?_
            show _ ≤ (((C.p + 1) * (C.h - 1) : ℕ) : ℝ)
            rw [Nat.cast_mul, hs1]; push_cast
            have : ρ * (1 - 1 / (C.h : ℝ)) * (C.h * 2 ^ 60) = ρ * 2 ^ 60 * (C.h - 1) := by field_simp
            rw [this]; exact mul_le_mul_of_nonneg_right p1 (by linarith)
          have m0 := mul_le_mul_of_nonneg_left c0 s0
          have m1 := mul_le_mul_of_nonneg_left c1 s1
          refine le_trans (le_of_eq ?_) (add_le_add m0 m1)
          push_cast; field_simp; ring

end
end PU
#print axioms HR.tt_cvx
#print axioms PU.linB_is
#print axioms PU.penB_is
