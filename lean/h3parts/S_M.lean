import S_L
open Finset

/-! ### the check of the two cells next to the charge -/
namespace PU
open PK
noncomputable section

/-- no penalties, factor `yh / Y` in front of the matrix -/
def nearB (L Y : ℕ) (C : CI) (m5 : MD) (P : PD) : Bool :=
  and (linB m5 P) (and (Nat.blt Y C.yh) (and (Nat.ble 2 C.h) (and (Nat.ble 1 P.an) (and (Nat.ble (Nat.mul (Nat.mul P.an (Nat.succ C.p)) C.yh) (Nat.mul (Nat.pow 2 80) (Nat.sub C.yh Y)))
    (and (Nat.ble (2 ^ 50 + kinC ((L + 1) * (L + 2)) P.an (Nat.succ C.p) 1 C.yh (Nat.sub C.yh Y)) ((L + 1) * (L + 2) * 2 ^ 43 + P.un))
      (Nat.ble (P.vn + kinC ((L + 1) * (L + 2)) P.an (Nat.mul (Nat.succ C.p) (Nat.sub C.h 1)) C.h C.yh (Nat.sub C.yh Y)) ((L + 1) * (L + 2) * 2 ^ 43 + P.un)))))))

theorem nearB_is {L Y : ℕ} {C : CI} {m5 : MD} {P : PD} (ck : nearB L Y C m5 P = true) {f : ℝ → ℝ} (h5 : MCu.Is f m5) (hY : 0 < Y) {ρ : ℝ} (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1)
    {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) (hW : f x ≤ (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h))) :
    0 < ρ * (1 + x / C.h) ∧ ∃ θ α : ℝ, 0 < θ ∧ 0 < α ∧ 1 + θ = C.yh / 2 ^ 43 / (Y / 2 ^ 43) ∧ (1 + 1 / θ) * (α * (ρ * (1 + x / C.h))) ≤ 1 ∧
      0 ≤ (1 - (1 + 1 / θ) * (α * (ρ * (1 + x / C.h)))) * ((L + 1) * (L + 2) / 2) + (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)) - (1 + 1 / θ) * ((ρ * (1 + x / C.h) / α + 2 * (ρ * (1 + x / C.h))) / 2) := by
  unfold nearB at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := ck
  have h2 : 2 ≤ C.h := Nat.le_of_ble_eq_true k3
  have h2' : (2 : ℝ) ≤ C.h := by exact_mod_cast h2
  have hh : (0 : ℝ) < C.h := by linarith
  have hs1 : ((C.h - 1 : ℕ) : ℝ) = C.h - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have Y0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have lt : Y < C.yh := Nat.le_of_ble_eq_true k2
  have lt' : (Y : ℝ) < C.yh := by exact_mod_cast lt
  have dY : ((C.yh - Y : ℕ) : ℝ) = C.yh - Y := Nat.cast_sub lt.le
  have dp : (0 : ℝ) < C.yh - Y := by linarith
  obtain ⟨x0, x1⟩ := hx
  have xh : -(1 / 2 : ℝ) ≤ x / C.h := by rw [le_div_iff₀ hh]; nlinarith
  have xh' : x / C.h ≤ 0 := div_nonpos_of_nonpos_of_nonneg x1 hh.le
  have r0 : 0 < ρ * (1 + x / C.h) := mul_pos hρ (by linarith)
  have p1 : ρ * 2 ^ 60 ≤ C.p + 1 := by have := (abs_le.1 hp).2; linarith
  have p44 : (0 : ℝ) < 2 ^ 44 := by positivity
  have s0 : 0 ≤ 1 + x := by linarith
  have s1 : 0 ≤ -x := by linarith
  have a1 : 0 < P.an := Nat.le_of_ble_eq_true k4
  have a0 : (0 : ℝ) < P.an := by exact_mod_cast a1
  have rle : ρ * (1 + x / C.h) ≤ ρ := mul_le_of_le_one_right hρ.le (by linarith)
  have tX : 1 + 1 / (((C.yh : ℝ) - Y) / Y) = C.yh / (C.yh - Y) := by rw [one_div_div]; field_simp; ring
  have X0 : (0 : ℝ) ≤ C.yh / (C.yh - Y) := by positivity
  have a2 : (P.an : ℝ) * (C.p + 1) * C.yh ≤ 2 ^ 80 * (C.yh - Y) := by
    have := (Nat.cast_le (α := ℝ)).2 (show P.an * (C.p + 1) * C.yh ≤ 2 ^ 80 * (C.yh - Y) from Nat.le_of_ble_eq_true k5)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, dY, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  refine ⟨r0, (C.yh - Y) / Y, P.an / 2 ^ 20, by positivity, by positivity, by field_simp; ring, ?_, ?_⟩
  · rw [tX]
    have q : (P.an : ℝ) / 2 ^ 20 * (ρ * (1 + x / C.h)) ≤ P.an / 2 ^ 20 * ((C.p + 1) / 2 ^ 60) := mul_le_mul_of_nonneg_left (rle.trans (by rw [le_div_iff₀ (by positivity)]; exact p1)) (by positivity)
    refine (mul_le_mul_of_nonneg_left q X0).trans ?_
    have e : (C.yh : ℝ) / (C.yh - Y) * (P.an / 2 ^ 20 * ((C.p + 1) / 2 ^ 60)) = P.an * (C.p + 1) * C.yh / (2 ^ 80 * (C.yh - Y)) := by
      rw [show (2 : ℝ) ^ 80 = 2 ^ 20 * 2 ^ 60 by norm_num]; field_simp
    rw [e, div_le_one (by positivity)]; exact a2
  · rw [tX]
    set F : ℝ := (P.an : ℝ) / 2 ^ 20 * ((((L + 1) * (L + 2) : ℕ) : ℝ) / 2) + 1 / (2 * ((P.an : ℝ) / 2 ^ 20)) + 1 with hF
    set X : ℝ := C.yh / (C.yh - Y) with hX
    have eq : (1 - X * (P.an / 2 ^ 20 * (ρ * (1 + x / C.h)))) * ((L + 1) * (L + 2) / 2) + (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)) - X * ((ρ * (1 + x / C.h) / (P.an / 2 ^ 20) + 2 * (ρ * (1 + x / C.h))) / 2) =
        ((L : ℝ) + 1) * (L + 2) / 2 + (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)) - X * (ρ * (1 + x / C.h) * F) := by rw [hF]; push_cast; field_simp; ring
    rw [eq]
    have c0 := kinC_ge (A0 := (L + 1) * (L + 2)) (a := C.p + 1) (c := 1) (xn := C.yh) (xd := C.yh - Y) a1 one_pos (Nat.sub_pos_of_lt lt) (r := ρ) (by push_cast; linarith)
    have c1 := kinC_ge (A0 := (L + 1) * (L + 2)) (a := (C.p + 1) * (C.h - 1)) (c := C.h) (xn := C.yh) (xd := C.yh - Y) a1 (by omega) (Nat.sub_pos_of_lt lt) (r := ρ * (1 - 1 / C.h)) (by
      rw [Nat.cast_mul, hs1]; push_cast
      have : ρ * (1 - 1 / (C.h : ℝ)) * (C.h * 2 ^ 60) = ρ * 2 ^ 60 * (C.h - 1) := by field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right p1 (by linarith))
    rw [dY, ← hX, ← hF] at c0 c1
    have lin := linB_is h5 k1 (x := x) (abs_le.2 ⟨x0, x1.trans zero_le_one⟩)
    have n0 : (2 : ℝ) ^ 50 + (kinC ((L + 1) * (L + 2)) P.an (C.p + 1) 1 C.yh (C.yh - Y) : ℕ) ≤ ((L : ℝ) + 1) * (L + 2) * 2 ^ 43 + P.un := by exact_mod_cast Nat.le_of_ble_eq_true k6
    have n1 : (P.vn : ℝ) + (kinC ((L + 1) * (L + 2)) P.an ((C.p + 1) * (C.h - 1)) C.h C.yh (C.yh - Y) : ℕ) ≤ ((L : ℝ) + 1) * (L + 2) * 2 ^ 43 + P.un := by exact_mod_cast Nat.le_of_ble_eq_true k7
    have w := mul_le_mul_of_nonneg_left hW p44.le
    have m0 := mul_le_mul_of_nonneg_left (add_le_add_left c0 (2 ^ 50 : ℝ)) s0
    have m1 := mul_le_mul_of_nonneg_left (add_le_add_left c1 (P.vn : ℝ)) s1
    have m2 := mul_le_mul_of_nonneg_left n0 s0
    have m3 := mul_le_mul_of_nonneg_left n1 s1
    have rx : ρ * (1 + x / C.h) = (1 + x) * ρ + (-x) * (ρ * (1 - 1 / C.h)) := by field_simp; ring
    refine le_of_mul_le_mul_left ?_ p44
    rw [mul_zero]
    have e2 : (2 : ℝ) ^ 44 * (((L : ℝ) + 1) * (L + 2) / 2 + (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h)) - X * (ρ * (1 + x / C.h) * F)) =
        ((L : ℝ) + 1) * (L + 2) * 2 ^ 43 + 2 ^ 44 * ((ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h))) - ((1 + x) * (2 ^ 44 * (X * (ρ * F))) + (-x) * (2 ^ 44 * (X * (ρ * (1 - 1 / C.h) * F)))) := by
      have : X * (ρ * (1 + x / C.h) * F) = (1 + x) * (X * (ρ * F)) + (-x) * (X * (ρ * (1 - 1 / C.h) * F)) := by rw [rx]; ring
      rw [this]; ring
    rw [e2]
    clear_value X F
    nlinarith

end
end PU
#print axioms PU.nearB_is
