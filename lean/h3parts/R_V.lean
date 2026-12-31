import R_U
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### the high angular momenta are paid by the penalties: pointwise inequality in every cell -/
namespace PU
open PK HR
noncomputable section

/-- power that carries the penalty of degree `l` -/
def pw (L : ℕ) (y r : ℝ) (l : ℕ) : ℝ := if r ≤ y then y / 2 * (r / y) ^ (L - l + 6) else y / 2 * (r / y) * (r / y)⁻¹ ^ (L - l + 1)
lemma pw_nn {L : ℕ} {y r : ℝ} (hy : 0 < y) (hr : 0 < r) (l : ℕ) : 0 ≤ pw L y r l := by unfold pw; split_ifs <;> positivity

/-- the function of the test for the high degrees is a lower bound of the potential -/
lemma f5_le {D : RD} {R R' : OR} (ag : Agr R' R) {C : CI} {m L : ℕ} {y ρ x r : ℝ} (e : r = ρ * (1 + x / C.h)) (r0 : 0 < r)
    (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * D.R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * D.R2 r)) (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (D.q2 r / √3)))
    (hW : C.fL R' m L ρ (ρ / y) 3 x ≤ r ^ 2 * D.W r) : C.fL R' m L ρ (ρ / y) 5 x ≤ r ^ 2 * D.Wl r := by
  have h := Wl_ge D (r := r) (hR1 r r0) (hR2 r r0) (hq2 r r0) rfl
  refine le_trans ?_ h
  have e5 : C.fL R' m L ρ (ρ / y) 5 x = C.fL R' m L ρ (ρ / y) 3 x - cc1 * (R'.A (ρ * (1 + x / C.h)) 0 ^ 2 + R'.A (ρ * (1 + x / C.h)) 1 ^ 2) - 1 / 2 * R'.B (ρ * (1 + x / C.h)) 0 ^ 2 := rfl
  rw [e5, ← e, ag.A, ag.A, ag.B]
  linarith

/-- penalties of one sector at one radius -/
lemma pen_m {m L K Y : ℕ} {C : CI} {m5 : MD} {bl : List ℕ} {P : PD} (mL : m ≤ L) (ck : penB m L K Y C m5 bl P = true) (hK : L + 2 ≤ K) {f : ℝ → ℝ} (h5 : MCu.Is f m5) (hY : 0 < Y) {ρ : ℝ} (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1)
    (ht : |2 ^ 44 * (ρ / (Y / 2 ^ 43)) - C.t| ≤ 1) {W : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) (hW : f x ≤ (ρ * (1 + x / C.h)) ^ 2 * W (ρ * (1 + x / C.h))) {b : ℕ → ℝ}
    (hb : ∀ l ∈ Finset.Icc m L, b l = nlt bl (l - m) / 2 ^ 34 * pw L (Y / 2 ^ 43) (ρ * (1 + x / C.h)) l / (ρ * (1 + x / C.h)) ^ 2) :
    0 < ρ * (1 + x / C.h) ∧ ρ * (1 + x / C.h) ≠ Y / 2 ^ 43 ∧ ∃ (v Gl : ℝ) (β : ℕ → ℝ), v < 1 ∧ (∀ l, 0 < β l) ∧ Pform m L (ρ * (1 + x / C.h)) (Y / 2 ^ 43) v b β ∧ Sg m L K β (Y / 2 ^ 43) v ≤ Gl ∧ 0 < Gl ∧
      Gty L (ρ * (1 + x / C.h)) (Y / 2 ^ 43) (W (ρ * (1 + x / C.h))) Gl := by
  obtain ⟨r0, ne, q1, q2, q3, q4, q5, q6, q7⟩ := penB_is mL ck hK h5 hY hρ hp ht hx hW
  unfold penB at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨_, k2, k3, _⟩ := ck
  have nb := Nat.eq_of_beq_eq_true k3
  set r := ρ * (1 + x / C.h) with hr
  have r2 : r ^ 2 ≠ 0 := by positivity
  have eb : ∀ l ∈ Finset.Icc m L, r ^ 2 * b l = btF bl m l * pw L (Y / 2 ^ 43) r l := fun l hl => by
    have hl' := Finset.mem_Icc.1 hl
    have p := Nat.le_of_ble_eq_true (allN_is bl k2 (l - m) (by omega))
    rw [hb l hl]; unfold btF; rw [if_neg (by omega)]; field_simp
  refine ⟨r0, ne, vV C / 2 ^ 44, P.Gn / 2 ^ 44, btF bl m, q4, q1, ?_, q5, q6, q7⟩
  cases hi : C.inn with
  | true =>
    obtain ⟨a1, a2⟩ := q2 hi
    refine Or.inl ⟨a1, a2, fun l hl => ?_⟩
    rw [eb l hl]; unfold pw; rw [if_pos a1.le]
  | false =>
    obtain ⟨a1, a2⟩ := q3 hi
    refine Or.inr ⟨a1, a2, fun l hl => ?_⟩
    rw [eb l hl]; unfold pw; rw [if_neg (not_le.2 a1)]

/-- **a cell with penalties** -/
theorem den_pen {D : RD} {F : HR.Fs} (h : F.C1) (su : HasCompactSupport F.u) {L K Y : ℕ} (hL : 2 ≤ L) (hK : L + 2 ≤ K) (hY : 0 < Y) {C : CI} {ρ : ℝ} (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1) (ht : |2 ^ 44 * (ρ / (Y / 2 ^ 43)) - C.t| ≤ 1)
    {r : ℝ} (ka : D.ka r = 1) (hg : D.g r = gp L r (Y / 2 ^ 43)) (hl : D.lam r = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) (er : r = ρ * (1 + x / C.h)) {bl : ℕ → List ℕ} {P : ℕ → PD} {m5 : ℕ → MD} {f : ℕ → ℝ → ℝ} (h5 : ∀ m ≤ L, MCu.Is (f m) (m5 m))
    (ck : ∀ m ≤ L, penB m L K Y C (m5 m) (bl m) (P m) = true) (hW : ∀ m ≤ L, f m x ≤ r ^ 2 * D.Wl r) (hb : ∀ m ≤ L, ∀ l ∈ Finset.Icc m L, D.b r m l = nlt (bl m) (l - m) / 2 ^ 34 * pw L (Y / 2 ^ 43) r l / r ^ 2) :
    ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
  have y0 : (0 : ℝ) < Y / 2 ^ 43 := div_pos (by exact_mod_cast hY) (by positivity)
  have H := fun m (hm : m ≤ L) => pen_m hm (ck m hm) hK (h5 m hm) hY hρ hp ht (W := D.Wl) hx (by rw [← er]; exact hW m hm) (b := D.b r m) (by rw [← er]; exact hb m hm)
  rw [← er] at H
  obtain ⟨r0, ne, _⟩ := H 0 (Nat.zero_le _)
  choose! v Gl β c1 c2 c3 c4 c5 c6 using fun m (hm : m ≤ L) => (H m hm).2.2
  exact dens_away h su hL (by omega : L + 1 ≤ K) r0 y0 ne ka hg hl c1 c2 c3 c4 c5 c6

/-- **a cell next to the charge** -/
theorem den_nearc {D : RD} {F : HR.Fs} (h : F.C1) (su : HasCompactSupport F.u) {L Y : ℕ} (hL : 2 ≤ L) (hY : 0 < Y) {C : CI} {ρ : ℝ} (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1)
    {r : ℝ} (ne : r ≠ Y / 2 ^ 43) (ka : D.ka r = 1) (hg : D.g r = gp L r (Y / 2 ^ 43)) (hl : D.lam r = C.yh / 2 ^ 43 / (Y / 2 ^ 43)) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0) (er : r = ρ * (1 + x / C.h)) {P : PD} {m5 : MD} {f : ℝ → ℝ} (h5 : MCu.Is f m5)
    (ck : nearB L Y C m5 P = true) (hW : f x ≤ r ^ 2 * D.Wl r) (hb : ∀ m ≤ L, ∀ l ∈ Finset.Icc m L, D.b r m l = 0) :
    ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r := by
  have y0 : (0 : ℝ) < Y / 2 ^ 43 := div_pos (by exact_mod_cast hY) (by positivity)
  obtain ⟨r0, θ, α, t0, a0, e1, k1, k2⟩ := nearB_is ck h5 hY hρ hp (W := D.Wl) hx (by rw [← er]; exact hW)
  rw [← er] at r0 k1 k2
  exact dens_near h su hL r0 y0 ne ka hg (by rw [hl, e1]) hb t0 a0 k1 k2
end
end PU
#print axioms PU.den_pen
#print axioms PU.den_nearc
