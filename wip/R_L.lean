import R_K
open Finset

/-! ### positions of the cells are exact -/
namespace PU
open PK
noncomputable section

/-- one position, `ρ = a / b`, `y = Y / 2^43` -/
def geo1 (Y a b : ℕ) (C : CI) : Bool :=
  and (Nat.ble 2 C.h) (and (Nat.ble (Nat.mul (Nat.pow 2 60) a) (Nat.mul (Nat.succ C.p) b)) (and (Nat.ble (Nat.mul C.p b) (Nat.add (Nat.mul (Nat.pow 2 60) a) b))
    (and (Nat.ble (Nat.mul (Nat.pow 2 87) a) (Nat.mul (Nat.succ C.t) (Nat.mul Y b))) (and (Nat.ble (Nat.mul C.t (Nat.mul Y b)) (Nat.add (Nat.mul (Nat.pow 2 87) a) (Nat.mul Y b)))
      (Bool.rec (motive := fun _ => Bool) (Nat.ble (Nat.mul Y (Nat.mul b C.h)) (Nat.mul (Nat.pow 2 43) (Nat.mul a (Nat.sub C.h 1)))) (Nat.ble (Nat.mul (Nat.pow 2 43) a) (Nat.mul Y b)) C.inn)))))
/-- all positions; `e` = test of the last radius -/
def geoB (Y : ℕ) (e : ℕ → ℕ → Bool) (ds : List CN) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) e (fun D _ ih a b => and (geo1 Y a b D.C) (ih (Nat.mul a (Nat.sub D.C.h 1)) (Nat.mul b D.C.h))) ds

lemma geo1_is {Y a b : ℕ} {C : CI} (ck : geo1 Y a b C = true) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b) : 2 ≤ C.h ∧ Geo C ((Y : ℝ) / 2 ^ 43) ((a : ℝ) / b) := by
  unfold geo1 at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ck
  have h2 := Nat.le_of_ble_eq_true k1
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have Y0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have e2 : (2 : ℝ) ^ 60 * a ≤ (C.p + 1) * b := by exact_mod_cast Nat.le_of_ble_eq_true k2
  have e3 : (C.p : ℝ) * b ≤ 2 ^ 60 * a + b := by exact_mod_cast Nat.le_of_ble_eq_true k3
  have e4 : (2 : ℝ) ^ 87 * a ≤ (C.t + 1) * (Y * b) := by exact_mod_cast Nat.le_of_ble_eq_true k4
  have e5 : (C.t : ℝ) * (Y * b) ≤ 2 ^ 87 * a + Y * b := by exact_mod_cast Nat.le_of_ble_eq_true k5
  have hh : (0 : ℝ) < C.h := by exact_mod_cast (show 0 < C.h by omega)
  refine ⟨h2, ?_, ?_, fun hi => ?_, fun hi => ?_⟩
  · rw [abs_le]
    have x1 : (2 : ℝ) ^ 60 * (a / b) = 2 ^ 60 * a / b := by ring
    rw [x1]
    constructor
    · have : (C.p : ℝ) - 1 ≤ 2 ^ 60 * a / b := by rw [le_div_iff₀ b0]; linarith
      linarith
    · have : 2 ^ 60 * a / b ≤ (C.p : ℝ) + 1 := by rw [div_le_iff₀ b0]; exact e2
      linarith
  · rw [abs_le]
    have yb : (0 : ℝ) < Y * b := by positivity
    have x1 : (2 : ℝ) ^ 44 * (a / b / (Y / 2 ^ 43)) = 2 ^ 87 * a / (Y * b) := by field_simp
    rw [x1]
    constructor
    · have : (C.t : ℝ) - 1 ≤ 2 ^ 87 * a / (Y * b) := by rw [le_div_iff₀ yb]; linarith
      linarith
    · have : 2 ^ 87 * a / (Y * b) ≤ (C.t : ℝ) + 1 := by rw [div_le_iff₀ yb]; exact e4
      linarith
  · rw [hi] at k6
    have e6 : (2 : ℝ) ^ 43 * a ≤ Y * b := by exact_mod_cast Nat.le_of_ble_eq_true k6
    rw [div_le_div_iff₀ b0 (by positivity)]; linarith
  · rw [hi] at k6
    have e6 : (Y : ℝ) * (b * C.h) ≤ 2 ^ 43 * (a * ((C.h - 1 : ℕ) : ℝ)) := by exact_mod_cast Nat.le_of_ble_eq_true k6
    rw [Nat.cast_sub (by omega), Nat.cast_one] at e6
    have x1 : (a : ℝ) / b * (1 - 1 / C.h) = a * (C.h - 1) / (b * C.h) := by field_simp
    rw [x1, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

theorem geoB_is {Y : ℕ} (hY : 0 < Y) {e : ℕ → ℕ → Bool} : ∀ (ds : List CN) (a b : ℕ), 0 < a → 0 < b → geoB Y e ds a b = true →
    (∀ k < ds.length, Geo (ds.getD k dC).C ((Y : ℝ) / 2 ^ 43) (rhoC ds ((a : ℝ) / b) k)) ∧ (∀ k ≤ ds.length, 0 < rhoC ds ((a : ℝ) / b) k) ∧
      ∃ a' b' : ℕ, 0 < b' ∧ e a' b' = true ∧ rhoC ds ((a : ℝ) / b) ds.length = (a' : ℝ) / b'
  | [], a, b, ha, hb, ck => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => by
      rw [Nat.le_zero.1 hk]; exact div_pos (by exact_mod_cast ha) (by exact_mod_cast hb), a, b, hb, ck, rfl⟩
  | D :: ds, a, b, ha, hb, ck => by
    obtain ⟨c1, c2⟩ := (Bool.and_eq_true_iff).1 (show and (geo1 Y a b D.C) (geoB Y e ds (Nat.mul a (Nat.sub D.C.h 1)) (Nat.mul b D.C.h)) = true from ck)
    obtain ⟨h2, g⟩ := geo1_is c1 hY ha hb
    have a' : 0 < Nat.mul a (Nat.sub D.C.h 1) := Nat.mul_pos ha (Nat.sub_pos_of_lt h2)
    have b' : 0 < Nat.mul b D.C.h := Nat.mul_pos hb (by omega)
    have hh : (D.C.h : ℝ) ≠ 0 := by exact_mod_cast (show D.C.h ≠ 0 by omega)
    have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have x : ((Nat.mul a (Nat.sub D.C.h 1) : ℕ) : ℝ) / ((Nat.mul b D.C.h : ℕ) : ℝ) = (a : ℝ) / b * (1 - 1 / D.C.h) := by
      show ((a * (D.C.h - 1) : ℕ) : ℝ) / ((b * D.C.h : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; field_simp
    obtain ⟨i1, i2, a2, b2, i3, i4, i5⟩ := geoB_is hY ds _ _ a' b' c2
    rw [x] at i1 i2 i5
    refine ⟨fun k hk => ?_, fun k hk => ?_, a2, b2, i3, i4, ?_⟩
    · rcases k with _ | k
      · exact g
      · rw [rhoC_cons]; exact i1 k (Nat.lt_of_succ_lt_succ hk)
    · rcases k with _ | k
      · exact div_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
      · rw [rhoC_cons]; exact i2 k (Nat.le_of_succ_le_succ hk)
    · show rhoC (D :: ds) _ (ds.length + 1) = _
      rw [rhoC_cons]; exact i5
end
end PU
#print axioms PU.geo1_is
#print axioms PU.geoB_is
