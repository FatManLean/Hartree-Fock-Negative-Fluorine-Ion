import S_C
open Finset

/-! ### the rows of a sector, computed from the angular recursion -/
namespace HR
noncomputable section
lemma aq_le {m k : ℕ} (h : m ≤ k + 1) : aq m k ≤ 1 := by
  have h1 := aq_sq h
  have h0 := aq_nn m k
  by_contra hc
  push Not at hc
  have h2 : (1 : ℝ) < aq m k ^ 2 := by nlinarith
  have p : (0 : ℝ) < (2 * k + 1) * (2 * k + 3) := by positivity
  have : (2 * (k : ℝ) + 1) * (2 * k + 3) < aq m k ^ 2 * ((2 * k + 1) * (2 * k + 3)) := by nlinarith
  rw [h1] at this
  nlinarith [sq_nonneg (m : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
lemma mc_symm (m t i j : ℕ) : mc m (m + j) t i = mc m (m + i) t j := by
  rw [mc_eq, mc_eq]
  have : ga m t (m + i) (m + j) = ga m t (m + j) (m + i) := by unfold ga; rw [mul_comm (Pd m (m + i)) (Pd m (m + j))]
  rw [this]; ring
end
end HR

namespace PU
open PK
noncomputable section

def evI (s i k : ℕ) : ℤ := if k = i then 2 ^ s else 0

theorem tab_err {s m n t i j : ℕ} {α : ℕ → ℤ} (hα : ∀ i, |2 ^ s * HR.aq m (m + i) - α i| ≤ 1) (hs : 3 * 6 ^ n ≤ 2 ^ s) (s34 : 34 ≤ s) (hs' : 3 * 6 ^ t ≤ 2 ^ (s - 34)) (ht : j + t ≤ n) :
    |2 ^ 34 * HR.mc m (m + j) t i - iq (vs (2 ^ s) α (evI s i) t j) (2 ^ (s - 34))| ≤ 2 := by
  have z0 : ∀ k, HR.mc m (m + i) 0 k = if k = i then 1 else 0 := fun k => by
    rw [HR.mc_zero (by omega)]
    by_cases h : k = i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have tx : ∀ (v : ℕ → ℝ) (k : ℕ), HR.tX m v k = HR.aq m (m + k) * v (k + 1) + (if k = 0 then 0 else HR.aq m (m + (k - 1)) * v (k - 1)) := fun v k => by
    unfold HR.tX
    rcases k with _ | k
    · rfl
    · simp only [Nat.succ_ne_zero, if_false]; rw [show m + (k + 1) - 1 = m + (k + 1 - 1) by omega]
  have E := (vs_err (s := s) (a := fun k => HR.aq m (m + k)) (α := α) (fun _ => HR.aq_nn _ _) (fun k => HR.aq_le (by omega)) hα (M := fun t k => HR.mc m (m + i) t k) (v0 := evI s i) (n := n) (by exact_mod_cast hs)
    (fun k => by rw [z0]; unfold evI; split_ifs <;> simp) (fun k => by rw [z0]; split_ifs <;> simp) (fun k => by rw [HR.mc_one, tx]) (fun t k => by rw [HR.mc_rec, tx]) t).2 j ht
  rw [HR.mc_symm]
  set v := vs (2 ^ s) α (evI s i) t j
  have q := iq_err v (d := 2 ^ (s - 34)) (by positivity)
  have p : (0 : ℝ) < 2 ^ (s - 34) := by positivity
  have e : 2 ^ 34 * HR.mc m (m + i) t j - (v : ℝ) / 2 ^ (s - 34) = (2 ^ s * HR.mc m (m + i) t j - v) / 2 ^ (s - 34) := by
    have : (2 : ℝ) ^ s = 2 ^ 34 * 2 ^ (s - 34) := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have e1 : |2 ^ 34 * HR.mc m (m + i) t j - (v : ℝ) / 2 ^ (s - 34)| ≤ 1 := by
    rw [e, abs_div, abs_of_pos p, div_le_one p]
    exact E.trans (by exact_mod_cast hs')
  push_cast at q
  have : 2 ^ 34 * HR.mc m (m + i) t j - (iq v (2 ^ (s - 34)) : ℝ) = (2 ^ 34 * HR.mc m (m + i) t j - (v : ℝ) / 2 ^ (s - 34)) + ((v : ℝ) / 2 ^ (s - 34) - iq v (2 ^ (s - 34))) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (by linarith)

/-- integer weights of the fields -/
def gwi (p l : ℕ) (t : Fin 4) : ℕ :=
  if t.val = 0 then (if p = 0 then 17179869184 else 0) else if t.val = 1 then (if p = 1 then 17179869184 else 0) else if t.val = 2 then (if p = 2 ∧ l ≠ 0 then 17179869184 else 0) else
    (if p = 2 then (if l = 0 then 29756406294 else 24296003999) else 0)
lemma gwi_err (p l : ℕ) (t : Fin 4) : |2 ^ 34 * HR.gw p l t - gwi p l t| ≤ 1 := by
  have s2 : |2 ^ 34 * √2 - (24296003999 : ℝ)| ≤ 1 := by
    have a : (24296003999 : ℝ) / 2 ^ 34 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have b : √2 ≤ (24296003999 + 1 : ℝ) / 2 ^ 34 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [abs_le]; constructor <;> linarith
  have s3 : |2 ^ 34 * √3 - (29756406294 : ℝ)| ≤ 1 := by
    have a : (29756406294 : ℝ) / 2 ^ 34 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have b : √3 ≤ (29756406294 + 1 : ℝ) / 2 ^ 34 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [abs_le]; constructor <;> linarith
  unfold HR.gw gwi
  fin_cases t
  · by_cases h : p = 0 <;> simp [h] <;> norm_num
  · by_cases h : p = 1 <;> simp [h] <;> norm_num
  · by_cases h : p = 2 <;> by_cases h' : l = 0 <;> simp [h, h'] <;> norm_num
  · by_cases h : p = 2 <;> by_cases h' : l = 0 <;> simp [h, h'] <;> [exact_mod_cast s3; exact_mod_cast s2]
lemma gwi_le (p l : ℕ) (t : Fin 4) : gwi p l t ≤ 2 ^ 35 := by unfold gwi; split_ifs <;> norm_num

/-- integer coefficients: fields and potential for `t < 6`, then the angular table -/
def cmA (m nc i t j : ℕ) : ℤ :=
  if t < 3 then
    if i < nc then (if j < nc then 0 else if m + i = (HR.fL m (j - nc)).1 then ineg (Int.ofNat (gwi t (m + i) (HR.fL m (j - nc)).2)) else 0)
    else (if j < nc then (if m + j = (HR.fL m (i - nc)).1 then ineg (Int.ofNat (gwi t (m + j) (HR.fL m (i - nc)).2)) else 0) else 0)
  else if i = j ∧ i < nc ∧ (t = 3 ∧ m + i ≤ 1 ∨ t = 4 ∧ m + i = 2 ∨ t = 5 ∧ 3 ≤ m + i) then 17179869184 else 0
def cmF (m nc s : ℕ) (α : ℕ → ℤ) (i t j : ℕ) : ℤ :=
  if t < 6 then cmA m nc i t j else if i < nc ∧ j < nc then -(iq (vs (2 ^ s) α (evI s i) (t - 6) j) (2 ^ (s - 34))) else 0

theorem cmF_err {m L s n : ℕ} {α : ℕ → ℤ} (hα : ∀ i, |2 ^ s * HR.aq m (m + i) - α i| ≤ 1) (hn : 3 * L ≤ n) (hs : 3 * 6 ^ n ≤ 2 ^ s) (s34 : 34 ≤ s) (hs' : 3 * 6 ^ (2 * L) ≤ 2 ^ (s - 34)) {i t j : ℕ} (ht : t < 6 + (2 * L + 1)) :
    |2 ^ 34 * HR.muc m L t i j - (cmF m (L + 1 - m) s α i t j : ℝ)| ≤ ((epS L 2 t : ℕ) : ℝ) := by
  have htS : t < S0 L := ht
  unfold HR.muc cmF epS
  by_cases h3 : t < 3
  · have h6 : t < 6 := by omega
    unfold cmA
    simp only [if_pos h3, if_pos h6]
    have g : ∀ l k, |2 ^ 34 * -HR.gw t l k - ((ineg (Int.ofNat (gwi t l k)) : ℤ) : ℝ)| ≤ ((1 : ℕ) : ℝ) := fun l k => by
      rw [ineg_eq, Int.ofNat_eq_natCast]; push_cast
      have := gwi_err t l k
      rw [show 2 ^ 34 * -HR.gw t l k - -(gwi t l k : ℝ) = -(2 ^ 34 * HR.gw t l k - gwi t l k) by ring, abs_neg]; exact this
    split_ifs <;> first | exact g _ _ | simp
  · by_cases h6 : t < 6
    · unfold cmA
      simp only [if_neg h3, if_pos h6]
      split_ifs <;> norm_num
    · simp only [if_neg h3, if_neg h6, if_pos htS]
      by_cases h : i < L + 1 - m ∧ j < L + 1 - m
      · simp only [if_pos h]
        have := tab_err (s := s) (m := m) (n := n) (t := t - 6) (i := i) (j := j) hα hs s34 ((Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hs') (by omega)
        push_cast
        rw [show 2 ^ 34 * -HR.mc m (m + j) (t - 6) i - -((iq (vs (2 ^ s) α (evI s i) (t - 6) j) (2 ^ (s - 34)) : ℤ) : ℝ) = -(2 ^ 34 * HR.mc m (m + j) (t - 6) i - (iq (vs (2 ^ s) α (evI s i) (t - 6) j) (2 ^ (s - 34)) : ℤ)) by ring, abs_neg]
        exact this
      · simp only [if_neg h]; norm_num

end
end PU
#print axioms PU.cmF_err
