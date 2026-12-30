import T_T
import U_L
open MeasureTheory Set Filter Topology Finset Metric
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

/-! ### the true matrix of a sector as a combination of a few functions -/
namespace HR
noncomputable section

/-- number and list of the fields of the sector `m`: degree and kind -/
def nf (m : ℕ) : ℕ := if m = 0 then 7 else if m = 1 then 4 else 0
def fL (m k : ℕ) : ℕ × Fin 4 :=
  if m = 0 then (if k = 0 then (0, 0) else if k = 1 then (0, 1) else if k = 2 then (0, 3) else if k = 3 then (1, 0) else if k = 4 then (1, 1) else if k = 5 then (1, 2) else (1, 3))
  else (if k = 0 then (1, 0) else if k = 1 then (1, 1) else if k = 2 then (1, 2) else (1, 3))

lemma fL_mem {m k : ℕ} (h : k < nf m) : (fL m k).1 ∈ Finset.Icc m 1 := by
  rcases m with _ | _ | m
  · have : k < 7 := h
    interval_cases k <;> simp [fL]
  · have : k < 4 := h
    interval_cases k <;> simp [fL]
  · exact absurd h (Nat.not_lt_zero k)
lemma fL_inj {m k k' : ℕ} (h : k < nf m) (h' : k' < nf m) (e : fL m k = fL m k') : k = k' := by
  rcases m with _ | _ | m
  · have h1 : k < 7 := h
    have h2 : k' < 7 := h'
    interval_cases k <;> interval_cases k' <;> simp [fL] at e ⊢
  · have h1 : k < 4 := h
    have h2 : k' < 4 := h'
    interval_cases k <;> interval_cases k' <;> simp [fL] at e ⊢
  · exact absurd h (Nat.not_lt_zero k)

/-- the states in the order of the kernel: partial waves, then fields -/
def eI (m L : ℕ) (i : Fin (L + 1 - m + nf m)) : Ix m L :=
  if h : (i : ℕ) < L + 1 - m then Sum.inl ⟨m + i, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  else Sum.inr (⟨(fL m (i - (L + 1 - m))).1, fL_mem (by omega)⟩, (fL m (i - (L + 1 - m))).2)

lemma eI_inj (m L : ℕ) : Function.Injective (eI m L) := fun i j h => by
  unfold eI at h
  apply Fin.ext
  split_ifs at h with h1 h2 h2
  · have := Sum.inl.inj h; have := congrArg Subtype.val this; simp only at this; omega
  · have := Sum.inr.inj h
    have e : fL m (i - (L + 1 - m)) = fL m (j - (L + 1 - m)) := Prod.ext (congrArg Subtype.val (Prod.ext_iff.1 this).1) (Prod.ext_iff.1 this).2
    have := fL_inj (by omega) (by omega) e; omega

/-- weights of the couplings -/
def gw (p l : ℕ) (t : Fin 4) : ℝ :=
  ![if p = 0 then 1 else 0, if p = 1 then 1 else 0, if p = 2 ∧ l ≠ 0 then 1 else 0, if p = 2 then (if l = 0 then √3 else √2) else 0] t

lemma gx_sc {l : ℕ} {r R1 R2 q2 : ℝ} {φ : ℕ → ℝ} (h0 : φ 0 = r ^ 2 * (√(4 * Real.pi) * R1)) (h1 : φ 1 = r ^ 2 * (√(4 * Real.pi) * R2)) (h2 : φ 2 = r ^ 2 * (√(4 * Real.pi) * (q2 / √3))) (t : Fin 4) :
    r ^ 2 * gx l R1 R2 q2 t = gw 0 l t * φ 0 + gw 1 l t * φ 1 + gw 2 l t * φ 2 := by
  have s3 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have s23 : √(2 / 3 : ℝ) = √2 / √3 := Real.sqrt_div (by norm_num) 3
  rw [h0, h1, h2]
  by_cases hl : l = 0
  · fin_cases t <;> simp [gx, gw, hl]; field_simp
  · have s4 : r ^ 2 * (√(4 * Real.pi) * (q2 * √(2 / 3))) = √2 * (r ^ 2 * (√(4 * Real.pi) * (q2 / √3))) := by rw [s23]; ring
    fin_cases t
    · simp [gx, gw]
    · simp [gx, gw]
    · simp [gx, gw, hl]
    · show r ^ 2 * (√(4 * Real.pi) * (if l = 0 then q2 else q2 * √(2 / 3))) = (if (0 : ℕ) = 2 then (if l = 0 then √3 else √2) else 0) * _ + (if (1 : ℕ) = 2 then (if l = 0 then √3 else √2) else 0) * _ + (if (2 : ℕ) = 2 then (if l = 0 then √3 else √2) else 0) * _
      rw [if_neg hl, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl, if_neg hl, s4]; ring

/-- coefficients of the functions `φ 0 … φ (2 L + 6)` in the entries -/
def muc (m L t i j : ℕ) : ℝ :=
  if t < 3 then
    if i < L + 1 - m then (if j < L + 1 - m then 0 else if m + i = (fL m (j - (L + 1 - m))).1 then -gw t (m + i) (fL m (j - (L + 1 - m))).2 else 0)
    else (if j < L + 1 - m then (if m + j = (fL m (i - (L + 1 - m))).1 then -gw t (m + j) (fL m (i - (L + 1 - m))).2 else 0) else 0)
  else if t < 6 then (if i = j ∧ i < L + 1 - m ∧ (t = 3 ∧ m + i ≤ 1 ∨ t = 4 ∧ m + i = 2 ∨ t = 5 ∧ 3 ≤ m + i) then 1 else 0)
  else if i < L + 1 - m ∧ j < L + 1 - m then -mc m (m + j) (t - 6) i else 0
/-- constants on the diagonal -/
def kac (m L i : ℕ) : ℝ := if i < L + 1 - m then ((m + i : ℕ) : ℝ) * ((m + i : ℕ) + 1) / 2 else
  ((kx (fL m (i - (L + 1 - m))).1 (fL m (i - (L + 1 - m))).2 * (kx (fL m (i - (L + 1 - m))).1 (fL m (i - (L + 1 - m))).2 + 1) : ℕ) : ℝ)

/-- **the matrix of a sector** -/
theorem Mx_sc {m L : ℕ} (hL : m ≤ L) {r y W R1 R2 q2 lam c1 c2 : ℝ} (hr : 0 < r) (hy : 0 < y) {b β : ℕ → ℝ} {jb : ℕ → ℕ} {φ : ℕ → ℝ}
    (h0 : φ 0 = r ^ 2 * (√(4 * Real.pi) * R1)) (h1 : φ 1 = r ^ 2 * (√(4 * Real.pi) * R2)) (h2 : φ 2 = r ^ 2 * (√(4 * Real.pi) * (q2 / √3))) (h3 : φ 3 = r ^ 2 * W)
    (h4 : φ 4 = r ^ 2 * W - c1 * (φ 0 ^ 2 + φ 1 ^ 2) - c2 * φ 2 ^ 2) (h5 : φ 5 = r ^ 2 * W - c1 * (φ 0 ^ 2 + φ 1 ^ 2) - 1 / 2 * φ 2 ^ 2)
    (hT : ∀ t < 2 * L + 1, φ (6 + t) = lam * (r ^ 2 * (mu r y t / 2)))
    (hb : ∀ i < L + 1 - m, r ^ 2 * b (m + i) = β i * φ (jb i) + (if m + i ≤ 1 then 0 else (c1 - 1 / 6) * (φ 0 ^ 2 + φ 1 ^ 2) + (if m + i = 2 then (c2 - 9 / 10) * φ 2 ^ 2 else 0)))
    (β0 : ∀ i, L + 1 - m ≤ i → β i = 0) (i j : Fin (L + 1 - m + nf m)) :
    r ^ 2 * Mx m L r 1 W R1 R2 q2 lam (gp L r y) b (eI m L i) (eI m L j) =
      ∑ t ∈ Finset.range (6 + (2 * L + 1)), muc m L t i j * φ t + (if (j : ℕ) = i then kac m L i - β i * φ (jb i) else 0) := by
  have r2 : r ^ 2 ≠ 0 := by positivity
  have pi0 : (0 : ℝ) < 4 * Real.pi := by positivity
  have sp : √(4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt pi0.le
  have s3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s30 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have a01 : φ 0 ^ 2 + φ 1 ^ 2 = 4 * Real.pi * (r ^ 2 * r ^ 2 * (R1 ^ 2 + R2 ^ 2)) := by
    rw [h0, h1]; have : (r ^ 2 * (√(4 * Real.pi) * R1)) ^ 2 + (r ^ 2 * (√(4 * Real.pi) * R2)) ^ 2 = √(4 * Real.pi) ^ 2 * (r ^ 2 * r ^ 2 * (R1 ^ 2 + R2 ^ 2)) := by ring
    rw [this, sp]
  have a2 : φ 2 ^ 2 = 4 * Real.pi / 3 * (r ^ 2 * r ^ 2 * q2 ^ 2) := by
    rw [h2]; have : (r ^ 2 * (√(4 * Real.pi) * (q2 / √3))) ^ 2 = √(4 * Real.pi) ^ 2 / √3 ^ 2 * (r ^ 2 * r ^ 2 * q2 ^ 2) := by field_simp
    rw [this, sp, s3]
  rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  unfold eI
  by_cases hi : (i : ℕ) < L + 1 - m
  · by_cases hj : (j : ℕ) < L + 1 - m
    · -- partial waves
      rw [dif_pos hi, dif_pos hj]
      have z : ∀ t < 3, muc m L t i j = 0 := fun t ht => by unfold muc; rw [if_pos ht, if_pos hi, if_pos hj]
      rw [z 0 (by norm_num), z 1 (by norm_num), z 2 (by norm_num)]
      have T : ∑ t ∈ Finset.range (2 * L + 1), muc m L (6 + t) i j * φ (6 + t) = -(lam * (r ^ 2 * ms (gp L r y) m (m + i) (m + j))) := by
        rw [ms_gp' hr hy (by omega) (by omega) (by omega) (by omega), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hT t (Finset.mem_range.1 ht)]
        unfold muc
        rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hi, hj⟩, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; ring
      rw [T]
      show r ^ 2 * ((if (⟨m + i, _⟩ : ↥(Finset.Icc m L)) = ⟨m + j, _⟩ then 1 / 2 * (((m + i : ℕ) : ℝ) * (((m + i : ℕ) : ℝ) + 1)) / r ^ 2 + W - hx r R1 R2 q2 (m + i) - b (m + i) else 0) - lam * ms (gp L r y) m (m + i) (m + j)) = _
      by_cases hij : (j : ℕ) = i
      · have e1 : (⟨m + i, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ : ↥(Finset.Icc m L)) = ⟨m + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ := Subtype.ext (by simp only; omega)
        rw [if_pos e1, if_pos hij]
        have k : kac m L i = ((m + i : ℕ) : ℝ) * ((m + i : ℕ) + 1) / 2 := by unfold kac; rw [if_pos hi]
        have hbi := hb i hi
        have expand : r ^ 2 * (1 / 2 * (((m + i : ℕ) : ℝ) * (((m + i : ℕ) : ℝ) + 1)) / r ^ 2 + W - hx r R1 R2 q2 (m + i) - b (m + i) - lam * ms (gp L r y) m (m + i) (m + j)) =
            ((m + i : ℕ) : ℝ) * ((m + i : ℕ) + 1) / 2 + r ^ 2 * W - r ^ 2 * hx r R1 R2 q2 (m + i) - r ^ 2 * b (m + i) - lam * (r ^ 2 * ms (gp L r y) m (m + i) (m + j)) := by field_simp
        rw [expand, hbi, k]
        rcases Nat.lt_or_ge (m + i) 2 with c | c
        · have m3 : muc m L 3 i j = 1 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_pos ⟨hij.symm, hi, Or.inl ⟨rfl, by omega⟩⟩]
          have m4 : muc m L 4 i j = 0 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_neg (by rintro ⟨_, _, h | h | h⟩ <;> omega)]
          have m5 : muc m L 5 i j = 0 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_neg (by rintro ⟨_, _, h | h | h⟩ <;> omega)]
          have hh : hx r R1 R2 q2 (m + i) = 0 := by unfold hx; rw [if_pos (by omega)]
          rw [m3, m4, m5, hh, if_pos (show m + (i : ℕ) ≤ 1 by omega), h3]; ring
        · rcases Nat.eq_or_lt_of_le c with c' | c'
          · have m3 : muc m L 3 i j = 0 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_neg (by rintro ⟨_, _, h | h | h⟩ <;> omega)]
            have m4 : muc m L 4 i j = 1 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_pos ⟨hij.symm, hi, Or.inr (Or.inl ⟨rfl, c'.symm⟩)⟩]
            have m5 : muc m L 5 i j = 0 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_neg (by rintro ⟨_, _, h | h | h⟩ <;> omega)]
            have hh : r ^ 2 * hx r R1 R2 q2 (m + i) = 1 / 6 * (φ 0 ^ 2 + φ 1 ^ 2) + 9 / 10 * φ 2 ^ 2 := by
              unfold hx; rw [if_neg (by omega), if_pos c'.symm, a01, a2]; ring
            rw [m3, m4, m5, hh, if_neg (show ¬ m + (i : ℕ) ≤ 1 by omega), if_pos c'.symm, h4]; ring
          · have m3 : muc m L 3 i j = 0 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_neg (by rintro ⟨_, _, h | h | h⟩ <;> omega)]
            have m4 : muc m L 4 i j = 0 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_neg (by rintro ⟨_, _, h | h | h⟩ <;> omega)]
            have m5 : muc m L 5 i j = 1 := by unfold muc; rw [if_neg (by norm_num), if_pos (by norm_num), if_pos ⟨hij.symm, hi, Or.inr (Or.inr ⟨rfl, c'⟩)⟩]
            have hh : r ^ 2 * hx r R1 R2 q2 (m + i) = 1 / 6 * (φ 0 ^ 2 + φ 1 ^ 2) + 1 / 2 * φ 2 ^ 2 := by
              unfold hx; rw [if_neg (by omega), if_neg (by omega), a01, a2]; ring
            rw [m3, m4, m5, hh, if_neg (show ¬ m + (i : ℕ) ≤ 1 by omega), if_neg (by omega), h5]; ring
      · have e1 : ¬ (⟨m + i, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ : ↥(Finset.Icc m L)) = ⟨m + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ := fun h => by
          have := congrArg Subtype.val h; simp only at this; omega
        have z' : ∀ t, 3 ≤ t → t < 6 → muc m L t i j = 0 := fun t h1 h2 => by unfold muc; rw [if_neg (by omega), if_pos h2, if_neg (by rintro ⟨h, _⟩; exact hij h.symm)]
        rw [if_neg e1, if_neg hij, z' 3 (by norm_num) (by norm_num), z' 4 (by norm_num) (by norm_num), z' 5 (by norm_num) (by norm_num)]; ring
    · -- partial wave and field
      rw [dif_pos hi, dif_neg hj, if_neg (show ¬ (j : ℕ) = i by omega)]
      have z' : ∀ t, 3 ≤ t → t < 6 → muc m L t i j = 0 := fun t h1 h2 => by unfold muc; rw [if_neg (by omega), if_pos h2, if_neg (by rintro ⟨h, _⟩; omega)]
      have T : ∑ t ∈ Finset.range (2 * L + 1), muc m L (6 + t) i j * φ (6 + t) = 0 := Finset.sum_eq_zero fun t _ => by
        unfold muc; rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨_, h⟩; exact hj h), zero_mul]
      rw [T, z' 3 (by norm_num) (by norm_num), z' 4 (by norm_num) (by norm_num), z' 5 (by norm_num) (by norm_num)]
      show r ^ 2 * (if m + (i : ℕ) = (fL m (j - (L + 1 - m))).1 then -gx (fL m (j - (L + 1 - m))).1 R1 R2 q2 (fL m (j - (L + 1 - m))).2 else 0) = _
      have c : ∀ t < 3, muc m L t i j = if m + (i : ℕ) = (fL m (j - (L + 1 - m))).1 then -gw t (m + i) (fL m (j - (L + 1 - m))).2 else 0 := fun t ht => by unfold muc; rw [if_pos ht, if_pos hi, if_neg hj]
      rw [c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num)]
      split_ifs with h
      · rw [← h, mul_neg, gx_sc h0 h1 h2]; ring
      · ring
  · by_cases hj : (j : ℕ) < L + 1 - m
    · rw [dif_neg hi, dif_pos hj, if_neg (show ¬ (j : ℕ) = i by omega)]
      have z' : ∀ t, 3 ≤ t → t < 6 → muc m L t i j = 0 := fun t h1 h2 => by unfold muc; rw [if_neg (by omega), if_pos h2, if_neg (by rintro ⟨h, _⟩; omega)]
      have T : ∑ t ∈ Finset.range (2 * L + 1), muc m L (6 + t) i j * φ (6 + t) = 0 := Finset.sum_eq_zero fun t _ => by
        unfold muc; rw [if_neg (by omega), if_neg (by omega), if_neg (by rintro ⟨h, _⟩; exact hi h), zero_mul]
      rw [T, z' 3 (by norm_num) (by norm_num), z' 4 (by norm_num) (by norm_num), z' 5 (by norm_num) (by norm_num)]
      show r ^ 2 * (if m + (j : ℕ) = (fL m (i - (L + 1 - m))).1 then -gx (fL m (i - (L + 1 - m))).1 R1 R2 q2 (fL m (i - (L + 1 - m))).2 else 0) = _
      have c : ∀ t < 3, muc m L t i j = if m + (j : ℕ) = (fL m (i - (L + 1 - m))).1 then -gw t (m + j) (fL m (i - (L + 1 - m))).2 else 0 := fun t ht => by unfold muc; rw [if_pos ht, if_neg hi, if_pos hj]
      rw [c 0 (by norm_num), c 1 (by norm_num), c 2 (by norm_num)]
      split_ifs with h
      · rw [← h, mul_neg, gx_sc h0 h1 h2]; ring
      · ring
    · rw [dif_neg hi, dif_neg hj]
      have z : ∀ t, muc m L t i j = 0 := fun t => by
        unfold muc
        by_cases a : t < 3
        · rw [if_pos a, if_neg hi, if_neg hj]
        · by_cases b : t < 6
          · rw [if_neg a, if_pos b, if_neg fun h => hi h.2.1]
          · rw [if_neg a, if_neg b, if_neg fun h => hi h.1]
      simp only [z, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      set qi := fL m (i - (L + 1 - m)) with hqi
      set qj := fL m (j - (L + 1 - m)) with hqj
      show r ^ 2 * (if ((⟨qi.1, _⟩ : ↥(Finset.Icc m 1)), qi.2) = (⟨qj.1, _⟩, qj.2) then ((kx qi.1 qi.2 * (kx qi.1 qi.2 + 1) : ℕ) : ℝ) / r ^ 2 else 0) = _
      by_cases hij : (j : ℕ) = i
      · have e : qi = qj := by rw [hqi, hqj, hij]
        rw [if_pos hij, if_pos (by simp only [e]), β0 i (by omega)]
        unfold kac; rw [if_neg hi, ← hqi]; field_simp; ring
      · rw [if_neg hij, if_neg, mul_zero]
        intro h
        have e : qi = qj := Prod.ext (congrArg Subtype.val (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
        have := fL_inj (m := m) (by omega) (by omega) e; omega

end
end HR
#print axioms HR.Mx_sc
