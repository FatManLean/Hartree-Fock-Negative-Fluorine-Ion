import V_S
open Finset MvPolynomial

namespace PK

/-! ### rows of matrices of polynomials and their reading -/

/-- a row: entries times powers of the column variable -/
noncomputable def rowP (m : ℕ) (e : ℕ → Q) : Q := ∑ j ∈ range m, e j * X 2 ^ j

lemma row_good {R : Lay} {D : Fin 4 → ℕ} (hD : D 2 = 0) (m : ℕ) {e : ℕ → Q} {N : ℕ → ℤ} {K : ℕ} (h : ∀ j < m, Good R (e j) (N j) D K) :
    Good R (rowP m e) (∑ j ∈ range m, N j * 2 ^ (R.w * R.st 2 * j)) (Function.update D 2 (m - 1)) (m * K) := by
  have := Good.sum (R := R) (D := Function.update D 2 (m - 1)) (range m) (P := fun a => e a * X 2 ^ a) (N := fun a => N a * 2 ^ (R.w * R.st 2 * a))
    (K := fun _ => K) fun a ha => by
      have ha' := Finset.mem_range.1 ha
      refine ((h a ha').mul (Good.varpow R 2 a)).mono (fun i => ?_) (by rw [mul_one])
      by_cases e : i = 2
      · subst e; simp [hD]; omega
      · simp [e]
  simpa [rowP] using this

lemma coeff_row {m : ℕ} {e : ℕ → Q} (h0 : ∀ j < m, ∀ u ∈ (e j).support, u 2 = 0) {j : ℕ} (hj : j < m) {u : Fin 4 →₀ ℕ} (hu : u 2 = 0) :
    (rowP m e).coeff (u + Finsupp.single 2 j) = (e j).coeff u := by
  classical
  rw [rowP, coeff_sum, Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
  · rw [X_pow_eq_monomial, coeff_mul_monomial, mul_one]
  · intro i hi hij
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs with k
    · rw [mul_one]
      by_contra q
      have h1 := h0 i (Finset.mem_range.1 hi) _ (mem_support_iff.2 q)
      have h2 := k 2
      simp [hu] at h1 h2
      omega
    · rfl

/-- the coefficient norm of a row is the sum of the norms of its entries -/
lemma n1_row {m : ℕ} {e : ℕ → Q} (h0 : ∀ j < m, ∀ u ∈ (e j).support, u 2 = 0) : ∑ j ∈ range m, n1 (e j) ≤ n1 (rowP m e) := by
  classical
  let S : Finset (Σ _ : ℕ, Fin 4 →₀ ℕ) := (range m).sigma fun j => (e j).support
  let φ : (Σ _ : ℕ, Fin 4 →₀ ℕ) → (Fin 4 →₀ ℕ) := fun p => p.2 + Finsupp.single 2 p.1
  have hφ : ∀ p ∈ S, (rowP m e).coeff (φ p) = (e p.1).coeff p.2 := fun p hp => by
    have := Finset.mem_sigma.1 hp
    exact coeff_row h0 (Finset.mem_range.1 this.1) (h0 _ (Finset.mem_range.1 this.1) _ this.2)
  have inj : Set.InjOn φ S := by
    rintro ⟨i, u⟩ hp ⟨j, v⟩ hq k
    have hp' := Finset.mem_sigma.1 (Finset.mem_coe.1 hp); have hq' := Finset.mem_sigma.1 (Finset.mem_coe.1 hq)
    have u0 := h0 i (Finset.mem_range.1 hp'.1) u hp'.2; have v0 := h0 j (Finset.mem_range.1 hq'.1) v hq'.2
    have e2 : i = j := by
      have := DFunLike.congr_fun k 2
      simpa [φ, u0, v0] using this
    subst e2
    have : u = v := by simpa [φ] using k
    rw [this]
  have sub : S.image φ ⊆ (rowP m e).support := fun f hf => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hf
    rw [mem_support_iff, hφ p hp]
    exact mem_support_iff.1 (Finset.mem_sigma.1 hp).2
  calc ∑ j ∈ range m, n1 (e j) = ∑ p ∈ S, ((e p.1).coeff p.2).natAbs := by rw [Finset.sum_sigma]; rfl
    _ = ∑ p ∈ S, ((rowP m e).coeff (φ p)).natAbs := Finset.sum_congr rfl fun p hp => by rw [hφ p hp]
    _ = ∑ f ∈ S.image φ, ((rowP m e).coeff f).natAbs := (Finset.sum_image (f := fun f => ((rowP m e).coeff f).natAbs) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

/-- all entries of a row together -/
theorem row_sum {R : Lay} {m : ℕ} {e : ℕ → Q} (h0 : ∀ j < m, ∀ u ∈ (e j).support, u 2 = 0) {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ}
    (h : Good R (rowP m e) N D K) (hD : ∀ i, D i < R.d i) (hw : 1 < R.w) (hK : K < 2 ^ (R.w - 1)) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∑ j ∈ range m, |evr x (e j)| ≤ PK.asum R.w R.size N := by
  rw [h.asum hD hw hK]
  calc ∑ j ∈ range m, |evr x (e j)| ≤ ∑ j ∈ range m, (n1 (e j) : ℝ) := Finset.sum_le_sum fun j _ => abs_eval_le _ hx
    _ ≤ n1 (rowP m e) := by exact_mod_cast n1_row h0

/-- a row with its diagonal entry: the claimed constant `c` minus everything else -/
theorem row_diag {R : Lay} {m i : ℕ} (hi : i < m) {e : ℕ → Q} (h0 : ∀ j < m, ∀ u ∈ (e j).support, u 2 = 0) {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ}
    (h : Good R (rowP m e) N D K) (hD : ∀ i, D i < R.d i) (hD2 : i ≤ D 2) (hw : 1 < R.w) {c : ℤ} (hK : K + c.natAbs < 2 ^ (R.w - 1)) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    (c : ℝ) - PK.asum R.w R.size (N - c * 2 ^ (R.w * R.st 2 * i)) ≤ evr x (e i) - ∑ j ∈ (range m).erase i, |evr x (e j)| := by
  classical
  let e' : ℕ → Q := fun j => if j = i then e j - C c else e j
  have he : rowP m e - C c * X 2 ^ i = rowP m e' := by
    have : ∀ j ∈ range m, e' j * X 2 ^ j = e j * X 2 ^ j - if j = i then C c * X 2 ^ i else 0 := fun j _ => by
      simp only [e']; split_ifs with k
      · subst k; ring
      · ring
    rw [rowP, rowP, Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq' (range m) i, if_pos (Finset.mem_range.2 hi)]
  have g : Good R (rowP m e') (N - c * 2 ^ (R.w * R.st 2 * i)) D (K + c.natAbs) := by
    rw [← he]
    refine h.sub' (((Good.const R c).mul (Good.varpow R 2 i)).mono (fun j => ?_) (by rw [mul_one]))
    by_cases k : j = 2
    · subst k; simpa using hD2
    · simp [k]
  have h0' : ∀ j < m, ∀ u ∈ (e' j).support, u 2 = 0 := fun j hj u hu => by
    simp only [e'] at hu
    split_ifs at hu with k
    · have e1 : e j - C c = e j + C (-c) := by rw [map_neg, sub_eq_add_neg]
      rw [e1] at hu
      rcases Finset.mem_union.1 (support_add hu) with q | q
      · exact h0 j hj u q
      · rw [C_apply] at q
        have := Finset.mem_singleton.1 (support_monomial_subset q)
        rw [this]; rfl
    · exact h0 j hj u hu
  have s := row_sum h0' g hD hw hK hx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)] at s
  have ec : evr x (C c) = (c : ℝ) := by rw [evr, coe_eval₂Hom, eval₂_C]; simp
  have s1 : evr x (e' i) = evr x (e i) - c := by simp only [e', if_true]; rw [map_sub, ec]
  have s2 : ∑ j ∈ (range m).erase i, |evr x (e' j)| = ∑ j ∈ (range m).erase i, |evr x (e j)| :=
    Finset.sum_congr rfl fun j hj => by simp only [e']; rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [s1, s2] at s
  linarith [neg_abs_le (evr x (e i) - c)]

end PK

#print axioms PK.row_diag
