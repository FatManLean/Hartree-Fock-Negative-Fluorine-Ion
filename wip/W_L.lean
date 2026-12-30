import W_K
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### all sectors together, for one position of the point charge -/

lemma wR_c1 {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (r : ℝ) : ContDiff ℝ 1 (wR u r) := contDiff_const.mul (uR_c1 cu r)
lemma pD_cont {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (r : ℝ) : Continuous (pD u r) := (pD_jc cu).comp (Continuous.prodMk_right r)
lemma Ys_cont (s : ℤ) (l : ℕ) (hl : s.natAbs ≤ l) : Continuous (Ys s l) := by
  have : ∀ j : Jx l, Continuous (Yx l j) := fun j => (vn_cont ((harm l).mem j)).continuous
  by_cases hs : 0 ≤ s
  · have h := this ⟨⟨l, Nat.lt_succ_self l⟩, Sum.inl ⟨s.toNat, by show s.toNat < l + 1; omega⟩⟩
    have e : Yx l ⟨⟨l, Nat.lt_succ_self l⟩, Sum.inl ⟨s.toNat, by show s.toNat < l + 1; omega⟩⟩ = Ys s l := by rw [Ys, if_pos hs]; rfl
    rwa [e] at h
  · have h := this ⟨⟨l, Nat.lt_succ_self l⟩, Sum.inr ⟨(-s).toNat - 1, by show (-s).toNat - 1 < l; omega⟩⟩
    have e : Yx l ⟨⟨l, Nat.lt_succ_self l⟩, Sum.inr ⟨(-s).toNat - 1, by show (-s).toNat - 1 < l; omega⟩⟩ = Ys s l := by
      rw [Ys, if_neg hs]
      show (fun x => conj (Yp ((-s).toNat - 1 + 1) l x)) = _
      rw [show (-s).toNat - 1 + 1 = (-s).toNat by omega]
    rwa [e] at h

/-- coefficients of a function along the radius -/
lemma co_coef {u : E3 → ℂ} (cu : ContDiff ℝ 1 u) (s : ℤ) (L : ℕ) :
    Coef (fun r l => (co (wR u r) s l).re) (fun r l => (co (pD u r) s l).re) s.natAbs L ∧ Coef (fun r l => (co (wR u r) s l).im) (fun r l => (co (pD u r) s l).im) s.natAbs L := by
  have h : ∀ r : ℝ, r ≠ 0 → ∀ l ∈ Finset.Icc s.natAbs L, HasDerivAt (fun r => co (wR u r) s l) ((r : ℂ)⁻¹ * co (wR u r) s l + co (pD u r) s l) r :=
    fun r hr l hl => ipw_deriv cu (Ys_cont s l (Finset.mem_Icc.1 hl).1) hr
  exact ⟨⟨fun r hr l hl => (re_im_deriv (h r hr l hl)).1⟩, ⟨fun r hr l hl => (re_im_deriv (h r hr l hl)).2⟩⟩

lemma coA_coef {u : Fin 3 → E3 → ℂ} (cu : ∀ ν, ContDiff ℝ 1 (u ν)) (s : ℤ) :
    Coef (fun r l => (coA (fun ν => wR (u ν) r) s l).re) (fun r l => (coA (fun ν => pD (u ν) r) s l).re) s.natAbs 1 ∧
      Coef (fun r l => (coA (fun ν => wR (u ν) r) s l).im) (fun r l => (coA (fun ν => pD (u ν) r) s l).im) s.natAbs 1 := by
  have h : ∀ r : ℝ, r ≠ 0 → ∀ l ∈ Finset.Icc s.natAbs 1, HasDerivAt (fun r => coA (fun ν => wR (u ν) r) s l)
      ((r : ℂ)⁻¹ * coA (fun ν => wR (u ν) r) s l + coA (fun ν => pD (u ν) r) s l) r := fun r hr l _ => by
    unfold coA
    have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun ν _ => (ipw_deriv (cu ν) (Y := (1 : E3 → ℂ)) continuous_const hr).const_mul (conj (als s l ν))
    refine this.congr_deriv ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ν _ => by ring
  exact ⟨⟨fun r hr l hl => (re_im_deriv (h r hr l hl)).1⟩, ⟨fun r hr l hl => (re_im_deriv (h r hr l hl)).2⟩⟩

lemma coB_coef {u : Fin 3 → E3 → ℂ} (cu : ∀ ν, ContDiff ℝ 1 (u ν)) (s : ℤ) :
    Coef (fun r l => (coB (fun ν => wR (u ν) r) s l).re) (fun r l => (coB (fun ν => pD (u ν) r) s l).re) s.natAbs 1 ∧
      Coef (fun r l => (coB (fun ν => wR (u ν) r) s l).im) (fun r l => (coB (fun ν => pD (u ν) r) s l).im) s.natAbs 1 := by
  have h : ∀ r : ℝ, r ≠ 0 → ∀ l ∈ Finset.Icc s.natAbs 1, HasDerivAt (fun r => coB (fun ν => wR (u ν) r) s l)
      ((r : ℂ)⁻¹ * coB (fun ν => wR (u ν) r) s l + coB (fun ν => pD (u ν) r) s l) r := fun r hr l hl => by
    unfold coB
    have cY : ∀ ν, Continuous (xc ν * Ys s l - als s l ν • (1 : E3 → ℂ)) := fun ν =>
      ((xc_c1 ν).continuous.mul (Ys_cont s l (Finset.mem_Icc.1 hl).1)).sub (continuous_const.smul continuous_const)
    have := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun ν _ => ipw_deriv (cu ν) (cY ν) hr
    refine this.congr_deriv ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact ⟨⟨fun r hr l hl => (re_im_deriv (h r hr l hl)).1⟩, ⟨fun r hr l hl => (re_im_deriv (h r hr l hl)).2⟩⟩

/-- the field of order zero does not couple to the sector of degree zero -/
lemma coA_zero (φ : Fin 3 → E3 → ℂ) {s : ℤ} (hs : s.natAbs = 0) : coA φ s 0 = 0 := by
  obtain rfl := Int.natAbs_eq_zero.1 hs
  have h := cA_eq φ (⟨⟨0, by norm_num⟩, Sum.inl ⟨0, by norm_num⟩⟩ : Jx 1)
  have e : sec 1 (⟨⟨0, by norm_num⟩, Sum.inl ⟨0, by norm_num⟩⟩ : Jx 1) = 0 := rfl
  rw [e] at h
  rw [show coA φ 0 0 = _ from h.symm]
  simp [cA, al_zero]

end HR
