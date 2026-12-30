import W_L
open MeasureTheory Set Filter Topology Finset Metric
open scoped ComplexConjugate
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

namespace HR
open HE (pd e)

/-! ### sum over the sectors for one position of the point charge -/

/-- radial data of the operator at one position of the point charge -/
structure RD where
  ka : ℝ → ℝ
  W : ℝ → ℝ
  R1 : ℝ → ℝ
  R2 : ℝ → ℝ
  q2 : ℝ → ℝ
  lam : ℝ → ℝ
  g : ℝ → ℝ → ℝ
  b : ℝ → ℕ → ℕ → ℝ

/-- the functions: one wave function and its potentials -/
structure Fs where
  u : E3 → ℂ
  f1 : E3 → ℂ
  f2 : E3 → ℂ
  f3 : Fin 3 → E3 → ℂ

structure Fs.C1 (F : Fs) : Prop where
  u : ContDiff ℝ 1 F.u
  f1 : ContDiff ℝ 1 F.f1
  f2 : ContDiff ℝ 1 F.f2
  f3 : ∀ ν, ContDiff ℝ 1 (F.f3 ν)

/-- energy density along the radius -/
noncomputable def RD.den (D : RD) (F : Fs) (r : ℝ) : ℝ :=
  D.ka r / 2 * (nq (pD F.u r) + ad (wR F.u r) / r ^ 2) + D.W r * nq (wR F.u r) - nw (D.g r) (wR F.u r) +
    (1 / (4 * Real.pi) * (nq (pD F.f1 r) + ad (wR F.f1 r) / r ^ 2) - 2 * D.R1 r * (ip (wR F.u r) (wR F.f1 r)).re) +
    (1 / (4 * Real.pi) * (nq (pD F.f2 r) + ad (wR F.f2 r) / r ^ 2) - 2 * D.R2 r * (ip (wR F.u r) (wR F.f2 r)).re) +
    (1 / (4 * Real.pi) * (∑ ν, nq (pD (F.f3 ν) r) + (∑ ν, ad (wR (F.f3 ν) r)) / r ^ 2) - 2 * D.q2 r * (∑ ν, ip (xc ν * wR F.u r) (wR (F.f3 ν) r)).re)

/-- density of one sector, complex form -/
noncomputable def RD.sc (D : RD) (F : Fs) (L : ℕ) (s : ℤ) (r : ℝ) : ℝ :=
  sq L r (D.ka r) (D.W r) (D.R1 r) (D.R2 r) (D.q2 r) (D.lam r) (D.g r) (D.b r) (co (wR F.u r)) (co (pD F.u r)) (co (wR F.f1 r)) (co (pD F.f1 r)) (co (wR F.f2 r)) (co (pD F.f2 r))
    (coA fun ν => wR (F.f3 ν) r) (coA fun ν => pD (F.f3 ν) r) (coB fun ν => wR (F.f3 ν) r) (coB fun ν => pD (F.f3 ν) r) s

/-- real or imaginary part of a coefficient -/
noncomputable def pt2 (τ : Bool) (z : ℂ) : ℝ := if τ then z.re else z.im

/-- density of one real sector with a linear term -/
noncomputable def RD.sr (D : RD) (F : Fs) (L : ℕ) (s : ℤ) (τ : Bool) (σ : ℝ → ℕ → ℝ) (r : ℝ) : ℝ :=
  sqR L s.natAbs r (D.ka r) (D.W r) (D.R1 r) (D.R2 r) (D.q2 r) (D.lam r) (D.g r) (D.b r s.natAbs) (σ r) (fun l => pt2 τ (co (wR F.u r) s l)) (fun l => pt2 τ (co (pD F.u r) s l))
    (fun l => pt2 τ (co (wR F.f1 r) s l)) (fun l => pt2 τ (co (pD F.f1 r) s l)) (fun l => pt2 τ (co (wR F.f2 r) s l)) (fun l => pt2 τ (co (pD F.f2 r) s l))
    (fun l => pt2 τ (coA (fun ν => wR (F.f3 ν) r) s l)) (fun l => pt2 τ (coA (fun ν => pD (F.f3 ν) r) s l)) (fun l => pt2 τ (coB (fun ν => wR (F.f3 ν) r) s l))
    (fun l => pt2 τ (coB (fun ν => pD (F.f3 ν) r) s l)) 1

lemma sqR_lin (L m : ℕ) (r ka W R1 R2 q2 lam : ℝ) (g : ℝ → ℝ) (b : ℕ → ℝ) (σ σ' : ℕ → ℝ) (c c' x1 x1' x2 x2' A A' B B' : ℕ → ℝ) (o : ℝ) :
    sqR L m r ka W R1 R2 q2 lam g b σ c c' x1 x1' x2 x2' A A' B B' o = sqR L m r ka W R1 R2 q2 lam g b σ' c c' x1 x1' x2 x2' A A' B B' 0 + 2 * o * ∑ l ∈ Finset.Icc m L, σ l * c l := by
  unfold sqR; ring

/-- the two real sectors add up to the complex one; `S` is the linear term -/
lemma sr_add (D : RD) (F : Fs) (L : ℕ) (s : ℤ) (S : ℝ → ℕ → ℂ) (r : ℝ) :
    D.sc F L s r + 2 * ∑ l ∈ Finset.Icc s.natAbs L, (conj (S r l) * co (wR F.u r) s l).re =
      D.sr F L s true (fun r l => (S r l).re) r + D.sr F L s false (fun r l => (S r l).im) r := by
  have h := sq_split L r (D.ka r) (D.W r) (D.R1 r) (D.R2 r) (D.q2 r) (D.lam r) (D.g r) (D.b r) (fun _ => 0) (co (wR F.u r)) (co (pD F.u r)) (co (wR F.f1 r)) (co (pD F.f1 r))
    (co (wR F.f2 r)) (co (pD F.f2 r)) (coA fun ν => wR (F.f3 ν) r) (coA fun ν => pD (F.f3 ν) r) (coB fun ν => wR (F.f3 ν) r) (coB fun ν => pD (F.f3 ν) r) s 0
  simp only [mul_zero, zero_mul, add_zero] at h
  unfold RD.sc RD.sr
  rw [h, sqR_lin _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) _ _ _ _ _ _ _ _ _ _ 1, sqR_lin _ _ _ _ _ _ _ _ _ _ _ (fun l => (S r l).im) (fun _ => 0) _ _ _ _ _ _ _ _ _ _ 1]
  simp only [pt2, if_true, Bool.false_eq_true, if_false]
  have : ∑ l ∈ Finset.Icc s.natAbs L, (conj (S r l) * co (wR F.u r) s l).re =
      ∑ l ∈ Finset.Icc s.natAbs L, (S r l).re * (co (wR F.u r) s l).re + ∑ l ∈ Finset.Icc s.natAbs L, (S r l).im * (co (wR F.u r) s l).im := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
  rw [this]; ring

/-- **sum over the sectors**: lower bounds for all real sectors give a lower bound for the whole energy between two radii -/
theorem all_low {D : RD} {F : Fs} {L : ℕ} {a b : ℝ} (hab : a ≤ b) {S : ℝ → ℤ → ℕ → ℂ} (hden : ∀ r ∈ Ioo a b, ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r)
    (iden : IntervalIntegrable (D.den F) volume a b) (il : ∀ s ∈ Finset.Icc (-(L : ℤ)) L, IntervalIntegrable (fun r => ∑ l ∈ Finset.Icc s.natAbs L, (conj (S r s l) * co (wR F.u r) s l).re) volume a b)
    (is : ∀ s ∈ Finset.Icc (-(L : ℤ)) L, IntervalIntegrable (D.sr F L s true fun r l => (S r s l).re) volume a b ∧ IntervalIntegrable (D.sr F L s false fun r l => (S r s l).im) volume a b)
    {v : ℤ → Bool → ℝ} (hv : ∀ s ∈ Finset.Icc (-(L : ℤ)) L, v s true ≤ ∫ r in a..b, D.sr F L s true (fun r l => (S r s l).re) r ∧ v s false ≤ ∫ r in a..b, D.sr F L s false (fun r l => (S r s l).im) r) :
    ∑ s ∈ Finset.Icc (-(L : ℤ)) L, (v s true + v s false) ≤ (∫ r in a..b, D.den F r) + 2 * ∫ r in a..b, ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, (conj (S r s l) * co (wR F.u r) s l).re := by
  have i1 : ∀ s ∈ Finset.Icc (-(L : ℤ)) L, IntervalIntegrable (fun r => D.sr F L s true (fun r l => (S r s l).re) r + D.sr F L s false (fun r l => (S r s l).im) r) volume a b := fun s hs => (is s hs).1.add (is s hs).2
  have i2 : ∀ s ∈ Finset.Icc (-(L : ℤ)) L, IntervalIntegrable (D.sc F L s) volume a b := fun s hs => by
    refine ((i1 s hs).sub ((il s hs).const_mul 2)).congr fun r _ => ?_
    have := sr_add D F L s (fun r => S r s) r
    linarith
  calc ∑ s ∈ Finset.Icc (-(L : ℤ)) L, (v s true + v s false) ≤ ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∫ r in a..b, (D.sr F L s true (fun r l => (S r s l).re) r + D.sr F L s false (fun r l => (S r s l).im) r) :=
        Finset.sum_le_sum fun s hs => by rw [intervalIntegral.integral_add (is s hs).1 (is s hs).2]; exact add_le_add (hv s hs).1 (hv s hs).2
    _ = ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ((∫ r in a..b, D.sc F L s r) + 2 * ∫ r in a..b, ∑ l ∈ Finset.Icc s.natAbs L, (conj (S r s l) * co (wR F.u r) s l).re) :=
        Finset.sum_congr rfl fun s hs => by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i2 s hs) ((il s hs).const_mul 2)]
          exact intervalIntegral.integral_congr fun r _ => (sr_add D F L s (fun r => S r s) r).symm
    _ = (∫ r in a..b, ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r) + 2 * ∫ r in a..b, ∑ s ∈ Finset.Icc (-(L : ℤ)) L, ∑ l ∈ Finset.Icc s.natAbs L, (conj (S r s l) * co (wR F.u r) s l).re := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, intervalIntegral.integral_finset_sum i2, intervalIntegral.integral_finset_sum il]
    _ ≤ _ := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo hab (IntervalIntegrable.sum _ i2) iden (fun r hr => by simpa using hden r hr)
        have e : ∫ r in a..b, ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r = ∫ r in a..b, (∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s) r := intervalIntegral.integral_congr fun r _ => by simp
        rw [e]; linarith

end HR

#print axioms HR.all_low
