import S_O
import R_L
open MeasureTheory Set Filter Topology Finset
open scoped ComplexConjugate

/-! ### sum over the sectors when finitely many radii are excluded -/
namespace HR

/-- **sum over the sectors**: as `all_low`, but the pointwise inequality may fail on a null set -/
theorem all_low_ae {D : RD} {F : Fs} {L : ℕ} {a b : ℝ} (hab : a ≤ b) {S : ℝ → ℤ → ℕ → ℂ} (hden : ∀ᵐ r, r ∈ Ioo a b → ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r ≤ D.den F r)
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
        have := intervalIntegral.integral_mono_ae_restrict hab (IntervalIntegrable.sum _ i2) iden (by
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          have na : ∀ᵐ r : ℝ, r ≠ a := by simp [ae_iff, measure_singleton]
          have nb : ∀ᵐ r : ℝ, r ≠ b := by simp [ae_iff, measure_singleton]
          filter_upwards [hden, na, nb] with r hr ra rb hI
          simpa using hr ⟨lt_of_le_of_ne hI.1 (Ne.symm ra), lt_of_le_of_ne hI.2 rb⟩)
        have e : ∫ r in a..b, ∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s r = ∫ r in a..b, (∑ s ∈ Finset.Icc (-(L : ℤ)) L, D.sc F L s) r := intervalIntegral.integral_congr fun r _ => by simp
        rw [e]; linarith

end HR
#print axioms HR.all_low_ae
