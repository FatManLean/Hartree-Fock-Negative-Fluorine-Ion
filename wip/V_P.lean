import Z_P
import V_O
open Finset MvPolynomial

namespace PK

/-- the digits of the integer that stores a polynomial -/
lemma Good.digits {R : Lay} {P : Q} {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ} (h : Good R P N D K) (hD : ∀ i, D i < R.d i) :
    ∃ c : ℕ → ℤ, N = ∑ i ∈ range R.size, c i * (2 ^ R.w) ^ i ∧ ∑ i ∈ range R.size, (c i).natAbs = n1 P ∧
      ∀ e : Fin 4 →₀ ℕ, e ∈ P.support → c (R.code e) = P.coeff e := by
  classical
  have lt : ∀ e ∈ P.support, ∀ i, e i < R.d i := fun e he i => (h.deg e he i).trans_lt (hD i)
  have inj : Set.InjOn (fun e : Fin 4 →₀ ℕ => R.code e) P.support := fun a ha b hb k =>
    DFunLike.coe_injective (code_inj (lt a ha) (lt b hb) k)
  let c : ℕ → ℤ := fun i => ∑ e ∈ P.support.filter (fun e : Fin 4 →₀ ℕ => R.code e = i), P.coeff e
  have cs : ∀ e ∈ P.support, c (R.code e) = P.coeff e := fun e he => by
    simp only [c]
    rw [Finset.sum_eq_single_of_mem e (by simp [he])]
    intro b hb hbe
    rw [Finset.mem_filter] at hb
    exact absurd (inj hb.1 he hb.2) hbe
  have c0 : ∀ i, i ∉ P.support.image (fun e : Fin 4 →₀ ℕ => R.code e) → c i = 0 := fun i hi => by
    simp only [c]
    rw [Finset.filter_eq_empty_iff.2 fun e he k => hi (Finset.mem_image.2 ⟨e, he, k⟩), Finset.sum_empty]
  have sub : P.support.image (fun e : Fin 4 →₀ ℕ => R.code e) ⊆ range R.size := fun i hi => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    exact mem_range.2 (code_lt (lt e he))
  refine ⟨c, ?_, ?_, cs⟩
  · rw [← h.val, ← Finset.sum_subset sub fun i _ hi => by rw [c0 i hi, zero_mul], Finset.sum_image inj]
    conv_lhs => rw [as_sum P, map_sum]
    exact Finset.sum_congr rfl fun e he => by rw [ev_monomial, cs e he]
  · rw [← Finset.sum_subset sub fun i _ hi => by rw [c0 i hi, Int.natAbs_zero], Finset.sum_image inj, n1]
    exact Finset.sum_congr rfl fun e he => by rw [cs e he]

/-- **the exact coefficient norm is computed by a few operations on the stored integer** -/
theorem Good.asum {R : Lay} {P : Q} {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ} (h : Good R P N D K) (hD : ∀ i, D i < R.d i) (hw : 1 < R.w) (hK : K < 2 ^ (R.w - 1)) :
    PK.asum R.w R.size N = n1 P := by
  obtain ⟨c, hN, hs, _⟩ := h.digits hD
  have pw : 2 ^ R.w = 2 * 2 ^ (R.w - 1) := by rw [← pow_succ']; congr 1; omega
  have p1 : 1 < 2 ^ (R.w - 1) := Nat.one_lt_two_pow (by omega)
  have cb : ∀ i < R.size, (c i).natAbs ≤ K := fun i hi =>
    (Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.2 hi)).trans (hs.le.trans h.nrm)
  rw [asum_eq hw (fun i hi => ?_) hN (by rw [hs]; have := h.nrm; omega), hs]
  have h1 := cb i hi
  have h2 : ((c i).natAbs : ℤ) < 2 ^ (R.w - 1) := by exact_mod_cast h1.trans_lt hK
  have h3 := Int.abs_eq_natAbs (c i)
  constructor
  · linarith [neg_abs_le (c i)]
  · linarith [le_abs_self (c i)]

/-- sharpen the norm of a stored polynomial to its exact value -/
theorem Good.sharp {R : Lay} {P : Q} {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ} (h : Good R P N D K) (hD : ∀ i, D i < R.d i) (hw : 1 < R.w) (hK : K < 2 ^ (R.w - 1)) :
    Good R P N D (PK.asum R.w R.size N) := ⟨h.val, h.deg, (h.asum hD hw hK).ge⟩

/-- the value on the unit box is at most the coefficient norm -/
lemma abs_eval_le (P : Q) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) : |eval₂ (Int.castRingHom ℝ) x P| ≤ n1 P := by
  rw [eval₂_eq', n1, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  have h1 : ∏ i, |x i ^ e i| ≤ 1 := Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
  have h2 : |(Int.castRingHom ℝ) (P.coeff e)| = ((P.coeff e).natAbs : ℝ) := by
    rw [eq_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h2]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) h1

end PK

#print axioms PK.Good.sharp
#print axioms PK.abs_eval_le
