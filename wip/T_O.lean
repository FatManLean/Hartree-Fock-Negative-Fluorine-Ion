import T_N
open Finset

/-! ### the fast evaluation of the radial functions and the cut of high digits -/
namespace PU
open PK

/-- a sum of products with integer coefficients from the shifted numbers `Es`: positive part `cp`, negative part `cn` -/
noncomputable def rl2 (P M : ℕ) (cp cn Es : List ℕ) : ℤ := ia (Int.ofNat (Nat.add P (dtN cp Es))) (ineg (Int.ofNat (Nat.add M (dtN cn Es))))
/-- Horner scheme with the sums given as functions -/
noncomputable def hoF (w T s sA : ℕ) (KS : List (List ℕ → ℤ)) (Es : List ℕ) (R : ℤ) : ℤ → ℤ :=
  List.rec (motive := fun _ => ℤ → ℤ) (fun a => a) (fun f _ ih a => ih (ia (rN w T s (im a R)) (rN w T sA (f Es)))) KS

noncomputable section

lemma rl2_eq {J : ℕ} {cp cn En : ℕ → ℕ} {E A : ℕ → ℤ} {BE : ℕ} (hE : ∀ j < J, (En j : ℤ) = E j + BE) (hA : ∀ j < J, A j = (cp j : ℤ) - cn j) :
    rl2 (BE * ∑ j ∈ range J, cn j) (BE * ∑ j ∈ range J, cp j) (lst J cp) (lst J cn) (lst J En) = ∑ j ∈ range J, A j * E j := by
  unfold rl2
  rw [ia_eq, ineg_eq, dtN_eq, dtN_eq]
  show (((BE * ∑ j ∈ range J, cn j + ∑ s ∈ range J, cp s * En s : ℕ)) : ℤ) + -(((BE * ∑ j ∈ range J, cp j + ∑ s ∈ range J, cn s * En s : ℕ)) : ℤ) = _
  push_cast
  have r1 : ∑ j ∈ range J, (cp j : ℤ) * En j = ∑ j ∈ range J, (cp j : ℤ) * E j + (BE : ℤ) * ∑ j ∈ range J, (cp j : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j hj => by rw [hE j (Finset.mem_range.1 hj)]; ring
  have r2 : ∑ j ∈ range J, (cn j : ℤ) * En j = ∑ j ∈ range J, (cn j : ℤ) * E j + (BE : ℤ) * ∑ j ∈ range J, (cn j : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j hj => by rw [hE j (Finset.mem_range.1 hj)]; ring
  have r3 : ∑ j ∈ range J, A j * E j = ∑ j ∈ range J, (cp j : ℤ) * E j - ∑ j ∈ range J, (cn j : ℤ) * E j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j hj => by rw [hA j (Finset.mem_range.1 hj)]; ring
  rw [r1, r2, r3]; ring

/-- the fast scheme gives the same number as `ho` -/
lemma hoF_eq {w T s sA : ℕ} {Es : List ℕ} {El : List ℤ} {R : ℤ} : ∀ {KS : List (List ℕ → ℤ)} {KL : List (List ℤ)}, List.Forall₂ (fun f Ks => f Es = sI Ks El) KS KL → ∀ a, hoF w T s sA KS Es R a = ho w T s sA El R KL a
  | [], [], _, _ => rfl
  | f :: KS, Ks :: KL, h, a => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.1 h
    show hoF w T s sA KS Es R (ia (rN w T s (im a R)) (rN w T sA (f Es))) = ho w T s sA El R KL (ia (rN w T s (im a R)) (rN w T sA (sI Ks El)))
    rw [h1, hoF_eq h2]

/-- shifting a model makes a natural number -/
lemma shiftN {z : ℤ} {b : ℕ} (h : 0 ≤ z + b) : ((tn (ia z (Int.ofNat b)) : ℕ) : ℤ) = z + b := by
  rw [ia_eq, tn_eq]; exact Int.toNat_of_nonneg h

/-- **cut of the high digits** when their sizes are known -/
theorem Mo.cut {w q n s : ℕ} {f : ℝ → ℝ} {N : ℤ} {B δ e : ℕ} (hn : n ≤ q) {P : ℕ → ℤ} (h1 : N = ∑ i ∈ range q, P i * (2 ^ w) ^ i) (h2 : ∑ i ∈ range q, (P i).natAbs ≤ B)
    (h3 : ∀ x : ℝ, |x| ≤ 1 → |2 ^ s * f x - ∑ i ∈ range q, (P i : ℝ) * x ^ i| ≤ δ) (he : ∀ i, n ≤ i → i < q → (P i).natAbs ≤ e) :
    Mo w n s f (∑ i ∈ range n, P i * (2 ^ w) ^ i) B (δ + (q - n) * e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨P, rfl, (Finset.sum_le_sum_of_subset (Finset.range_mono hn)).trans h2, fun x hx => ?_⟩
  have h := h3 x hx
  rw [Finset.sum_range_add] at h
  have t : |∑ i ∈ range k, (P (n + i) : ℝ) * x ^ (n + i)| ≤ k * e := by
    calc _ ≤ ∑ i ∈ range k, |(P (n + i) : ℝ) * x ^ (n + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range k, (e : ℝ) := Finset.sum_le_sum fun i hi => by
          rw [abs_mul, abs_pow]
          have b : |((P (n + i) : ℤ) : ℝ)| ≤ e := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast he (n + i) (by omega) (by have := Finset.mem_range.1 hi; omega)
          exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans b
      _ = k * e := by simp
  have r := abs_add_le (2 ^ s * f x - (∑ i ∈ range n, (P i : ℝ) * x ^ i + ∑ i ∈ range k, (P (n + i) : ℝ) * x ^ (n + i))) (∑ i ∈ range k, (P (n + i) : ℝ) * x ^ (n + i))
  have e1 : 2 ^ s * f x - (∑ i ∈ range n, (P i : ℝ) * x ^ i + ∑ i ∈ range k, (P (n + i) : ℝ) * x ^ (n + i)) + ∑ i ∈ range k, (P (n + i) : ℝ) * x ^ (n + i) = 2 ^ s * f x - ∑ i ∈ range n, (P i : ℝ) * x ^ i := by ring
  rw [e1] at r
  rw [Nat.add_sub_cancel_left]; push_cast
  linarith
end
end PU
#print axioms PU.rl2_eq
#print axioms PU.hoF_eq
#print axioms PU.Mo.cut
