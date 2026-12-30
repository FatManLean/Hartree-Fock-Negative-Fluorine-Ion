import S_A
open Finset

/-! ### the test of a cell proves the inequality for larger potentials and smaller penalties -/
namespace HR

lemma Mx_mono {m L n : ℕ} {e : Fin n → Ix m L} (he : Function.Injective e) {r ka W W' R1 R2 q2 lam : ℝ} {g : ℝ → ℝ} {b b' : ℕ → ℝ} (hW : W ≤ W') (hb : ∀ l ∈ Finset.Icc m L, b' l ≤ b l) (z : Fin n → ℝ) :
    ∑ i, ∑ j, Mx m L r ka W R1 R2 q2 lam g b (e i) (e j) * z i * z j ≤ ∑ i, ∑ j, Mx m L r ka W' R1 R2 q2 lam g b' (e i) (e j) * z i * z j := by
  set δ : Fin n → ℝ := fun i => match e i with
    | .inl l => (W' - W) + (b l - b' l)
    | .inr _ => 0 with hδ
  have d0 : ∀ i, 0 ≤ δ i := fun i => by
    rw [hδ]; dsimp only
    rcases e i with l | q
    · have := hb l l.2; simp only; linarith
    · exact le_rfl
  have key : ∀ i j, Mx m L r ka W' R1 R2 q2 lam g b' (e i) (e j) - Mx m L r ka W R1 R2 q2 lam g b (e i) (e j) = if i = j then δ i else 0 := fun i j => by
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, hδ]; dsimp only
      rcases e i with l | q
      · unfold Mx; simp only [if_true]; ring
      · unfold Mx; simp only [sub_self]
    · rw [if_neg h]
      have ne : e i ≠ e j := fun k => h (he k)
      rcases h1 : e i with l | q <;> rcases h2 : e j with l' | q'
      · have : l ≠ l' := fun k => ne (by rw [h1, h2, k])
        unfold Mx; simp only [if_neg this, sub_self]
      · unfold Mx; simp only [sub_self]
      · unfold Mx; simp only [sub_self]
      · unfold Mx; simp only [sub_self]
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => show _ = (if i = j then δ i else 0) * (z i * z j) by rw [← key i j]; ring]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact mul_nonneg (d0 i) (mul_self_nonneg _)
end HR

namespace HU
lemma Xq_mono {n k : ℕ} {M M' : ℝ → Fin n → Fin n → ℝ} {N : ℝ → Fin n → Fin k → ℝ} {r : ℝ} {S dS G : Fin n ⊕ Fin k → Fin n ⊕ Fin k → ℝ} {e K z : Fin n ⊕ Fin k → ℝ}
    (h : ∑ i, ∑ j, M r i j * z (.inl i) * z (.inl j) ≤ ∑ i, ∑ j, M' r i j * z (.inl i) * z (.inl j)) : Xq r (Ab M N r) S dS G e K z ≤ Xq r (Ab M' N r) S dS G e K z := by
  have s : ∀ M : ℝ → Fin n → Fin n → ℝ, qf (Ab M N r) z = r ^ 2 * (∑ i, ∑ j, M r i j * z (.inl i) * z (.inl j)) +
      (∑ i, ∑ a, r ^ 2 * N r i a * z (.inl i) * z (.inr a) + ∑ a, ∑ i, r ^ 2 * N r i a * z (.inr a) * z (.inl i)) := fun M => by
    unfold qf
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_sum_type, Ab, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  unfold Xq
  rw [s M, s M']
  have := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  linarith
end HU
#print axioms HR.Mx_mono
#print axioms HU.Xq_mono
