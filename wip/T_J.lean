import T_I
open Finset

/-! ### rows of the matrix as linear combinations of models -/
namespace PU
open PK

/-- sum of products of two lists -/
noncomputable def dtN (l : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun a _ ih m => List.rec (motive := fun _ => ℕ) 0 (fun b t _ => Nat.add (Nat.mul a b) (ih t)) m) l
/-- a row from the shifted models `Ns`: positive coefficients `cp`, negative ones `cn`, constants `P`, `M` for the shifts -/
noncomputable def arow (P M : ℕ) (cp cn Ns : List ℕ) : ℕ := Nat.sub (Nat.add P (dtN cp Ns)) (Nat.add M (dtN cn Ns))

noncomputable section

lemma dtN_eq : ∀ (n : ℕ) (a b : ℕ → ℕ), dtN (lst n a) (lst n b) = ∑ s ∈ range n, a s * b s
  | 0, _, _ => rfl
  | n + 1, a, b => by
    rw [Finset.sum_range_succ', lst_succ, lst_succ]
    show a 0 * b 0 + dtN (lst n fun i => a (i + 1)) (lst n fun i => b (i + 1)) = _
    rw [dtN_eq n]; exact add_comm _ _

namespace Mo
variable {w q s s1 s2 : ℕ} {f : ℝ → ℝ} {N : ℤ} {B δ : ℕ}

lemma zero (w q s : ℕ) : Mo w q s (fun _ => 0) 0 0 0 := ⟨fun _ => 0, by simp, by simp, fun x _ => by simp⟩

/-- a model times a constant known up to `ε / 2^s2` -/
lemma cmul (h : Mo w q s1 f N B δ) {μ : ℝ} {m : ℤ} {ε : ℕ} (hm : |2 ^ s2 * μ - m| ≤ ε) :
    Mo w q (s1 + s2) (fun x => μ * f x) (m * N) (m.natAbs * B) (m.natAbs * δ + ε * (B + δ)) := by
  obtain ⟨P, h1, h2, h3⟩ := h
  refine ⟨fun i => m * P i, ?_, ?_, fun x hx => ?_⟩
  · rw [h1, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_congr rfl fun i _ => Int.natAbs_mul m (P i), ← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h2
  · have e : 2 ^ (s1 + s2) * (μ * f x) - ∑ i ∈ range q, ((m * P i : ℤ) : ℝ) * x ^ i =
        m * (2 ^ s1 * f x - ∑ i ∈ range q, (P i : ℝ) * x ^ i) + (2 ^ s2 * μ - m) * (2 ^ s1 * f x) := by
      have : ∑ i ∈ range q, ((m * P i : ℤ) : ℝ) * x ^ i = m * ∑ i ∈ range q, (P i : ℝ) * x ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [this, pow_add]; ring
    have b : |2 ^ s1 * f x| ≤ B + δ := by
      have := abs_add_le (∑ i ∈ range q, (P i : ℝ) * x ^ i) (2 ^ s1 * f x - ∑ i ∈ range q, (P i : ℝ) * x ^ i)
      rw [add_sub_cancel] at this
      exact this.trans (add_le_add (pol_le h2 hx) (h3 x hx))
    rw [e]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]; exact mul_le_mul_of_nonneg_left (h3 x hx) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul hm b (abs_nonneg _) (Nat.cast_nonneg _)

/-- **linear combinations** -/
theorem lin {φ : ℕ → ℝ → ℝ} {Ns : ℕ → ℤ} {Bs δs : ℕ → ℕ} {μ : ℕ → ℝ} {m : ℕ → ℤ} {ε : ℕ → ℕ} : ∀ S : ℕ, (∀ t < S, Mo w q s1 (φ t) (Ns t) (Bs t) (δs t)) → (∀ t < S, |2 ^ s2 * μ t - m t| ≤ ε t) →
    Mo w q (s1 + s2) (fun x => ∑ t ∈ range S, μ t * φ t x) (∑ t ∈ range S, m t * Ns t) (∑ t ∈ range S, (m t).natAbs * Bs t) (∑ t ∈ range S, ((m t).natAbs * δs t + ε t * (Bs t + δs t)))
  | 0, _, _ => by simpa using zero w q (s1 + s2)
  | S + 1, h, hm => by
    simp only [Finset.sum_range_succ]
    exact (lin S (fun t ht => h t (by omega)) fun t ht => hm t (by omega)).add ((h S (by omega)).cmul (hm S (by omega)))
end Mo

/-- digits of a row of models with a shift in every digit -/
lemma row_dig {w D N K : ℕ} (hw : 2 < w) (hD : 0 < D) (hK : K < 2 ^ (w - 2)) {q : ℕ} (hq : q ≤ D) {an : ℕ → ℤ}
    (h : ∀ j < N, ∃ P : ℕ → ℤ, an j = ∑ i ∈ range q, P i * (2 ^ w) ^ i ∧ ∑ i ∈ range q, (P i).natAbs ≤ K) :
    ∃ e : ℕ → ℕ, (∀ t < D * N, e t < 2 ^ w) ∧ ∑ j ∈ range N, an j * ((2 : ℤ) ^ (w * D)) ^ j + (rep w (2 ^ (w - 2)) (D * N) : ℕ) = (dv w e (D * N) : ℕ) := by
  choose! P p1 p2 using h
  have b : ∀ j < N, ∀ i < q, (P j i).natAbs ≤ K := fun j hj i hi => (Finset.single_le_sum (f := fun i => (P j i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)).trans (p2 j hj)
  have pw : (2 : ℕ) ^ w = 4 * 2 ^ (w - 2) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  let p : ℕ → ℕ → ℤ := fun j i => if i < q then P j i else 0
  have pb : ∀ t < D * N, -(2 ^ (w - 2) : ℤ) < p (t / D) (t % D) ∧ p (t / D) (t % D) < 2 ^ (w - 2) := fun t ht => by
    have hj := Nat.div_lt_of_lt_mul ht
    show -(2 ^ (w - 2) : ℤ) < (if t % D < q then P (t / D) (t % D) else 0) ∧ (if t % D < q then P (t / D) (t % D) else 0) < 2 ^ (w - 2)
    split_ifs with hi
    · have h1 := (b _ hj _ hi).trans_lt hK
      have h2 : ((P (t / D) (t % D)).natAbs : ℤ) < 2 ^ (w - 2) := by exact_mod_cast h1
      rw [← Int.abs_eq_natAbs] at h2
      exact abs_lt.1 h2
    · constructor <;> [exact neg_lt_zero.2 (by positivity); positivity]
  refine ⟨fun t => (p (t / D) (t % D) + 2 ^ (w - 2)).toNat, fun t ht => ?_, ?_⟩
  · have := pb t ht
    have h3 : (p (t / D) (t % D) + 2 ^ (w - 2)).toNat < 2 * 2 ^ (w - 2) := by
      rw [Int.toNat_lt (by linarith [this.1])]; push_cast; linarith [this.2]
    show (p (t / D) (t % D) + 2 ^ (w - 2)).toNat < 2 ^ w
    omega
  · rw [dv_int, rep_dv, dv_int]
    have e1 : ∑ j ∈ range N, an j * ((2 : ℤ) ^ (w * D)) ^ j = ∑ t ∈ range (D * N), p (t / D) (t % D) * (2 ^ w) ^ t := by
      rw [flat hD p (2 ^ w : ℤ) N]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show (2 : ℤ) ^ (w * D) = (2 ^ w) ^ D from pow_mul _ _ _, p1 j (Finset.mem_range.1 hj)]
      congr 1
      refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_subset (Finset.range_mono hq) fun i _ hi => ?_)
      · show _ = (if i < q then P j i else 0) * _; rw [if_pos (Finset.mem_range.1 hi)]
      · show (if i < q then P j i else 0) * _ = 0; rw [if_neg (by simpa using hi), zero_mul]
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := pb t (Finset.mem_range.1 ht)
    rw [Int.toNat_of_nonneg (by linarith [this.1])]; push_cast; ring

/-- **a row computed with natural numbers only** -/
theorem arow_eq {S : ℕ} {cp cn Nn Bn : ℕ → ℕ} {Ns : ℕ → ℤ} {AB P M : ℕ} (hN : ∀ t < S, (Nn t : ℤ) = Ns t + Bn t)
    (hP : P = AB + ∑ t ∈ range S, cn t * Bn t) (hM : M = ∑ t ∈ range S, cp t * Bn t)
    (h0 : 0 ≤ ∑ t ∈ range S, ((cp t : ℤ) - cn t) * Ns t + AB) :
    (arow P M (lst S cp) (lst S cn) (lst S Nn) : ℤ) = ∑ t ∈ range S, ((cp t : ℤ) - cn t) * Ns t + AB := by
  have e1 : ((P + ∑ t ∈ range S, cp t * Nn t : ℕ) : ℤ) - ((M + ∑ t ∈ range S, cn t * Nn t : ℕ) : ℤ) = ∑ t ∈ range S, ((cp t : ℤ) - cn t) * Ns t + AB := by
    rw [hP, hM]; push_cast
    have r1 : ∑ t ∈ range S, (cp t : ℤ) * Nn t = ∑ t ∈ range S, (cp t : ℤ) * Ns t + ∑ t ∈ range S, (cp t : ℤ) * Bn t := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t ht => by rw [hN t (Finset.mem_range.1 ht)]; ring
    have r2 : ∑ t ∈ range S, (cn t : ℤ) * Nn t = ∑ t ∈ range S, (cn t : ℤ) * Ns t + ∑ t ∈ range S, (cn t : ℤ) * Bn t := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t ht => by rw [hN t (Finset.mem_range.1 ht)]; ring
    have r3 : ∑ t ∈ range S, ((cp t : ℤ) - cn t) * Ns t = ∑ t ∈ range S, (cp t : ℤ) * Ns t - ∑ t ∈ range S, (cn t : ℤ) * Ns t := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [r1, r2, r3]; ring
  show ((P + dtN (lst S cp) (lst S Nn) - (M + dtN (lst S cn) (lst S Nn)) : ℕ) : ℤ) = _
  rw [dtN_eq, dtN_eq, Nat.cast_sub (by have := e1 ▸ h0; have h' := sub_nonneg.1 this; exact_mod_cast h')]
  exact e1

end
end PU
#print axioms PU.Mo.lin
#print axioms PU.row_dig
#print axioms PU.arow_eq
