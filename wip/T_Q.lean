import T_P
open Finset

/-! ### rows of the matrix and of the couplings in the form of the cell theorem -/
namespace PU
open PK

noncomputable section

lemma dtN_min : ∀ (a b : ℕ) (f g : ℕ → ℕ), dtN (lst a f) (lst b g) = ∑ s ∈ range (min a b), f s * g s
  | 0, b, _, _ => by rw [Nat.zero_min]; rfl
  | a + 1, 0, f, g => by rw [Nat.min_zero, lst_succ]; rfl
  | a + 1, b + 1, f, g => by
    rw [Nat.succ_min_succ, Finset.sum_range_succ', lst_succ, lst_succ]
    show f 0 * g 0 + dtN (lst a fun i => f (i + 1)) (lst b fun i => g (i + 1)) = _
    rw [dtN_min a b]; exact add_comm _ _

/-- **one row**: short coefficient lists, a constant `K`, and one more coefficient `bt` in front of the number `jb` -/
theorem arow_ext {S sp sn : ℕ} (hp : sp ≤ S) (hn : sn ≤ S) {cp cn Nn Bn : ℕ → ℕ} {Ns : ℕ → ℤ} (hN : ∀ t < S, (Nn t : ℤ) = Ns t + Bn t) {AB K bt jb P M : ℕ} (hj : jb < S)
    (hP : P = AB + ∑ t ∈ range sn, cn t * Bn t + K) (hM : M = ∑ t ∈ range sp, cp t * Bn t)
    (h0 : 0 ≤ ∑ t ∈ range sp, (cp t : ℤ) * Ns t - ∑ t ∈ range sn, (cn t : ℤ) * Ns t + K - bt * Ns jb + AB) :
    (arow (Nat.add P (Nat.mul bt (Bn jb))) (Nat.add M (Nat.mul bt (Nn jb))) (lst sp cp) (lst sn cn) (lst S Nn) : ℤ) =
      ∑ t ∈ range sp, (cp t : ℤ) * Ns t - ∑ t ∈ range sn, (cn t : ℤ) * Ns t + K - bt * Ns jb + AB := by
  have r1 : ∑ t ∈ range sp, (cp t : ℤ) * Nn t = ∑ t ∈ range sp, (cp t : ℤ) * Ns t + ∑ t ∈ range sp, (cp t : ℤ) * Bn t := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t ht => by rw [hN t ((Finset.mem_range.1 ht).trans_le hp)]; ring
  have r2 : ∑ t ∈ range sn, (cn t : ℤ) * Nn t = ∑ t ∈ range sn, (cn t : ℤ) * Ns t + ∑ t ∈ range sn, (cn t : ℤ) * Bn t := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t ht => by rw [hN t ((Finset.mem_range.1 ht).trans_le hn)]; ring
  have e1 : ((P + bt * Bn jb + ∑ t ∈ range sp, cp t * Nn t : ℕ) : ℤ) - ((M + bt * Nn jb + ∑ t ∈ range sn, cn t * Nn t : ℕ) : ℤ) =
      ∑ t ∈ range sp, (cp t : ℤ) * Ns t - ∑ t ∈ range sn, (cn t : ℤ) * Ns t + K - bt * Ns jb + AB := by
    rw [hP, hM]; push_cast; rw [r1, r2, hN jb hj]; ring
  show ((P + bt * Bn jb + dtN (lst sp cp) (lst S Nn) - (M + bt * Nn jb + dtN (lst sn cn) (lst S Nn)) : ℕ) : ℤ) = _
  rw [dtN_min, dtN_min, min_eq_left hp, min_eq_left hn, Nat.cast_sub (by have h' := sub_nonneg.1 (e1 ▸ h0); exact_mod_cast h')]
  exact e1

/-- **the row as needed by the cell theorem** -/
theorem row_ok {w D N q s KA S sp sn : ℕ} (hw : 2 < w) (hD : 0 < D) (hq : q ≤ D) (hK : KA < 2 ^ (w - 2)) {fA : ℕ → ℝ → ℝ} {an : ℕ → ℤ} {δA : ℕ → ℕ}
    (hA : ∀ j < N, Mo w q s (fA j) (an j) KA (δA j)) (hp : sp ≤ S) (hn : sn ≤ S) {cp cn Nn Bn : ℕ → ℕ} {Ns : ℕ → ℤ} (hN : ∀ t < S, (Nn t : ℤ) = Ns t + Bn t) {K bt jb P M : ℕ} (hj : jb < S)
    (hP : P = rep w (2 ^ (w - 2)) (D * N) + ∑ t ∈ range sn, cn t * Bn t + K) (hM : M = ∑ t ∈ range sp, cp t * Bn t)
    (id : ∑ t ∈ range sp, (cp t : ℤ) * Ns t - ∑ t ∈ range sn, (cn t : ℤ) * Ns t + K - bt * Ns jb = ∑ j ∈ range N, an j * ((2 : ℤ) ^ (w * D)) ^ j) :
    (arow (Nat.add P (Nat.mul bt (Bn jb))) (Nat.add M (Nat.mul bt (Nn jb))) (lst sp cp) (lst sn cn) (lst S Nn) : ℤ) =
      ∑ j ∈ range N, an j * ((2 : ℤ) ^ (w * D)) ^ j + (rep w (2 ^ (w - 2)) (D * N) : ℕ) := by
  obtain ⟨e, _, h⟩ := row_dig (N := N) hw hD hK hq (an := an) fun j hj => by obtain ⟨P, h1, h2, _⟩ := (hA j hj).ex; exact ⟨P, h1, h2⟩
  rw [arow_ext hp hn hN hj hP hM (by rw [id, h]; exact Int.natCast_nonneg _), id]

/-- packed coefficients of a row: positive and negative parts -/
def ppos (u N : ℕ) (c : ℕ → ℤ) : ℕ := ∑ j ∈ range N, (c j).toNat * (2 ^ u) ^ j
def pneg (u N : ℕ) (c : ℕ → ℤ) : ℕ := ∑ j ∈ range N, (-c j).toNat * (2 ^ u) ^ j
lemma ppos_sub (u N : ℕ) (c : ℕ → ℤ) : (ppos u N c : ℤ) - pneg u N c = ∑ j ∈ range N, c j * ((2 : ℤ) ^ u) ^ j := by
  unfold ppos pneg; push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (((c j).toNat : ℕ) : ℤ) - (((-c j).toNat : ℕ) : ℤ) = c j := by omega
  push_cast at this
  rw [← sub_mul]; congr 1

/-- the identity of a row from the coefficient matrix `cm t j` (difference of the lists), the constant and the extra coefficient -/
lemma row_sum {u N S sp sn : ℕ} (hp : sp ≤ S) (hn : sn ≤ S) {cp cn : ℕ → ℕ} {cm : ℕ → ℕ → ℤ} {Ns : ℕ → ℤ} {r : ℕ} (hr : r < N) {k : ℕ} {bt jb : ℕ}
    (hc : ∀ t < S, ((if t < sp then cp t else 0 : ℕ) : ℤ) - ((if t < sn then cn t else 0 : ℕ) : ℤ) = ∑ j ∈ range N, cm t j * ((2 : ℤ) ^ u) ^ j) :
    ∑ t ∈ range sp, (cp t : ℤ) * Ns t - ∑ t ∈ range sn, (cn t : ℤ) * Ns t + ((k * (2 ^ u) ^ r : ℕ) : ℤ) - ((bt * (2 ^ u) ^ r : ℕ) : ℤ) * Ns jb =
      ∑ j ∈ range N, (∑ t ∈ range S, cm t j * Ns t + (if j = r then (k : ℤ) - bt * Ns jb else 0)) * ((2 : ℤ) ^ u) ^ j := by
  have ext : ∀ {n : ℕ}, n ≤ S → ∀ f : ℕ → ℕ, ∑ t ∈ range n, (f t : ℤ) * Ns t = ∑ t ∈ range S, ((if t < n then f t else 0 : ℕ) : ℤ) * Ns t := fun {n} h f => by
    refine (Finset.sum_congr rfl fun t ht => by rw [if_pos (Finset.mem_range.1 ht)]).trans (Finset.sum_subset (Finset.range_mono h) fun t _ ht => ?_)
    rw [if_neg (by simpa using ht)]; simp
  rw [ext hp, ext hn, ← Finset.sum_sub_distrib]
  have e1 : ∑ t ∈ range S, (((if t < sp then cp t else 0 : ℕ) : ℤ) * Ns t - ((if t < sn then cn t else 0 : ℕ) : ℤ) * Ns t) = ∑ t ∈ range S, ∑ j ∈ range N, cm t j * Ns t * ((2 : ℤ) ^ u) ^ j :=
    Finset.sum_congr rfl fun t ht => by rw [← sub_mul, hc t (Finset.mem_range.1 ht), Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, Finset.sum_comm]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (range N) r, if_pos (Finset.mem_range.2 hr)]
  push_cast; ring

/-! couplings -/

lemma rep_int (w m n : ℕ) : ((rep w m n : ℕ) : ℤ) = ∑ i ∈ range n, (m : ℤ) * (2 ^ w) ^ i := by rw [rep_dv, dv_int]

/-- a model plus `2^b` in every digit is a natural number -/
lemma shift_nn {w q s B b : ℕ} {f : ℝ → ℝ} {N : ℤ} {δ : ℕ} (h : Mo w q s f N B δ) (hB : B ≤ 2 ^ b) : 0 ≤ N + (rep w (2 ^ b) q : ℕ) := by
  obtain ⟨P, h1, h2, _⟩ := h
  rw [h1, rep_int, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [← add_mul]
  refine mul_nonneg ?_ (by positivity)
  have a := (Finset.single_le_sum (f := fun i => (P i).natAbs) (fun _ _ => Nat.zero_le _) hi).trans (h2.trans hB)
  have a' : ((P i).natAbs : ℤ) ≤ 2 ^ b := by exact_mod_cast a
  rw [← Int.abs_eq_natAbs] at a'
  push_cast; linarith [(abs_le.1 a').1]

/-- packed coupling with one nonzero column `al < q0` -/
lemma gb_ok {w D q s B b N q0 al : ℕ} (hal : al < q0) (hq0 : q0 ≤ N) {f : ℝ → ℝ} {g : ℤ} {δ : ℕ} (h : Mo w q s f g B δ) (hB : B ≤ 2 ^ b) :
    ((tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul w D) al))) g) (Int.ofNat (∑ j ∈ range q0, rep w (2 ^ b) q * (2 ^ (w * D)) ^ j))) : ℕ) : ℤ) =
      ∑ j ∈ range N, (if j = al then g else 0) * ((2 : ℤ) ^ (w * D)) ^ j + ((∑ j ∈ range q0, rep w (2 ^ b) q * (2 ^ (w * D)) ^ j : ℕ) : ℤ) := by
  have e : im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul w D) al))) g = g * ((2 : ℤ) ^ (w * D)) ^ al := by
    rw [im_eq]; show ((2 ^ (w * D * al) : ℕ) : ℤ) * g = _; push_cast; rw [pow_mul]; ring
  have r : ∑ j ∈ range N, (if j = al then g else 0) * ((2 : ℤ) ^ (w * D)) ^ j = g * ((2 : ℤ) ^ (w * D)) ^ al := by
    simp only [ite_mul, zero_mul]; rw [Finset.sum_ite_eq' (range N) al, if_pos (Finset.mem_range.2 (hal.trans_le hq0))]
  have nn := shift_nn h hB
  have ge : rep w (2 ^ b) q * (2 ^ (w * D)) ^ al ≤ ∑ j ∈ range q0, rep w (2 ^ b) q * (2 ^ (w * D)) ^ j :=
    Finset.single_le_sum (f := fun j => rep w (2 ^ b) q * (2 ^ (w * D)) ^ j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hal)
  rw [shiftN, e, r]
  rw [e]
  have ge' : ((rep w (2 ^ b) q : ℕ) : ℤ) * (2 ^ (w * D)) ^ al ≤ ((∑ j ∈ range q0, rep w (2 ^ b) q * (2 ^ (w * D)) ^ j : ℕ) : ℤ) := by exact_mod_cast ge
  nlinarith [mul_nonneg nn (show (0 : ℤ) ≤ (2 ^ (w * D)) ^ al by positivity)]

end
end PU
#print axioms PU.row_ok
#print axioms PU.row_sum
#print axioms PU.gb_ok
