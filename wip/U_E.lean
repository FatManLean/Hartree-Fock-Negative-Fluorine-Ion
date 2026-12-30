import U_D
open Finset MvPolynomial

/-! ### reading one row: norm and diagonal digit -/
namespace PU
open PK

noncomputable section

/-- digits of a stored polynomial, all slots -/
lemma digits2 {R : Lay} {P : Q} {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ} (h : Good R P N D K) (hD : ∀ i, D i < R.d i) :
    ∃ c : ℕ → ℤ, N = ∑ i ∈ range R.size, c i * (2 ^ R.w) ^ i ∧ (∀ i < R.size, (c i).natAbs ≤ K) ∧
      ∀ e : Fin 4 →₀ ℕ, (∀ i, e i < R.d i) → c (R.code e) = P.coeff e := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := h.digits hD
  have lt : ∀ e ∈ P.support, ∀ i, e i < R.d i := fun e he i => (h.deg e he i).trans_lt (hD i)
  have inj : Set.InjOn (fun e : Fin 4 →₀ ℕ => R.code e) P.support := fun a ha b hb k => DFunLike.coe_injective (code_inj (lt a ha) (lt b hb) k)
  have sub : P.support.image (fun e : Fin 4 →₀ ℕ => R.code e) ⊆ range R.size := fun i hi => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hi
    exact mem_range.2 (code_lt (lt e he))
  refine ⟨c, h1, fun i hi => (Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.2 hi)).trans (h2.le.trans h.nrm), fun e he => ?_⟩
  by_cases hs : e ∈ P.support
  · exact h3 e hs
  · rw [notMem_support_iff.1 hs]
    have hn : R.code e ∉ P.support.image (fun e : Fin 4 →₀ ℕ => R.code e) := fun hi => by
      obtain ⟨f, hf, k⟩ := Finset.mem_image.1 hi
      have : f = e := DFunLike.coe_injective (code_inj (lt f hf) he k)
      exact hs (this ▸ hf)
    have s1 : ∑ i ∈ P.support.image (fun e : Fin 4 →₀ ℕ => R.code e), (c i).natAbs = n1 P := by
      rw [Finset.sum_image inj]; exact Finset.sum_congr rfl fun f hf => by rw [h3 f hf]
    have s2 : ∑ i ∈ insert (R.code e) (P.support.image fun e : Fin 4 →₀ ℕ => R.code e), (c i).natAbs ≤ n1 P := by
      rw [← h2]
      refine Finset.sum_le_sum_of_subset (Finset.insert_subset (mem_range.2 (code_lt he)) sub)
    rw [Finset.sum_insert hn, s1] at s2
    exact Int.natAbs_eq_zero.1 (by omega)

lemma n1_const (P : Q) : n1 (P - C (P.coeff 0)) + (P.coeff 0).natAbs ≤ n1 P := by
  classical
  have e : ∀ u, (P - C (P.coeff 0)).coeff u = if u = 0 then 0 else P.coeff u := fun u => by
    rw [coeff_sub, coeff_C]; split_ifs with h1 h2 h2
    · rw [← h1]; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring
  have s : (P - C (P.coeff 0)).support ⊆ P.support := fun u hu => by
    rw [mem_support_iff, e] at hu; rw [mem_support_iff]; split_ifs at hu with k
    · exact absurd rfl hu
    · exact hu
  rw [n1_of_subset _ s, n1]
  by_cases h0 : (0 : Fin 4 →₀ ℕ) ∈ P.support
  · rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase P.support (fun u => (P.coeff u).natAbs) h0, e, if_pos rfl]
    have : ∑ x ∈ P.support.erase 0, ((P - C (P.coeff 0)).coeff x).natAbs = ∑ x ∈ P.support.erase 0, (P.coeff x).natAbs :=
      Finset.sum_congr rfl fun u hu => by rw [e, if_neg (Finset.ne_of_mem_erase hu)]
    rw [this]; simp; omega
  · have z := notMem_support_iff.1 h0
    have : ∑ u ∈ P.support, ((P - C (P.coeff 0)).coeff u).natAbs ≤ ∑ u ∈ P.support, (P.coeff u).natAbs :=
      Finset.sum_le_sum fun u hu => by
        rw [e]; split_ifs with k
        · simp
        · exact le_rfl
    rw [z] at this ⊢
    simpa using this

/-- **shifted row**: every number read off the shifted integer -/
theorem row_read {R : Lay} {m : ℕ} {e : ℕ → Q} (h0 : ∀ j < m, ∀ u ∈ (e j).support, u 2 = 0) {N : ℤ} {D : Fin 4 → ℕ} {K : ℕ}
    (h : Good R (rowP m e) N D K) (hD : ∀ i, D i < R.d i) (hw : 1 < R.w) (hK : K < 2 ^ (R.w - 1)) {H Mx : ℕ} (hH : H = rep R.w (2 ^ (R.w - 1)) R.size) (hM : (Mx : ℤ) = N + H)
    {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∑ j ∈ range m, |evr x (e j)| ≤ PK.asum R.w R.size N ∧ Mx < 2 ^ (R.w * R.size) ∧
      ∀ i < m, i < R.d 2 → 2 * ((Mx / 2 ^ (R.w * (R.st 2 * i)) % 2 ^ R.w : ℕ) : ℝ) - 2 * 2 ^ (R.w - 1) - PK.asum R.w R.size N ≤ evr x (e i) - ∑ j ∈ (range m).erase i, |evr x (e j)| := by
  classical
  have as := h.asum hD hw hK
  obtain ⟨c, hN, hc, he⟩ := digits2 h hD
  have pw : (2 : ℕ) ^ R.w = 2 * 2 ^ (R.w - 1) := by rw [← pow_succ']; congr 1; omega
  let f : ℕ → ℕ := fun i => (c i + 2 ^ (R.w - 1)).toNat
  have cb : ∀ i < R.size, -(2 ^ (R.w - 1) : ℤ) < c i ∧ c i < 2 ^ (R.w - 1) := fun i hi => by
    have h1 := hc i hi
    have h2 : ((c i).natAbs : ℤ) < 2 ^ (R.w - 1) := by exact_mod_cast h1.trans_lt hK
    have h3 := Int.abs_eq_natAbs (c i)
    exact ⟨by linarith [neg_abs_le (c i)], by linarith [le_abs_self (c i)]⟩
  have hf : ∀ i < R.size, ((f i : ℕ) : ℤ) = c i + 2 ^ (R.w - 1) := fun i hi => Int.toNat_of_nonneg (by linarith [(cb i hi).1])
  have hf' : ∀ i < R.size, f i < 2 ^ R.w := fun i hi => by
    have := (cb i hi).2
    zify; rw [hf i hi, ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow, pw]; push_cast; linarith
  have hMd : Mx = dv R.w f R.size := by
    have : (Mx : ℤ) = (dv R.w f R.size : ℕ) := by
      rw [hM, hN, hH, rep_dv, dv_int, dv_int, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [hf i (mem_range.1 hi)]; push_cast; ring
    exact_mod_cast this
  refine ⟨row_sum h0 h hD hw hK hx, by rw [hMd]; exact dv_lt _ _ _ hf', fun i hi hi2 => ?_⟩
  -- the digit is the constant coefficient
  have sl : R.code (Finsupp.single (2 : Fin 4) i) = R.st 2 * i := by
    unfold Lay.code Lay.st
    simp [Finsupp.single_apply, mul_assoc]
  have dp : ∀ j : Fin 4, 0 < R.d j := fun j => (Nat.zero_le _).trans_lt (hD j)
  have sb : ∀ j, (Finsupp.single (2 : Fin 4) i : Fin 4 →₀ ℕ) j < R.d j := fun j => by
    by_cases k : j = 2
    · subst k; simpa using hi2
    · rw [Finsupp.single_apply, if_neg (Ne.symm k)]; exact dp j
  have ce := he _ sb
  rw [sl] at ce
  have cr : (rowP m e).coeff (Finsupp.single 2 i) = (e i).coeff 0 := by
    have := coeff_row h0 hi (u := 0) rfl
    rwa [zero_add] at this
  rw [cr] at ce
  have lt : R.st 2 * i < R.size := by rw [← sl]; exact code_lt sb
  have dg : Mx / 2 ^ (R.w * (R.st 2 * i)) % 2 ^ R.w = f (R.st 2 * i) := by rw [hMd]; exact dig_dv _ f hf' _ lt
  have dr : ((Mx / 2 ^ (R.w * (R.st 2 * i)) % 2 ^ R.w : ℕ) : ℝ) = ((e i).coeff 0 : ℤ) + 2 ^ (R.w - 1) := by
    rw [dg]; have := hf _ lt; rw [ce] at this; exact_mod_cast this
  rw [dr, as]
  set a := (e i).coeff 0
  have ec : evr x (C a) = (a : ℝ) := by rw [evr, coe_eval₂Hom, eval₂_C]; simp
  have b1 : |evr x (e i) - a| ≤ n1 (e i - C a) := by rw [← ec, ← map_sub]; exact abs_eval_le _ hx
  have b2 : (n1 (e i - C a) : ℝ) + |(a : ℝ)| ≤ n1 (e i) := by
    have := n1_const (e i)
    have h2 : ((n1 (e i - C a) + a.natAbs : ℕ) : ℝ) ≤ n1 (e i) := by exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] at h2; exact h2
  have b3 : ∑ j ∈ (range m).erase i, |evr x (e j)| ≤ ∑ j ∈ (range m).erase i, (n1 (e j) : ℝ) := Finset.sum_le_sum fun j _ => abs_eval_le _ hx
  have b4 : (n1 (e i) : ℝ) + ∑ j ∈ (range m).erase i, (n1 (e j) : ℝ) ≤ n1 (rowP m e) := by
    rw [Finset.add_sum_erase _ (fun j => (n1 (e j) : ℝ)) (Finset.mem_range.2 hi)]; exact_mod_cast n1_row h0
  linarith [neg_abs_le (evr x (e i) - a), le_abs_self (a : ℝ)]

end

/-- norm of a shifted part of a row with `m` columns -/
def asN (c : UC) (m Mx : ℕ) : ℕ :=
  Nat.mod (Nat.sub (Nat.add (Nat.mul 2 (Nat.land Mx (Nat.mul (Nat.div (Nat.land Mx (c.H m)) c.h1) (Nat.sub c.h1 1)))) (c.H m)) Mx) (Nat.sub (Nat.pow 2 c.w) 1)

lemma H_eq (c : UC) (hw : 0 < c.w) (m : ℕ) : c.H m = rep c.w (2 ^ (c.w - 1)) (c.Dx * m) := rep_div hw _ _

lemma asN_eq (c : UC) (hw : 0 < c.w) (m Mx : ℕ) {N : ℤ} (h : (Mx : ℤ) = N + c.H m) : asN c m Mx = PK.asum c.w (c.Dx * m) N := by
  unfold PK.asum posp
  have e : N + (rep c.w (2 ^ (c.w - 1)) (c.Dx * m) : ℕ) = Mx := by rw [← H_eq c hw, h]
  simp only [e, Int.toNat_natCast]
  rw [← H_eq c hw]
  show (2 * (Mx &&& ((Mx &&& c.H m) / 2 ^ (c.w - 1) * (2 ^ (c.w - 1) - 1))) + c.H m - Mx) % (2 ^ c.w - 1) = _
  congr 1
  have : N = Mx - c.H m := by linarith
  rw [this]
  omega

end PU

#print axioms PU.row_read
#print axioms PU.asN_eq
