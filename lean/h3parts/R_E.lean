import R_D
open Finset

/-! ### angular sums of a row from its packed coefficients -/
namespace PU
open PK
noncomputable section

lemma mod_ones (X : ℕ) (hX : 1 < X) (n : ℕ) (a : ℕ → ℕ) (h : ∑ j ∈ range n, a j < X - 1) : (∑ j ∈ range n, a j * X ^ j) % (X - 1) = ∑ j ∈ range n, a j := by
  have e : ∑ j ∈ range n, a j * X ^ j ≡ ∑ j ∈ range n, a j [MOD X - 1] := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ih.add ?_
      have x1 : X ≡ 1 [MOD X - 1] := (Nat.modEq_iff_dvd' hX.le).2 dvd_rfl |>.symm
      have := (x1.pow n).mul_left (a n)
      simpa using this
  rw [e, Nat.mod_eq_of_lt h]

lemma prF_mod {n : ℕ} {f : ℕ → ℤ} (hn : n ≤ 1000) (hf : ∀ j < n, (f j).natAbs ≤ 2 ^ 36) : prF (lst n f) % (2 ^ 3024 - 1) = ∑ j ∈ range n, (f j).toNat := by
  have e : prF (lst n f) = ∑ j ∈ range n, (f j).toNat * (2 ^ 3024) ^ j := by
    unfold prF; rw [mp_eq, pN_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [tn_eq]; rfl
  have p : (1 : ℕ) < 2 ^ 3024 := Nat.one_lt_two_pow (by norm_num)
  rw [e, mod_ones _ p]
  have b : ∑ j ∈ range n, (f j).toNat ≤ 2 ^ 46 := by
    calc _ ≤ ∑ j ∈ range n, 2 ^ 36 := Finset.sum_le_sum fun j hj => by have := hf j (Finset.mem_range.1 hj); omega
      _ = n * 2 ^ 36 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ 10 * 2 ^ 36 := Nat.mul_le_mul_right _ (hn.trans (by norm_num))
      _ = 2 ^ 46 := by rw [← pow_add]
  have h2 : (2 : ℕ) ^ 47 ≤ 2 ^ 3024 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h3 : (2 : ℕ) ^ 47 = 2 ^ 46 + 2 ^ 46 := by norm_num
  have h4 : 1 < 2 ^ 46 := by norm_num
  omega

/-- sums of the angular coefficients of a row -/
def rtl (M nK : ℕ) (R : RW) : List ℕ := zp (fun p n => Nat.add (Nat.mod p M) (Nat.mod n M)) (tk nK (dp 6 R.cp)) (tk nK (dp 6 R.cn))

theorem rtl_ok {m L nc n N AB BI s na i : ℕ} {a : ℕ → ℕ} {v : Bool} (hi : i < nc) (hnc : nc ≤ n) (hc : nc ≤ 1000) (hN : n ≤ N) (hna : nc + (2 * L + 1) ≤ na)
    (hk : tbk (tbR s nc (2 * L + 1) (lst na fun i => ((a i : ℕ) : ℤ)) i) = true) :
    ∃ S : ℕ → ℕ, rtl (2 ^ 3024 - 1) (2 * L + 1) (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i) = lst (2 * L + 1) S ∧ ∀ k < 2 * L + 1, ∑ j ∈ range N, (cmS m L nc n s (αS a na s m) i (6 + k) j).natAbs ≤ S k := by
  set α := αS a na s m with hα
  have ea : lst na (fun i => ((a i : ℕ) : ℤ)) = lst na α := lst_congr fun i hi => by show _ = (if i < na then ((a i : ℕ) : ℤ) else _); rw [if_pos hi]
  rw [ea] at hk ⊢
  have tb := tbR_eq (s := s) (nc := nc) (i := i) (by omega) hna α
  set x : ℕ → ℕ → ℤ := fun t j => iq (vs (2 ^ s) α (evI s i) t j) (2 ^ (s - 34)) with hx
  have sm : ∀ t < 2 * L + 1, ∀ j < nc, (x t j).natAbs ≤ 2 ^ 35 := fun t ht j hj => by
    rw [tb] at hk; exact tbk_is _ _ _ hk t ht j hj
  have sm' : ∀ t < 2 * L + 1, ∀ j < nc, (x t j).natAbs ≤ 2 ^ 36 := fun t ht j hj => (sm t ht j hj).trans (by norm_num)
  refine ⟨fun k => prF (neL (lst nc (x k))) % (2 ^ 3024 - 1) + prF (lst nc (x k)) % (2 ^ 3024 - 1), ?_, fun k hk' => ?_⟩
  · have ec : (RLf m L nc n AB BI s (lst na α) v i).cp = app (cp6 m nc n i) (app (mp (fun x => prF (neL x)) (lst (2 * L + 1) fun t => lst nc (x t))) (mp (srP m nc n i) (io (nbS m) 0))) := by
      unfold RLf; rw [if_pos hi, tb]; rfl
    have ed : (RLf m L nc n AB BI s (lst na α) v i).cn = app (cn6 m nc n i) (mp prF (lst (2 * L + 1) fun t => lst nc (x t))) := by
      unfold RLf; rw [if_pos hi, tb]; rfl
    unfold rtl
    rw [ec, ed, cp6_eq, cn6_eq, io_eq, mp_eq, mp_eq, mp_eq, app_eq, app_eq, app_eq, dp_lst (by omega), dp_lst (by omega), tk_lst (by omega), tk_lst (by omega), zp_eq]
    refine lst_congr fun k hk => ?_
    simp only [if_neg (show ¬ 6 + k < 6 by omega), Nat.add_sub_cancel_left, if_pos hk]; rfl
  · have en : neL (lst nc (x k)) = lst nc fun j => -x k j := by unfold neL; rw [mp_eq]; exact lst_congr fun j _ => ineg_eq _
    show _ ≤ prF (neL (lst nc (x k))) % (2 ^ 3024 - 1) + prF (lst nc (x k)) % (2 ^ 3024 - 1)
    rw [en, prF_mod hc fun j hj => by rw [Int.natAbs_neg]; exact sm' k hk' j hj, prF_mod hc fun j hj => sm' k hk' j hj, ← Finset.sum_add_distrib]
    have z : ∑ j ∈ range N, (cmS m L nc n s α i (6 + k) j).natAbs = ∑ j ∈ range nc, (x k j).natAbs := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (hnc.trans hN)
      rw [Finset.sum_range_add, Finset.sum_eq_zero (s := range r) fun j _ => ?_, add_zero]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        unfold cmS cmF
        rw [if_pos (show i < n by omega), if_pos (show j < n by omega), if_pos (show 6 + k < S0 L by unfold S0; omega), if_neg (show ¬ 6 + k < 6 by omega), if_pos ⟨hi, hj⟩, Int.natAbs_neg, Nat.add_sub_cancel_left]
      · unfold cmS cmF
        rw [if_pos (show i < n by omega)]
        by_cases hjn : nc + j < n
        · rw [if_pos hjn, if_pos (show 6 + k < S0 L by unfold S0; omega), if_neg (show ¬ 6 + k < 6 by omega), if_neg (show ¬ (i < nc ∧ nc + j < nc) by omega)]; rfl
        · rw [if_neg hjn, if_neg (show ¬ (S0 L ≤ 6 + k ∧ _) from fun h => absurd h.1 (by unfold S0; omega))]; rfl
    rw [z]
    exact Finset.sum_le_sum fun j _ => by omega
end
end PU
#print axioms PU.mod_ones
#print axioms PU.prF_mod
#print axioms PU.rtl_ok
