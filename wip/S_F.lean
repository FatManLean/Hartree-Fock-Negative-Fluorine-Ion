import S_E
open Finset

/-! ### every sector: the kernel functions give valid constants -/
namespace PU
open PK
noncomputable section

/-- place of the function that carries the penalty -/
def jbF (m L nc : ℕ) (v : Bool) (i : ℕ) : ℕ := if i < nc then 6 + (L - (m + i)) + (if v then 4 else 1) else 6
/-- rows of a sector -/
def RLf (m L nc n AB BI s : ℕ) (A : List ℤ) (v : Bool) (i : ℕ) : RW :=
  rwG m nc n AB BI (kkS m L i) (jbF m L nc v i) i (if i < nc then tbR s nc (2 * L + 1) A i else [])

lemma sum_ext {n N : ℕ} (h : n ≤ N) (f : ℕ → ℤ) (B : ℤ) : ∑ j ∈ range N, (if j < n then f j else 0) * B ^ j = ∑ j ∈ range n, f j * B ^ j := by
  rw [← Finset.sum_subset (Finset.range_mono h) fun j _ hj => by rw [if_neg (by simpa using hj), zero_mul]]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]

/-- the lists of a row stand for the integer coefficients -/
lemma rwG_ok {m nc n N AB BI kk jb i J S : ℕ} {tb : List (List ℤ)} {x : ℕ → ℕ → ℤ} {v : ℕ} (e : tb = lst v fun t => lst nc (x t)) (hv : 6 + v ≤ S) (hj : jb < S) (hn : n ≤ N) (hnc : nc ≤ n) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) (hJ : 6 + J = S)
    {cm : ℕ → ℕ → ℤ} (h1 : ∀ t < 6, ∀ j < N, cm t j = if j < n then cmA m nc i t j else 0) (h2 : ∀ t < J, ∀ j < N, cm (6 + t) j = if t < v then (if j < nc then -x t j else 0) else 0) :
    (rwG m nc n AB BI kk jb i tb).Ok 112 27 N S BI i cm kk := by
  have a1 : ∀ t, mp (fun j => cmA m nc i t j) (io n 0) = lst n fun j => cmA m nc i t j := fun t => by rw [io_eq, mp_eq]; exact lst_congr fun j _ => by rw [Nat.zero_add]
  have ecp : app (mp (fun t => prF (mp (fun j => cmA m nc i t j) (io n 0))) (io 6 0)) (mp (fun x => prF (neL x)) tb) =
      lst (6 + v) fun t => if t < 6 then prF (lst n fun j => cmA m nc i t j) else prF (neL (lst nc (x (t - 6)))) := by
    simp only [a1]
    rw [e, io_eq, mp_eq, mp_eq, app_eq]
    refine lst_congr fun t _ => ?_
    simp only [Nat.zero_add]
  have ecn : app (mp (fun t => prF (neL (mp (fun j => cmA m nc i t j) (io n 0)))) (io 6 0)) (mp prF tb) =
      lst (6 + v) fun t => if t < 6 then prF (neL (lst n fun j => cmA m nc i t j)) else prF (lst nc (x (t - 6))) := by
    simp only [a1]
    rw [e, io_eq, mp_eq, mp_eq, app_eq]
    refine lst_congr fun t _ => ?_
    simp only [Nat.zero_add]
  have psh : Nat.pow (Nat.pow 2 3024) i = (2 ^ (112 * 27)) ^ i := by rw [show 112 * 27 = 3024 from rfl]; rfl
  refine ⟨hj, psh, 6 + v, 6 + v, _, _, hv, hv, ecp, ecn, ?_, ?_, ?_⟩
  · change AB + BI * sN (app _ _) + kk * Nat.pow (Nat.pow 2 3024) i = _
    rw [ecn, psh, sN_eq, ← Finset.sum_mul, ← hAB, Nat.mul_comm BI]
  · change BI * sN (app _ _) = _
    rw [ecp, sN_eq, ← Finset.sum_mul, Nat.mul_comm BI]
  · intro t ht
    by_cases h6 : t < 6
    · simp only [if_pos (show t < 6 + v by omega), if_pos h6]
      rw [prF_eq, ← sum_ext hn]
      exact Finset.sum_congr rfl fun j hj => by rw [h1 t h6 j (Finset.mem_range.1 hj)]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ t by omega)
      rw [Finset.sum_congr rfl fun j hj => by rw [h2 t (by omega) j (Finset.mem_range.1 hj)]]
      by_cases hv' : t < v
      · simp only [if_pos (show 6 + t < 6 + v by omega), if_neg h6, Nat.add_sub_cancel_left, if_pos hv']
        rw [sum_ext (hnc.trans hn) (fun j => -x t j), ← neg_sub, prF_eq, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      · simp only [if_neg (show ¬ 6 + t < 6 + v by omega), if_neg hv']
        simp

theorem secOk {m L s nc n N AB BI na km : ℕ} (mL : m ≤ L) (l4 : 4 ≤ L + m) (hnc : nc = L + 1 - m) (hn : n = L + 1 - m + HR.nf m) (hN : N = n + qS m) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) (hBI : BI = rep 112 (2 ^ 111) 24)
    {a : ℕ → ℕ} (ha : achk s m (lst na a) m = true) (hna : nc + (2 * L + 1) ≤ na) (hs : 3 * 6 ^ (3 * L) ≤ 2 ^ s) (s34 : 34 ≤ s) (hs' : 3 * 6 ^ (2 * L) ≤ 2 ^ (s - 34))
    (hk : ∀ i < nc, tbk (tbR s nc (2 * L + 1) (lst na fun i => ((a i : ℕ) : ℤ)) i) = true) (hkm : ∀ i < n, kkS m L i ≤ km) :
    SecOk m L n N AB BI (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ))) 2 ((2 * L + 4) * 2 ^ 35) km := by
  set α : ℕ → ℤ := fun i => if i < na then ((a i : ℕ) : ℤ) else ⌊2 ^ s * HR.aq m (m + i)⌋ with hα
  have ea : lst na (fun i => ((a i : ℕ) : ℤ)) = lst na α := lst_congr fun i hi => by rw [hα]; dsimp only; rw [if_pos hi]
  have ha' : ∀ i, |2 ^ s * HR.aq m (m + i) - α i| ≤ 1 := fun i => by
    rw [hα]; dsimp only
    split_ifs with h
    · exact achk_is na a m le_rfl ha i h
    · have l1 := Int.floor_le (2 ^ s * HR.aq m (m + i))
      have l2 := Int.lt_floor_add_one (2 ^ s * HR.aq m (m + i))
      rw [abs_le]; constructor <;> linarith
  have nn : nc ≤ n := by omega
  have nN : n ≤ N := by omega
  have tb : ∀ i, tbR s nc (2 * L + 1) (lst na α) i = _ := fun i => tbR_eq (i := i) (by omega) hna α
  rw [ea] at hk ⊢
  have sm : ∀ i < nc, ∀ t < 2 * L + 1, ∀ j < nc, (iq (vs (2 ^ s) α (evI s i) t j) (2 ^ (s - 34))).natAbs ≤ 2 ^ 35 := fun i hi t ht j hj => by
    have := hk i hi
    rw [tb i] at this
    exact tbk_is _ _ _ this t ht j hj
  refine ⟨mL, hn, hN, hAB, hBI, hkm, fun v i hi => ?_, fun i t j => if j < n then cmF m nc s α i t j else 0, ?_, ?_, ?_, ?_⟩
  · show 6 ≤ jbF m L nc v i
    unfold jbF; split_ifs <;> omega
  · intro v i hi
    have jl : jbF m L nc v i < 6 + (2 * L + 1) := by unfold jbF; split_ifs <;> omega
    unfold RLf
    by_cases h : i < nc
    · rw [if_pos h, tb i]
      refine rwG_ok (J := 2 * L + 1) (v := 2 * L + 1) rfl le_rfl jl nN nn hAB rfl (fun t ht j hj => ?_) fun t ht j hj => ?_
      · unfold cmF; simp only [if_pos ht]
      · unfold cmF; beta_reduce
        rw [if_neg (show ¬ 6 + t < 6 by omega), if_pos ht, Nat.add_sub_cancel_left]
        by_cases h' : j < nc
        · rw [if_pos (by omega), if_pos ⟨h, h'⟩, if_pos h']
        · rw [if_neg h', if_neg (show ¬ (i < nc ∧ j < nc) from fun k => h' k.2), ite_self]
    · rw [if_neg h]
      refine rwG_ok (J := 2 * L + 1) (v := 0) (x := fun _ _ => 0) rfl (by omega) jl nN nn hAB rfl (fun t ht j hj => ?_) fun t ht j hj => ?_
      · unfold cmF; simp only [if_pos ht]
      · unfold cmF; beta_reduce
        rw [if_neg (show ¬ 6 + t < 6 by omega), if_neg (Nat.not_lt_zero t), if_neg (show ¬ (i < nc ∧ j < nc) from fun k => h k.1), ite_self]
  · intro i _ t ht j _
    by_cases h : j < n
    · simp only [if_pos h]
      rw [hnc]; exact cmF_err ha' le_rfl hs s34 hs' ht
    · simp only [if_neg h]; norm_num
  · intro i hi j hj
    rw [Finset.sum_range_add]
    have h2 : ∑ t ∈ range (2 * L + 1), (if 6 + t = 3 ∨ 6 + t = 4 ∨ 6 + t = 5 then ((if j < n then cmF m nc s α i (6 + t) j else 0) : ℤ).natAbs else 0) = 0 := Finset.sum_eq_zero fun t _ => if_neg (by omega)
    rw [h2, add_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    unfold cmF cmA
    norm_num
    by_cases e : i = j ∧ i < nc
    · obtain ⟨e1, e2⟩ := e
      subst e1
      rcases Nat.lt_or_ge (m + i) 2 with k | k
      · simp [e2, show i < n by omega, show m + i ≤ 1 by omega, show m + i ≠ 2 by omega, show ¬ 3 ≤ m + i by omega]
      · rcases Nat.lt_or_ge (m + i) 3 with k' | k'
        · simp [e2, show i < n by omega, show ¬ m + i ≤ 1 by omega, show m + i = 2 by omega]
        · simp [e2, show i < n by omega, show ¬ m + i ≤ 1 by omega, show m + i ≠ 2 by omega, show 3 ≤ m + i by omega]
    · have : ∀ p : Prop, ¬ (i = j ∧ i < nc ∧ p) := fun p k => e ⟨k.1, k.2.1⟩
      simp [this]
  · intro i hi j hj
    have b1 : ∀ t < 6, (if t = 3 ∨ t = 4 ∨ t = 5 then 0 else ((if j < n then cmF m nc s α i t j else 0) : ℤ).natAbs) ≤ if t < 3 then 2 ^ 35 else 0 := fun t ht => by
      by_cases h3 : t < 3
      · rw [if_pos h3, if_neg (by omega)]
        unfold cmF cmA
        simp only [if_pos ht, if_pos h3]
        have g : ∀ l k, (ineg (Int.ofNat (gwi t l k))).natAbs ≤ 2 ^ 35 := fun l k => by rw [ineg_eq, Int.natAbs_neg]; exact gwi_le t l k
        split_ifs <;> first | exact g _ _ | simp
      · rw [if_pos (by omega)]; exact Nat.zero_le _
    have b2 : ∀ t < 2 * L + 1, (if 6 + t = 3 ∨ 6 + t = 4 ∨ 6 + t = 5 then 0 else ((if j < n then cmF m nc s α i (6 + t) j else 0) : ℤ).natAbs) ≤ 2 ^ 35 := fun t ht => by
      rw [if_neg (by omega)]
      unfold cmF
      rw [if_neg (show ¬ 6 + t < 6 by omega), Nat.add_sub_cancel_left]
      split_ifs with q1 q2
      · rw [Int.natAbs_neg]; exact sm i q2.1 t ht j q2.2
      · simp
      · simp
    rw [Finset.sum_range_add]
    refine (add_le_add (Finset.sum_le_sum fun t ht => b1 t (Finset.mem_range.1 ht)) (Finset.sum_le_sum fun t ht => b2 t (Finset.mem_range.1 ht))).trans ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have : ∑ t ∈ range 6, (if t < 3 then 2 ^ 35 else 0) = 3 * 2 ^ 35 := by simp [Finset.sum_range_succ]
    rw [this]; exact le_of_eq (by ring)

end
end PU
#print axioms PU.secOk
