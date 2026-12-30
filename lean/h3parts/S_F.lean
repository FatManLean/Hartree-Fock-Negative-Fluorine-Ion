import S_E
open Finset

/-! ### every sector: the kernel functions give valid constants -/
namespace PU
open PK
noncomputable section

/-- place of the function that carries the penalty -/
def jbF (m L nc : ℕ) (v : Bool) (i : ℕ) : ℕ := if i < nc then 6 + (L - (m + i)) + (if v then 4 else 1) else 6
/-- positive and negative parts of the first six functions in row `i` -/
def cp6 (m nc n i : ℕ) : List ℕ := mp (fun t => prF (mp (fun j => cmA m nc i t j) (io n 0))) (io 6 0)
def cn6 (m nc n i : ℕ) : List ℕ := mp (fun t => prF (neL (mp (fun j => cmA m nc i t j) (io n 0)))) (io 6 0)
/-- coefficient of the source `v` in the row `i` -/
def srP (m nc n i v : ℕ) : ℕ := if i < nc ∧ m + i = lbS (b0S m + v) then Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) (n + qaS m + v)) else 0
/-- rows of a sector -/
def RLf (m L nc n AB BI s : ℕ) (A : List ℤ) (v : Bool) (i : ℕ) : RW :=
  if i < nc then (fun tb => mkR AB BI (kkS m L i) (jbF m L nc v i) i (app (cp6 m nc n i) (app (mp (fun x => prF (neL x)) tb) (mp (srP m nc n i) (io (nbS m) 0)))) (app (cn6 m nc n i) (mp prF tb))) (tbR s nc (2 * L + 1) A i)
  else if i < n then mkR AB BI (kkS m L i) 6 i (cp6 m nc n i) (cn6 m nc n i)
  else if i < n + qaS m then mkR AB BI 0 6 i [] []
  else mkR AB BI 0 6 i (app (mp (fun _ => 0) (io (S0 L + (i - n - qaS m)) 0)) (Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) (lbS (b0S m + (i - n - qaS m)) - m)) :: [])) []

lemma sum_ext {n N : ℕ} (h : n ≤ N) (f : ℕ → ℤ) (B : ℤ) : ∑ j ∈ range N, (if j < n then f j else 0) * B ^ j = ∑ j ∈ range n, f j * B ^ j := by
  rw [← Finset.sum_subset (Finset.range_mono h) fun j _ hj => by rw [if_neg (by simpa using hj), zero_mul]]
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]

lemma mkR_ok {N AB BI kk jb i S sp sn : ℕ} {cp cn : List ℕ} {f g : ℕ → ℕ} (e1 : cp = lst sp f) (e2 : cn = lst sn g) (h1 : sp ≤ S) (h2 : sn ≤ S) (hj : jb < S) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) {cm : ℕ → ℕ → ℤ}
    (hc : ∀ t < S, ((if t < sp then f t else 0 : ℕ) : ℤ) - ((if t < sn then g t else 0 : ℕ) : ℤ) = ∑ j ∈ range N, cm t j * ((2 : ℤ) ^ (112 * 27)) ^ j) : (mkR AB BI kk jb i cp cn).Ok 112 27 N S BI i cm kk := by
  have psh : Nat.pow (Nat.pow 2 3024) i = (2 ^ (112 * 27)) ^ i := by rw [show 112 * 27 = 3024 from rfl]; rfl
  refine ⟨hj, psh, sp, sn, f, g, h1, h2, e1, e2, ?_, ?_, hc⟩
  · change AB + BI * sN cn + kk * Nat.pow (Nat.pow 2 3024) i = _
    rw [e2, psh, sN_eq, ← Finset.sum_mul, ← hAB, Nat.mul_comm BI]
  · change BI * sN cp = _
    rw [e1, sN_eq, ← Finset.sum_mul, Nat.mul_comm BI]

lemma cp6_eq (m nc n i : ℕ) : cp6 m nc n i = lst 6 fun t => prF (lst n fun j => cmA m nc i t j) := by
  have a : ∀ t, mp (fun j => cmA m nc i t j) (io n 0) = lst n fun j => cmA m nc i t j := fun t => by rw [io_eq, mp_eq]; exact lst_congr fun j _ => by rw [Nat.zero_add]
  unfold cp6; simp only [a]; rw [io_eq, mp_eq]
  exact lst_congr fun t _ => by simp only [Nat.zero_add]
lemma cn6_eq (m nc n i : ℕ) : cn6 m nc n i = lst 6 fun t => prF (neL (lst n fun j => cmA m nc i t j)) := by
  have a : ∀ t, mp (fun j => cmA m nc i t j) (io n 0) = lst n fun j => cmA m nc i t j := fun t => by rw [io_eq, mp_eq]; exact lst_congr fun j _ => by rw [Nat.zero_add]
  unfold cn6; simp only [a]; rw [io_eq, mp_eq]
  exact lst_congr fun t _ => by simp only [Nat.zero_add]

lemma powc (l : ℕ) : ((Nat.pow (Nat.pow 2 3024) l : ℕ) : ℤ) = ((2 : ℤ) ^ (112 * 27)) ^ l := by
  show (((Nat.pow 2 3024) ^ l : ℕ) : ℤ) = _
  rw [Nat.cast_pow, pw3]

/-- integer coefficients of all rows -/
def cmS (m L nc n s : ℕ) (α : ℕ → ℤ) (i t j : ℕ) : ℤ :=
  if i < n then (if j < n then (if t < S0 L then cmF m nc s α i t j else 0) else if S0 L ≤ t ∧ j = n + qaS m + (t - S0 L) ∧ i < nc ∧ m + i = lbS (b0S m + (t - S0 L)) then 2 ^ 34 else 0)
  else if j < n ∧ S0 L ≤ t ∧ i = n + qaS m + (t - S0 L) ∧ j < nc ∧ m + j = lbS (b0S m + (t - S0 L)) then 2 ^ 34 else 0

lemma one_col {N j0 : ℕ} (h : j0 < N) (a B : ℤ) (f : ℕ → ℤ) (h1 : f j0 = a) (h2 : ∀ j < N, j ≠ j0 → f j = 0) : ∑ j ∈ range N, f j * B ^ j = a * B ^ j0 := by
  rw [Finset.sum_eq_single j0 (fun j hj hn => by rw [h2 j (Finset.mem_range.1 hj) hn, zero_mul]) (fun hn => absurd (Finset.mem_range.2 h) hn), h1]
lemma lbS_rng (m v : ℕ) (hv : v < nbS m) : m ≤ lbS (b0S m + v) ∧ lbS (b0S m + v) ≤ 3 := by
  unfold nbS at hv
  unfold lbS b0S at *
  split_ifs at hv ⊢ <;> omega

/-- the rows of the partial waves -/
lemma row_wave {m L nc n N AB BI s i : ℕ} {α : ℕ → ℤ} {kk jb : ℕ} (hi : i < nc) (hnc : nc ≤ n) (hN : N = n + (qaS m + nbS m)) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) (hj : jb < S0 L) {tb : List (List ℤ)}
    (e : tb = lst (2 * L + 1) fun t => lst nc fun j => iq (vs (2 ^ s) α (evI s i) t j) (2 ^ (s - 34))) :
    (mkR AB BI kk jb i (app (cp6 m nc n i) (app (mp (fun x => prF (neL x)) tb) (mp (srP m nc n i) (io (nbS m) 0)))) (app (cn6 m nc n i) (mp prF tb))).Ok 112 27 N (S0 L + nbS m) BI i (cmS m L nc n s α i) kk := by
  set x : ℕ → ℕ → ℤ := fun t j => iq (vs (2 ^ s) α (evI s i) t j) (2 ^ (s - 34)) with hx
  have inn : i < n := by omega
  have e1 : app (cp6 m nc n i) (app (mp (fun x => prF (neL x)) tb) (mp (srP m nc n i) (io (nbS m) 0))) =
      lst (6 + (2 * L + 1 + nbS m)) fun t => if t < 6 then prF (lst n fun j => cmA m nc i t j) else (if t - 6 < 2 * L + 1 then prF (neL (lst nc (x (t - 6)))) else srP m nc n i (0 + (t - 6 - (2 * L + 1)))) := by
    rw [cp6_eq, e, io_eq, mp_eq, mp_eq, app_eq, app_eq]
  have e2 : app (cn6 m nc n i) (mp prF tb) = lst (6 + (2 * L + 1)) fun t => if t < 6 then prF (neL (lst n fun j => cmA m nc i t j)) else prF (lst nc (x (t - 6))) := by
    rw [cn6_eq, e, mp_eq, app_eq]
  refine mkR_ok e1 e2 (by unfold S0; omega) (by unfold S0; omega) (by omega) hAB fun t ht => ?_
  unfold S0 at ht
  by_cases h6 : t < 6
  · simp only [if_pos (show t < 6 + (2 * L + 1 + nbS m) by omega), if_pos (show t < 6 + (2 * L + 1) by omega), if_pos h6]
    rw [prF_eq, ← sum_ext (show n ≤ N by omega)]
    refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
    unfold cmS cmF
    rw [if_pos inn, if_pos (show t < S0 L by unfold S0; omega), if_pos h6]
    split_ifs with q1 q2
    · rfl
    · exact absurd q2.1 (by unfold S0; omega)
    · rfl
  · by_cases hJ : t < 6 + (2 * L + 1)
    · simp only [if_pos (show t < 6 + (2 * L + 1 + nbS m) by omega), if_pos hJ, if_neg h6, if_pos (show t - 6 < 2 * L + 1 by omega)]
      have q : ∑ j ∈ range nc, -(x (t - 6) j * ((2 : ℤ) ^ (112 * 27)) ^ j) = ∑ j ∈ range nc, (-x (t - 6) j) * ((2 : ℤ) ^ (112 * 27)) ^ j := Finset.sum_congr rfl fun j _ => by ring
      rw [← neg_sub, prF_eq, ← Finset.sum_neg_distrib, q, ← sum_ext (show nc ≤ N by omega) (fun j => -x (t - 6) j)]
      refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
      unfold cmS cmF
      rw [if_pos inn, if_pos (show t < S0 L by unfold S0; omega), if_neg h6]
      by_cases q1 : j < nc
      · rw [if_pos q1, if_pos (show j < n by omega), if_pos ⟨hi, q1⟩]
      · rw [if_neg q1]
        split_ifs with q2 q3 q4
        · exact absurd q3.2 q1
        · rfl
        · exact absurd q4.1 (by unfold S0; omega)
        · rfl
    · simp only [if_pos (show t < 6 + (2 * L + 1 + nbS m) by omega), if_neg hJ, if_neg h6, if_neg (show ¬ t - 6 < 2 * L + 1 by omega)]
      have ev : 0 + (t - 6 - (2 * L + 1)) = t - S0 L := by unfold S0; omega
      have jN : n + qaS m + (t - S0 L) < N := by unfold S0; omega
      rw [ev, one_col jN (if i < nc ∧ m + i = lbS (b0S m + (t - S0 L)) then 2 ^ 34 else 0)]
      · unfold srP
        have pw' : ((Nat.pow (Nat.pow 2 3024) (n + qaS m + (t - S0 L)) : ℕ) : ℤ) = ((2 : ℤ) ^ (112 * 27)) ^ (n + qaS m + (t - S0 L)) := powc _
        split_ifs with q
        · rw [Nat.cast_zero, sub_zero, Nat.mul_eq, Nat.cast_mul, pw']; norm_num
        · simp
      · unfold cmS
        rw [if_pos inn, if_neg (show ¬ n + qaS m + (t - S0 L) < n by omega)]
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ⟨_, _, h⟩; exact h
        · intro h; exact ⟨by unfold S0; omega, rfl, h⟩
      · intro j _ hj'
        unfold cmS
        rw [if_pos inn]
        split_ifs with q1 q2 q3
        · exact absurd q2 (by unfold S0; omega)
        · rfl
        · exact absurd q3.2.1 hj'
        · rfl

/-- the rows of the fields -/
lemma row_field {m L nc n N AB BI s i : ℕ} {α : ℕ → ℤ} {kk jb : ℕ} (hi : ¬ i < nc) (inn : i < n) (hN : N = n + (qaS m + nbS m)) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) (hj : jb < S0 L) :
    (mkR AB BI kk jb i (cp6 m nc n i) (cn6 m nc n i)).Ok 112 27 N (S0 L + nbS m) BI i (cmS m L nc n s α i) kk := by
  refine mkR_ok (cp6_eq m nc n i) (cn6_eq m nc n i) (by unfold S0; omega) (by unfold S0; omega) (by omega) hAB fun t ht => ?_
  by_cases h6 : t < 6
  · simp only [if_pos h6]
    rw [prF_eq, ← sum_ext (show n ≤ N by omega)]
    refine Finset.sum_congr rfl fun j _ => congrArg (· * _) ?_
    unfold cmS cmF
    rw [if_pos inn, if_pos (show t < S0 L by unfold S0; omega), if_pos h6]
    split_ifs with q1 q2
    · rfl
    · exact absurd q2.1 (by unfold S0; omega)
    · rfl
  · simp only [if_neg h6]
    rw [Finset.sum_eq_zero fun j _ => ?_]
    · simp
    · have : cmS m L nc n s α i t j = 0 := by
        unfold cmS cmF
        rw [if_pos inn, if_neg h6, if_neg (show ¬ (i < nc ∧ j < nc) from fun q => hi q.1), ite_self]
        split_ifs with q1 q2
        · rfl
        · exact absurd q2.2.2.1 hi
        · rfl
      rw [this, zero_mul]

/-- the empty rows of the accumulators -/
lemma row_acc {m L nc n N AB BI s i : ℕ} {α : ℕ → ℤ} (h1 : ¬ i < n) (h2 : i < n + qaS m) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) :
    (mkR AB BI 0 6 i [] []).Ok 112 27 N (S0 L + nbS m) BI i (cmS m L nc n s α i) 0 := by
  refine mkR_ok (sp := 0) (sn := 0) (f := fun _ => 0) (g := fun _ => 0) rfl rfl (Nat.zero_le _) (Nat.zero_le _) (by unfold S0; omega) hAB fun t ht => ?_
  rw [Finset.sum_eq_zero fun j _ => ?_]
  · simp
  · have : cmS m L nc n s α i t j = 0 := by
      unfold cmS
      rw [if_neg h1]
      exact if_neg fun q => absurd q.2.2.1 (by omega)
    rw [this, zero_mul]

/-- the rows of the sources -/
lemma row_src {m L nc n N AB BI s i : ℕ} {α : ℕ → ℤ} (h1 : n + qaS m ≤ i) (h2 : i < N) (hN : N = n + (qaS m + nbS m)) (hnc : nc = L + 1 - m) (l3 : 3 ≤ L) (hn : nc ≤ n) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) :
    (mkR AB BI 0 6 i (app (mp (fun _ => 0) (io (S0 L + (i - n - qaS m)) 0)) (Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) (lbS (b0S m + (i - n - qaS m)) - m)) :: [])) []).Ok 112 27 N (S0 L + nbS m) BI i (cmS m L nc n s α i) 0 := by
  obtain ⟨v, rfl⟩ : ∃ v, i = n + qaS m + v := ⟨i - (n + qaS m), by omega⟩
  have ev : n + qaS m + v - n - qaS m = v := by omega
  have hv : v < nbS m := by omega
  obtain ⟨b1, b2⟩ := lbS_rng m v hv
  rw [ev]
  set l := lbS (b0S m + v) - m with hl
  have e1 : app (mp (fun _ => 0) (io (S0 L + v) 0)) (Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) l) :: []) = lst (S0 L + v + 1) fun t => if t < S0 L + v then 0 else Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) l) := by
    rw [io_eq, mp_eq, show (Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) l) :: [] : List ℕ) = lst 1 (fun _ => Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) l)) by rw [lst_succ, lst_zero], app_eq]
  refine mkR_ok (sn := 0) (g := fun _ => 0) e1 rfl (by omega) (Nat.zero_le _) (by unfold S0; omega) hAB fun t ht => ?_
  by_cases h : t = S0 L + v
  · subst h
    have jN : l < N := by omega
    rw [if_pos (by omega), if_neg (by omega), if_neg (Nat.not_lt_zero _), one_col jN (2 ^ 34)]
    · have pw' : ((Nat.pow (Nat.pow 2 3024) l : ℕ) : ℤ) = ((2 : ℤ) ^ (112 * 27)) ^ l := powc _
      rw [Nat.cast_zero, sub_zero, Nat.mul_eq, Nat.cast_mul, pw']; norm_num
    · unfold cmS
      rw [if_neg (by omega), if_pos ⟨by omega, by omega, by omega, by omega, by rw [Nat.add_sub_cancel_left]; omega⟩]
    · intro j _ hj
      unfold cmS
      rw [if_neg (by omega)]
      refine if_neg fun q => hj ?_
      have := q.2.2.2.2
      rw [Nat.add_sub_cancel_left] at this
      omega
  · have z : ((if t < S0 L + v + 1 then (if t < S0 L + v then 0 else Nat.mul (Nat.pow 2 34) (Nat.pow (Nat.pow 2 3024) l)) else 0 : ℕ)) = 0 := by
      split_ifs with q1 q2
      · rfl
      · exact absurd h (by omega)
      · rfl
    rw [z, if_neg (Nat.not_lt_zero _), Finset.sum_eq_zero fun j _ => ?_]
    · simp
    · have : cmS m L nc n s α (n + qaS m + v) t j = 0 := by
        unfold cmS
        rw [if_neg (by omega)]
        exact if_neg fun q => h (by have := q.2.2.1; omega)
      rw [this, zero_mul]


theorem secOk {m L s nc n N AB BI na km : ℕ} (mL : m ≤ L) (l4 : 4 ≤ L + m) (l3 : 3 ≤ L) (hnc : nc = L + 1 - m) (hn : n = L + 1 - m + HR.nf m) (hN : N = n + qS m) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) (hBI : BI = rep 112 (2 ^ 111) 24)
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
  have hN' : N = n + (qaS m + nbS m) := hN
  have nN : n ≤ N := by omega
  have tb : ∀ i, tbR s nc (2 * L + 1) (lst na α) i = _ := fun i => tbR_eq (i := i) (by omega) hna α
  rw [ea] at hk ⊢
  have sm : ∀ i < nc, ∀ t < 2 * L + 1, ∀ j < nc, (iq (vs (2 ^ s) α (evI s i) t j) (2 ^ (s - 34))).natAbs ≤ 2 ^ 35 := fun i hi t ht j hj => by
    have := hk i hi
    rw [tb i] at this
    exact tbk_is _ _ _ this t ht j hj
  have jl : ∀ v i, jbF m L nc v i < S0 L := fun v i => by unfold jbF S0; split_ifs <;> omega
  refine ⟨mL, hn, hN, hAB, hBI, hkm, fun v i hi => ?_, cmS m L nc n s α, ?_, ?_, ?_, ?_⟩
  · have e : (RLf m L nc n AB BI s (lst na α) v i).jb = jbF m L nc v i := by unfold RLf; rw [if_pos (by omega)]; rfl
    rw [e]; exact ⟨by unfold jbF; split_ifs <;> omega, jl v i⟩
  · intro v i hi
    unfold RLf
    by_cases h : i < nc
    · rw [if_pos h, if_pos (show i < n by omega)]
      exact row_wave h nn hN' hAB (jl v i) (tb i)
    · rw [if_neg h]
      by_cases h' : i < n
      · rw [if_pos h', if_pos h']; exact row_field h h' hN' hAB (by unfold S0; omega)
      · rw [if_neg h', if_neg h']
        by_cases h2 : i < n + qaS m
        · rw [if_pos h2]; exact row_acc h' h2 hAB
        · rw [if_neg h2]; exact row_src (by omega) hi hN' hnc l3 nn hAB
  · intro i _ t ht j _
    unfold muS cmS
    by_cases h1 : i < n
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : j < n
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : t < S0 L
        · rw [if_pos h3, if_pos h3, hnc]; exact cmF_err ha' le_rfl hs s34 hs' h3
        · rw [if_neg h3, if_neg h3]; simp
      · rw [if_neg h2, if_neg h2, hnc]
        split_ifs <;> norm_num
    · rw [if_neg h1, if_neg h1, hnc]
      split_ifs <;> norm_num
  · intro i _ j _
    by_cases h : i < n ∧ j < n
    · have z : ∀ t ∈ range (S0 L + nbS m), (if cW L t then (cmS m L nc n s α i t j).natAbs else 0) = if t = 3 ∨ t = 4 ∨ t = 5 then (cmA m nc i t j).natAbs else 0 := fun t _ => by
        by_cases q : t = 3 ∨ t = 4 ∨ t = 5
        · rw [if_pos q, if_pos (show cW L t by unfold cW; omega)]
          unfold cmS cmF; rw [if_pos h.1, if_pos h.2, if_pos (show t < S0 L by unfold S0; omega), if_pos (show t < 6 by omega)]
        · rw [if_neg q]
          split_ifs with q2
          · have : ¬ t < S0 L := by unfold cW at q2; unfold S0; omega
            unfold cmS; rw [if_pos h.1, if_pos h.2, if_neg this]; rfl
          · rfl
      rw [Finset.sum_congr rfl z, Finset.sum_range_add _ (S0 L) (nbS m)]
      have z2 : ∑ t ∈ range (nbS m), (if S0 L + t = 3 ∨ S0 L + t = 4 ∨ S0 L + t = 5 then (cmA m nc i (S0 L + t) j).natAbs else 0) = 0 := Finset.sum_eq_zero fun t _ => if_neg (by unfold S0; omega)
      rw [z2, add_zero]
      show ∑ t ∈ range (6 + (2 * L + 1)), _ ≤ _
      rw [Finset.sum_range_add]
      have z3 : ∑ t ∈ range (2 * L + 1), (if 6 + t = 3 ∨ 6 + t = 4 ∨ 6 + t = 5 then (cmA m nc i (6 + t) j).natAbs else 0) = 0 := Finset.sum_eq_zero fun t _ => if_neg (by omega)
      rw [z3, add_zero]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      unfold cmA
      norm_num
      by_cases e : i = j ∧ i < nc
      · obtain ⟨e1, e2⟩ := e
        subst e1
        rcases Nat.lt_or_ge (m + i) 2 with k | k
        · simp [e2, show m + i ≤ 1 by omega, show m + i ≠ 2 by omega, show ¬ 3 ≤ m + i by omega]
        · rcases Nat.lt_or_ge (m + i) 3 with k' | k'
          · simp [e2, show ¬ m + i ≤ 1 by omega, show m + i = 2 by omega]
          · simp [e2, show ¬ m + i ≤ 1 by omega, show m + i ≠ 2 by omega, show 3 ≤ m + i by omega]
      · have : ∀ p : Prop, ¬ (i = j ∧ i < nc ∧ p) := fun p k => e ⟨k.1, k.2.1⟩
        simp [this]
    · -- at most one source
      have z : ∀ t ∈ range (S0 L + nbS m), (if cW L t then (cmS m L nc n s α i t j).natAbs else 0) ≤ if t = S0 L + ((if i < n then j else i) - (n + qaS m)) then 2 ^ 34 else 0 := fun t _ => by
        have b : (cmS m L nc n s α i t j).natAbs ≤ if t = S0 L + ((if i < n then j else i) - (n + qaS m)) then 2 ^ 34 else 0 := by
          unfold cmS
          by_cases h1 : i < n
          · have h2 : ¬ j < n := fun q => h ⟨h1, q⟩
            rw [if_pos h1, if_neg h2, if_pos h1]
            split_ifs with q1 q2
            · norm_num
            · exact absurd (by omega) q2
            · simp
            · simp
          · rw [if_neg h1, if_neg h1]
            split_ifs with q1 q2
            · norm_num
            · exact absurd (by omega) q2
            · simp
            · simp
        by_cases q : cW L t
        · rw [if_pos q]; exact b
        · rw [if_neg q]; exact Nat.zero_le _
      refine (Finset.sum_le_sum z).trans ?_
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
  · intro i _ j _
    by_cases h : i < n ∧ j < n
    · have b1 : ∀ t < 6, (if cW L t then 0 else (cmS m L nc n s α i t j).natAbs) ≤ if t < 3 then 2 ^ 35 else 0 := fun t ht => by
        by_cases h3 : t < 3
        · rw [if_pos h3, if_neg (show ¬ cW L t by unfold cW; omega)]
          unfold cmS cmF cmA
          simp only [if_pos h.1, if_pos h.2, if_pos (show t < S0 L by unfold S0; omega), if_pos ht, if_pos h3]
          have g : ∀ l k, (ineg (Int.ofNat (gwi t l k))).natAbs ≤ 2 ^ 35 := fun l k => by rw [ineg_eq, Int.natAbs_neg]; exact gwi_le t l k
          split_ifs <;> first | exact g _ _ | simp
        · rw [if_pos (show cW L t by unfold cW; omega)]; exact Nat.zero_le _
      have b2 : ∀ t < 2 * L + 1, (if cW L (6 + t) then 0 else (cmS m L nc n s α i (6 + t) j).natAbs) ≤ 2 ^ 35 := fun t ht => by
        rw [if_neg (show ¬ cW L (6 + t) by unfold cW; omega)]
        unfold cmS cmF
        rw [if_pos h.1, if_pos h.2, if_pos (show 6 + t < S0 L by unfold S0; omega), if_neg (show ¬ 6 + t < 6 by omega), Nat.add_sub_cancel_left]
        split_ifs with q2
        · rw [Int.natAbs_neg]; exact sm i q2.1 t ht j q2.2
        · simp
      have z2 : ∑ t ∈ range (nbS m), (if cW L (S0 L + t) then 0 else (cmS m L nc n s α i (S0 L + t) j).natAbs) = 0 := Finset.sum_eq_zero fun t _ => if_pos (by unfold cW S0; omega)
      rw [Finset.sum_range_add _ (S0 L) (nbS m), z2, add_zero]
      show ∑ t ∈ range (6 + (2 * L + 1)), _ ≤ _
      rw [Finset.sum_range_add]
      refine (add_le_add (Finset.sum_le_sum fun t ht => b1 t (Finset.mem_range.1 ht)) (Finset.sum_le_sum fun t ht => b2 t (Finset.mem_range.1 ht))).trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have : ∑ t ∈ range 6, (if t < 3 then 2 ^ 35 else 0) = 3 * 2 ^ 35 := by simp [Finset.sum_range_succ]
      rw [this]; exact le_of_eq (by ring)
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun t _ => ?_)) (Nat.zero_le _)
      by_cases q : cW L t
      · rw [if_pos q]
      · rw [if_neg q]
        have tS : ¬ S0 L ≤ t := fun k => q (by unfold cW; unfold S0 at k; omega)
        unfold cmS
        by_cases h1 : i < n
        · rw [if_pos h1, if_neg (fun k => h ⟨h1, k⟩), if_neg fun k => tS k.1]; rfl
        · rw [if_neg h1, if_neg fun k => tS k.2.1]; rfl

end
end PU
#print axioms PU.secOk
