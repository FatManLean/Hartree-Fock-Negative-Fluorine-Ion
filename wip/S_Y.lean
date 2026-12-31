import S_X
open Finset

/-! ### rows of a sector with the sums of their coefficients -/
namespace PU
open PK
noncomputable section

/-- constants of a sector with the coefficients `cm` named -/
structure SecC (m L n N AB BI : ℕ) (RL : Bool → ℕ → RW) (εT CM km : ℕ) (cm : ℕ → ℕ → ℕ → ℤ) : Prop where
  mL : m ≤ L
  hn : n = L + 1 - m + HR.nf m
  hN : N = n + qS m
  hAB : AB = rep 112 (2 ^ 110) (27 * N)
  hBI : BI = rep 112 (2 ^ 111) 24
  hkm : ∀ i < n, kkS m L i ≤ km
  jb : ∀ v, ∀ i < L + 1 - m, 6 ≤ (RL v i).jb ∧ (RL v i).jb < S0 L
  row : ∀ v, ∀ i < N, (RL v i).Ok 112 27 N (S0 L + nbS m) BI i (cm i) (if i < n then kkS m L i else 0)
  err : ∀ i < N, ∀ t < S0 L + nbS m, ∀ j < N, |2 ^ 34 * muS m L n (qaS m) (fun v => lbS (b0S m + v)) t i j - (cm i t j : ℝ)| ≤ ((epS L εT t : ℕ) : ℝ)
  big : ∀ i < N, ∀ j < N, ∑ t ∈ range (S0 L + nbS m), (if cW L t then (cm i t j).natAbs else 0) ≤ 2 ^ 34
  sml : ∀ i < N, ∀ j < N, ∑ t ∈ range (S0 L + nbS m), (if cW L t then 0 else (cm i t j).natAbs) ≤ CM

/-- square roots of the recursion, continued by exact values -/
def αS (a : ℕ → ℕ) (na s m : ℕ) : ℕ → ℤ := fun i => if i < na then ((a i : ℕ) : ℤ) else ⌊2 ^ s * HR.aq m (m + i)⌋

theorem secC {m L s nc n N AB BI na km : ℕ} (mL : m ≤ L) (l4 : 4 ≤ L + m) (l3 : 3 ≤ L) (hnc : nc = L + 1 - m) (hn : n = L + 1 - m + HR.nf m) (hN : N = n + qS m) (hAB : AB = rep 112 (2 ^ 110) (27 * N)) (hBI : BI = rep 112 (2 ^ 111) 24)
    {a : ℕ → ℕ} (ha : achk s m (lst na a) m = true) (hna : nc + (2 * L + 1) ≤ na) (hs : 3 * 6 ^ (3 * L) ≤ 2 ^ s) (s34 : 34 ≤ s) (hs' : 3 * 6 ^ (2 * L) ≤ 2 ^ (s - 34))
    (hk : ∀ i < nc, tbk (tbR s nc (2 * L + 1) (lst na fun i => ((a i : ℕ) : ℤ)) i) = true) (hkm : ∀ i < n, kkS m L i ≤ km) :
    SecC m L n N AB BI (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ))) 2 ((2 * L + 4) * 2 ^ 35) km (cmS m L nc n s (αS a na s m)) := by
  set α : ℕ → ℤ := αS a na s m with hα0
  have hα : α = fun i => if i < na then ((a i : ℕ) : ℤ) else ⌊2 ^ s * HR.aq m (m + i)⌋ := rfl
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
  refine ⟨mL, hn, hN, hAB, hBI, hkm, fun v i hi => ?_, ?_, ?_, ?_, ?_⟩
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


/-! #### sums over the columns -/
section
variable {m L nc n s : ℕ} {α : ℕ → ℤ}

lemma nf_le (m : ℕ) : HR.nf m ≤ 7 := by unfold HR.nf; split_ifs <;> omega

/-- a sum with at most one column -/
lemma sum_one {N : ℕ} {f : ℕ → ℕ} {B : ℕ} (h : ∀ j < N, f j ≤ B) (h1 : ∀ i < N, ∀ j < N, f i ≠ 0 → f j ≠ 0 → i = j) : ∑ j ∈ range N, f j ≤ B := by
  by_cases q : ∃ i < N, f i ≠ 0
  · obtain ⟨i, hi, hf⟩ := q
    rw [Finset.sum_eq_single i (fun j hj hne => by by_contra k; exact hne (h1 j (Finset.mem_range.1 hj) i hi k hf)) fun k => absurd (Finset.mem_range.2 hi) k]
    exact h i hi
  · push_neg at q
    rw [Finset.sum_eq_zero fun j hj => q j (Finset.mem_range.1 hj)]; exact Nat.zero_le _

lemma gw_abs (t l : ℕ) (k : Fin 4) : (ineg (Int.ofNat (gwi t l k))).natAbs ≤ 2 ^ 35 := by rw [ineg_eq, Int.natAbs_neg]; exact gwi_le t l k

/-- waves: orbital functions -/
lemma cs_w3 (hn : n = nc + HR.nf m) {i t N : ℕ} (hi : i < nc) (ht : t < 3) (hN : n ≤ N) : ∑ j ∈ range N, (cmS m L nc n s α i t j).natAbs ≤ 7 * 2 ^ 35 := by
  have b : ∀ j, (cmS m L nc n s α i t j).natAbs ≤ if nc ≤ j ∧ j < n then 2 ^ 35 else 0 := fun j => by
    unfold cmS cmF cmA
    rw [if_pos (show i < n by omega), if_pos (show t < S0 L by unfold S0; omega), if_pos (show t < 6 by omega), if_pos ht, if_pos hi]
    by_cases h1 : j < n
    · rw [if_pos h1]
      by_cases h2 : j < nc
      · rw [if_pos h2]; simp
      · rw [if_neg h2, if_pos (show nc ≤ j ∧ j < n by omega)]
        split_ifs
        · exact gw_abs _ _ _
        · simp
    · rw [if_neg h1, if_neg (fun h => absurd h.1 (by unfold S0; omega))]; simp
  refine (Finset.sum_le_sum fun j _ => b j).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  have : (range N).filter (fun j => nc ≤ j ∧ j < n) ⊆ Finset.Ico nc n := fun j hj => by
    have := (Finset.mem_filter.1 hj).2; exact Finset.mem_Ico.2 this
  exact (Finset.card_le_card this).trans (by rw [Nat.card_Ico]; have := nf_le m; omega)

/-- waves: potentials -/
lemma cs_w6 {i t N : ℕ} (hi : i < nc) (hn : nc ≤ n) (h3 : 3 ≤ t) (h6 : t < 6) : ∑ j ∈ range N, (cmS m L nc n s α i t j).natAbs ≤ 2 ^ 34 := by
  have e : ∀ j, (cmS m L nc n s α i t j).natAbs ≤ if j = i then 2 ^ 34 else 0 := fun j => by
    unfold cmS cmF cmA
    rw [if_pos (show i < n by omega), if_pos (show t < S0 L by unfold S0; omega), if_pos h6, if_neg (show ¬ t < 3 by omega)]
    by_cases q : j = i
    · rw [if_pos q]; split_ifs <;> norm_num
    · rw [if_neg q]
      by_cases h1 : j < n
      · rw [if_pos h1, if_neg (fun h => q h.1.symm)]; simp
      · rw [if_neg h1, if_neg (fun h => absurd h.1 (by unfold S0; omega))]; simp
  refine (Finset.sum_le_sum fun j _ => e j).trans ?_
  rw [Finset.sum_ite_eq']; split_ifs <;> norm_num

/-- waves: sources -/
lemma cs_ws {i t N : ℕ} (hi : i < nc) (hn : nc ≤ n) (h : S0 L ≤ t) : ∑ j ∈ range N, (cmS m L nc n s α i t j).natAbs ≤ 2 ^ 34 := by
  have e : ∀ j, (cmS m L nc n s α i t j).natAbs ≤ if j = n + qaS m + (t - S0 L) then 2 ^ 34 else 0 := fun j => by
    unfold cmS
    rw [if_pos (show i < n by omega), if_neg (show ¬ t < S0 L by omega)]
    by_cases q : j = n + qaS m + (t - S0 L)
    · rw [if_pos q]; split_ifs <;> norm_num
    · rw [if_neg q]
      by_cases h1 : j < n
      · rw [if_pos h1]; simp
      · rw [if_neg h1, if_neg (fun h => q h.2.1)]; simp
  refine (Finset.sum_le_sum fun j _ => e j).trans ?_
  rw [Finset.sum_ite_eq']; split_ifs <;> norm_num

/-- fields -/
lemma cs_f {i t N : ℕ} (hi : nc ≤ i) (hin : i < n) : ∑ j ∈ range N, (cmS m L nc n s α i t j).natAbs ≤ if t < 3 then 2 ^ 35 else 0 := by
  have z : ∀ j, (cmS m L nc n s α i t j) = if t < 3 ∧ j < nc ∧ j < n ∧ m + j = (HR.fL m (i - nc)).1 then ineg (Int.ofNat (gwi t (m + j) (HR.fL m (i - nc)).2)) else 0 := fun j => by
    unfold cmS cmF cmA
    rw [if_pos hin, if_neg (show ¬ i < nc by omega)]
    by_cases h1 : j < n
    · rw [if_pos h1]
      by_cases h2 : t < S0 L
      · rw [if_pos h2]
        by_cases h6 : t < 6
        · rw [if_pos h6]
          by_cases h3 : t < 3
          · rw [if_pos h3]
            by_cases q : j < nc
            · rw [if_pos q]
              by_cases q2 : m + j = (HR.fL m (i - nc)).1
              · rw [if_pos q2, if_pos ⟨h3, q, h1, q2⟩]
              · rw [if_neg q2, if_neg fun k => q2 k.2.2.2]
            · rw [if_neg q, if_neg fun k => q k.2.1]
          · rw [if_neg h3, if_neg (fun k => absurd k.2.1 (by omega)), if_neg fun k => h3 k.1]
        · rw [if_neg h6, if_neg (fun k => absurd k.1 (by omega)), if_neg fun k => absurd k.1 (by omega)]
      · rw [if_neg h2, if_neg fun k => absurd k.1 (by unfold S0 at h2; omega)]
    · rw [if_neg h1, if_neg (fun k => absurd k.2.2.1 (by omega)), if_neg fun k => h1 k.2.2.1]
  by_cases h3 : t < 3
  · rw [if_pos h3]
    refine sum_one (fun j _ => ?_) fun a _ b _ ha hb => ?_
    · rw [z j]; split_ifs
      · exact gw_abs _ _ _
      · simp
    · rw [z a] at ha; rw [z b] at hb
      have qa : m + a = (HR.fL m (i - nc)).1 := by by_contra k; exact ha (by rw [if_neg fun h => k h.2.2.2]; rfl)
      have qb : m + b = (HR.fL m (i - nc)).1 := by by_contra k; exact hb (by rw [if_neg fun h => k h.2.2.2]; rfl)
      omega
  · rw [if_neg h3]
    exact le_of_eq (Finset.sum_eq_zero fun j _ => by rw [z j, if_neg fun k => h3 k.1]; rfl)

/-- accumulators and sources -/
lemma cs_a {i t N : ℕ} (hi : n ≤ i) : ∑ j ∈ range N, (cmS m L nc n s α i t j).natAbs ≤ if S0 L ≤ t ∧ i = n + qaS m + (t - S0 L) then 2 ^ 34 else 0 := by
  have z : ∀ j, cmS m L nc n s α i t j = if j < n ∧ S0 L ≤ t ∧ i = n + qaS m + (t - S0 L) ∧ j < nc ∧ m + j = lbS (b0S m + (t - S0 L)) then 2 ^ 34 else 0 := fun j => by
    unfold cmS; rw [if_neg (show ¬ i < n by omega)]
  by_cases q : S0 L ≤ t ∧ i = n + qaS m + (t - S0 L)
  · rw [if_pos q]
    refine sum_one (fun j _ => ?_) fun a _ b _ ha hb => ?_
    · rw [z j]; split_ifs <;> norm_num
    · rw [z a] at ha; rw [z b] at hb
      have qa : m + a = lbS (b0S m + (t - S0 L)) := by by_contra k; exact ha (by rw [if_neg fun h => k h.2.2.2.2]; rfl)
      have qb : m + b = lbS (b0S m + (t - S0 L)) := by by_contra k; exact hb (by rw [if_neg fun h => k h.2.2.2.2]; rfl)
      omega
  · rw [if_neg q]
    exact le_of_eq (Finset.sum_eq_zero fun j _ => by rw [z j, if_neg fun k => q ⟨k.2.1, k.2.2.1⟩]; rfl)
end
end
end PU
#print axioms PU.cs_ws
#print axioms PU.cs_f
#print axioms PU.cs_a
