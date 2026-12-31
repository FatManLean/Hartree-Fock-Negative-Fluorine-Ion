import R_F
open Finset

/-! ### the row sums of the errors are below the budget -/
namespace PU
open PK
noncomputable section

lemma EA_sum {S N : ℕ} {cm : ℕ → ℕ → ℕ → ℤ} {B δ ε b jb : ℕ → ℕ} {i : ℕ} (hi : i < N) :
    ∑ j ∈ range N, EA S cm B δ ε b jb i j = ∑ t ∈ range S, (∑ j ∈ range N, (cm i t j).natAbs) * δ t + N * ∑ t ∈ range S, ε t * (B t + δ t) + b i * δ (jb i) := by
  unfold EA
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 hi)]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_mul]

/-- sum over all functions in four parts -/
lemma sumS {β : Type} [AddCommMonoid β] (L nb : ℕ) (f : ℕ → β) : ∑ t ∈ range (S0 L + nb), f t = (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + ∑ k ∈ range (2 * L + 1), f (6 + k) + ∑ v ∈ range nb, f (6 + (2 * L + 1) + v) := by
  show ∑ t ∈ range (6 + (2 * L + 1) + nb), f t = _
  rw [Finset.sum_range_add, Finset.sum_range_add]
  congr 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_assoc]

lemma eps_sum (L nb N : ℕ) (B δ : ℕ → ℕ) : N * ∑ t ∈ range (S0 L + nb), epS L 2 t * (B t + δ t) =
    N * (δ 0 + δ 1 + δ 2 + (B 0 + B 1 + B 2) + 2 * (∑ k ∈ range (2 * L + 1), δ (6 + k) + ∑ k ∈ range (2 * L + 1), B (6 + k))) := by
  rw [sumS]
  have z : ∑ v ∈ range nb, epS L 2 (6 + (2 * L + 1) + v) * (B (6 + (2 * L + 1) + v) + δ (6 + (2 * L + 1) + v)) = 0 := Finset.sum_eq_zero fun v _ => by
    unfold epS S0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
  have t : ∑ k ∈ range (2 * L + 1), epS L 2 (6 + k) * (B (6 + k) + δ (6 + k)) = 2 * (∑ k ∈ range (2 * L + 1), δ (6 + k) + ∑ k ∈ range (2 * L + 1), B (6 + k)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    unfold epS S0; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
  rw [z, t]
  simp only [epS]; norm_num; ring_nf; simp

lemma nC_le (m : ℕ) : nCS m ≤ qaS m := by unfold nCS qaS; split_ifs <;> omega
lemma gi0 {m a : ℕ} (h : nCS m ≤ a) (gl : List MD) : (giS m a gl).d = 0 := by
  unfold nCS at h; unfold giS
  split_ifs at h with h1 h2
  · rw [if_neg (by omega), if_neg (by omega)]; rfl
  · rw [if_neg (by omega), if_neg (by omega)]; rfl
  · rw [if_neg (by omega), if_neg (by omega)]; rfl

/-- **the budget holds for every row** -/
theorem bud_ok {m L nc n N AB AB' BI s na q0 h : ℕ} {a : ℕ → ℕ} {v : Bool} (hnc : nc = L + 1 - m) (hn : n = nc + HR.nf m) (hN : N = n + (qaS m + nbS m)) (hN1 : N ≤ 1000) (hna : nc + (2 * L + 1) ≤ na)
    (hk : ∀ i < nc, tbk (tbR s nc (2 * L + 1) (lst na fun i => ((a i : ℕ) : ℤ)) i) = true) (hal : ∀ a < qS m, alS m a < q0) (hq0 : q0 ≤ n) {bl : List ℕ} (hbl : lenN bl ≤ nc) {pv g : ℕ → MD} {V er : ℕ → ℕ}
    (hjb : ∀ i < N, (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i).jb < S0 L + nbS m)
    (ck : budF m N n nc q0 (2 * L + 1) (nCS m) (qaS m) (mH 112 (27 * N)) (Nat.sub (mH 112 (27 * N)) (Nat.mul (cuS N n AB' h).bb ((cuS N n AB' h).jn N))) (lst (N - n) fun a => V (n + a)) (lst N fun i => rtl (2 ^ 3024 - 1) (2 * L + 1) (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i))
      (lst N (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v)) bl (lst N er) (lst (6 + (2 * L + 1) + nbS m) pv) (lst 9 g) = true)
    (d : ℕ → ℕ → ℕ) (hd : ∀ a < 13, ∀ j < N * N, d a j < 2 ^ 41) (hV : ∀ r < N, V r = dv (cuS N n AB' h).u (vb (cuS N n AB' h) d r) N) (hs : ∀ i < N, ∀ j < N, ∀ a < 13, d a (i * N + j) = d a (j * N + i)) :
    ∀ i < N, ∑ j ∈ range N, (EA (S0 L + nbS m) (cmS m L nc n s (αS a na s m)) (fun t => (pv t).B) (fun t => (pv t).d) (epS L 2) (nlt bl) (fun i => (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i).jb) i j +
      (∑ a ∈ range (qS m), sbd (cuS N n AB' h) d i (n + a) * (if j = alS m a then (giS m a (lst 9 g)).d else 0) + ∑ a ∈ range (qS m), sbd (cuS N n AB' h) d (n + a) j * (if i = alS m a then (giS m a (lst 9 g)).d else 0))) ≤ er i := by
  intro i hi
  have hq : qS m = qaS m + nbS m := rfl
  have nC := nC_le m
  refine le_trans ?_ (budF_un (S := 6 + (2 * L + 1) + nbS m) rfl (by omega) ck i hi)
  -- couplings
  set dg : ℕ → ℕ := fun a => (giS m a (lst 9 g)).d with hdg
  set σ : ℕ → ℕ := fun a => ∑ j ∈ range N, sbd (cuS N n AB' h) d (n + a) j with hσ
  have eσ : ∀ a < nCS m, mS 112 (mH 112 (27 * N)) (Nat.add (V (n + a)) (Nat.sub (mH 112 (27 * N)) (Nat.mul (cuS N n AB' h).bb ((cuS N n AB' h).jn N)))) = σ a := fun a ha => by
    rw [hV (n + a) (by omega)]; exact sig_ok hd hN1 (by omega)
  have cut : ∀ F : ℕ → ℕ, (∀ a, nCS m ≤ a → F a = 0) → ∑ a ∈ range (qS m), F a = ∑ a ∈ range (nCS m), F a := fun F hF => by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show nCS m ≤ qS m by omega)
    rw [hk, Finset.sum_range_add, Finset.sum_eq_zero fun a _ => hF _ (Nat.le_add_right _ _), add_zero]
  have sy : ∀ a < qS m, sbd (cuS N n AB' h) d i (n + a) ≤ σ a := fun a ha => by
    have e : sbd (cuS N n AB' h) d i (n + a) = sbd (cuS N n AB' h) d (n + a) i := by
      unfold sbd
      exact Finset.sum_congr rfl fun k hk => by
        have := hs i hi (n + a) (by omega) k (Finset.mem_range.1 hk)
        show ((d k (i * N + (n + a)) : ℤ) - _).natAbs = ((d k ((n + a) * N + i) : ℤ) - _).natAbs
        rw [this]
    rw [e]; exact Finset.single_le_sum (f := fun j => sbd (cuS N n AB' h) d (n + a) j) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  have cp : ∑ j ∈ range N, (∑ a ∈ range (qS m), sbd (cuS N n AB' h) d i (n + a) * (if j = alS m a then dg a else 0) + ∑ a ∈ range (qS m), sbd (cuS N n AB' h) d (n + a) j * (if i = alS m a then dg a else 0)) ≤
      ∑ a ∈ range (nCS m), σ a * dg a + (if i < q0 then cpC (nCS m) m (fun a => σ a * dg a) i else 0) := by
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [Finset.sum_comm, ← cut (fun a => σ a * dg a) fun a ha => by rw [hdg]; dsimp only; rw [gi0 ha, mul_zero]]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha := Finset.mem_range.1 ha
      rw [← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by have := hal a ha; omega))]
      exact Nat.mul_le_mul_right _ (sy a ha)
    · rw [Finset.sum_comm]
      have e : ∀ a ∈ range (qS m), ∑ j ∈ range N, sbd (cuS N n AB' h) d (n + a) j * (if i = alS m a then dg a else 0) = if alS m a = i then σ a * dg a else 0 := fun a _ => by
        rw [← Finset.sum_mul]; simp only [eq_comm (a := i)]; split_ifs <;> simp [hσ]
      rw [Finset.sum_congr rfl e, cut _ fun a ha => by rw [hdg]; dsimp only; rw [gi0 ha, mul_zero, ite_self]]
      split_ifs with hq
      · exact le_rfl
      · refine le_of_eq (Finset.sum_eq_zero fun a ha => if_neg fun h => hq ?_)
        rw [← h]; exact hal a (by have := Finset.mem_range.1 ha; omega)
  have cpe : cpC (nCS m) m (fun a => mS 112 (mH 112 (27 * N)) (Nat.add (V (n + a)) (Nat.sub (mH 112 (27 * N)) (Nat.mul (cuS N n AB' h).bb ((cuS N n AB' h).jn N)))) * dg a) i = cpC (nCS m) m (fun a => σ a * dg a) i :=
    Finset.sum_congr rfl fun a ha => by dsimp only; rw [eσ a (Finset.mem_range.1 ha)]
  have cpT : ∑ a ∈ range (nCS m), mS 112 (mH 112 (27 * N)) (Nat.add (V (n + a)) (Nat.sub (mH 112 (27 * N)) (Nat.mul (cuS N n AB' h).bb ((cuS N n AB' h).jn N)))) * dg a = ∑ a ∈ range (nCS m), σ a * dg a :=
    Finset.sum_congr rfl fun a ha => by rw [eσ a (Finset.mem_range.1 ha)]
  rw [Finset.sum_add_distrib, EA_sum hi, eps_sum]
  set δ : ℕ → ℕ := fun t => (pv t).d with hδ
  set B : ℕ → ℕ := fun t => (pv t).B with hB
  set EP := N * (δ 0 + δ 1 + δ 2 + (B 0 + B 1 + B 2) + 2 * (∑ k ∈ range (2 * L + 1), δ (6 + k) + ∑ k ∈ range (2 * L + 1), B (6 + k))) with hEP
  set cT := ∑ a ∈ range (nCS m), σ a * dg a with hcT
  show _ ≤ (if i < nc then 2 ^ 34 * (14 * (δ 0 + δ 1 + δ 2) + (δ 3 + δ 4 + δ 5) + ∑ v ∈ range (nbS m), δ (6 + (2 * L + 1) + v)) + (EP + _) + dtN _ (lst (2 * L + 1) fun k => δ (6 + k)) + nlt bl i * nlt (lst (6 + (2 * L + 1) + nbS m) δ) _ else
        if i < n then 2 ^ 35 * (δ 0 + δ 1 + δ 2) + (EP + _) else if i < n + qaS m then _ + EP else _ + EP + 2 ^ 34 * nlt (lst (nbS m) fun v => δ (6 + (2 * L + 1) + v)) (i - (n + qaS m))) + (if i < q0 then _ else 0)
  rw [cpT, cpe]
  set cI := (if i < q0 then cpC (nCS m) m (fun a => σ a * dg a) i else 0) with hcI
  refine (add_le_add_right cp _).trans ?_
  have b0 : nc ≤ i → nlt bl i = 0 := fun h => nlt_out bl i (by omega)
  -- sums of the coefficients
  set c : ℕ → ℕ := fun t => ∑ j ∈ range N, (cmS m L nc n s (αS a na s m) i t j).natAbs with hc
  have nn : nc ≤ n := by omega
  have nN : n ≤ N := by omega
  suffices h : ∑ t ∈ range (S0 L + nbS m), c t * δ t + nlt bl i * δ (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i).jb ≤
      (if i < nc then 2 ^ 34 * (14 * (δ 0 + δ 1 + δ 2) + (δ 3 + δ 4 + δ 5) + ∑ v ∈ range (nbS m), δ (6 + (2 * L + 1) + v)) + dtN (rtl (2 ^ 3024 - 1) (2 * L + 1) (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i)) (lst (2 * L + 1) fun k => δ (6 + k)) +
          nlt bl i * nlt (lst (6 + (2 * L + 1) + nbS m) δ) (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i).jb else
        if i < n then 2 ^ 35 * (δ 0 + δ 1 + δ 2) else if i < n + qaS m then 0 else 2 ^ 34 * nlt (lst (nbS m) fun v => δ (6 + (2 * L + 1) + v)) (i - (n + qaS m))) by
    change (∑ t ∈ range (S0 L + nbS m), c t * δ t) + EP + nlt bl i * δ (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i).jb + (cT + cI) ≤ _
    generalize ∑ t ∈ range (S0 L + nbS m), c t * δ t = X1 at h ⊢
    generalize nlt bl i * δ (RLf m L nc n AB BI s (lst na fun i => ((a i : ℕ) : ℤ)) v i).jb = X2 at h ⊢
    split_ifs at h ⊢ <;> omega
  rw [sumS]
  by_cases h1 : i < nc
  · rw [if_pos h1, nlt_eq (6 + (2 * L + 1) + nbS m) δ _ (hjb i hi)]
    obtain ⟨Sr, er1, er2⟩ := rtl_ok (AB := AB) (BI := BI) (v := v) (N := N) h1 nn (by omega) nN hna (hk i h1)
    rw [er1, dtN_eq]
    have k3 : ∀ t < 3, c t ≤ 7 * 2 ^ 35 := fun t ht => cs_w3 hn h1 ht nN
    have k6 : ∀ t, 3 ≤ t → t < 6 → c t ≤ 2 ^ 34 := fun t h3 h6 => cs_w6 h1 nn h3 h6
    have ks : ∀ t, S0 L ≤ t → c t ≤ 2 ^ 34 := fun t ht => cs_ws h1 nn ht
    have p1 : c 0 * δ 0 + c 1 * δ 1 + c 2 * δ 2 ≤ 2 ^ 34 * (14 * (δ 0 + δ 1 + δ 2)) := by
      have a0 := Nat.mul_le_mul_right (δ 0) (k3 0 (by norm_num)); have a1 := Nat.mul_le_mul_right (δ 1) (k3 1 (by norm_num)); have a2 := Nat.mul_le_mul_right (δ 2) (k3 2 (by norm_num))
      have e : 2 ^ 34 * (14 * (δ 0 + δ 1 + δ 2)) = 7 * 2 ^ 35 * δ 0 + 7 * 2 ^ 35 * δ 1 + 7 * 2 ^ 35 * δ 2 := by ring
      omega
    have p2 : c 3 * δ 3 + c 4 * δ 4 + c 5 * δ 5 ≤ 2 ^ 34 * (δ 3 + δ 4 + δ 5) := by
      have a0 := Nat.mul_le_mul_right (δ 3) (k6 3 (by norm_num) (by norm_num)); have a1 := Nat.mul_le_mul_right (δ 4) (k6 4 (by norm_num) (by norm_num)); have a2 := Nat.mul_le_mul_right (δ 5) (k6 5 (by norm_num) (by norm_num))
      have e : 2 ^ 34 * (δ 3 + δ 4 + δ 5) = 2 ^ 34 * δ 3 + 2 ^ 34 * δ 4 + 2 ^ 34 * δ 5 := by ring
      omega
    have p3 : ∑ k ∈ range (2 * L + 1), c (6 + k) * δ (6 + k) ≤ ∑ k ∈ range (2 * L + 1), Sr k * δ (6 + k) := Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ (er2 k (Finset.mem_range.1 hk))
    have p4 : ∑ v ∈ range (nbS m), c (6 + (2 * L + 1) + v) * δ (6 + (2 * L + 1) + v) ≤ 2 ^ 34 * ∑ v ∈ range (nbS m), δ (6 + (2 * L + 1) + v) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (ks _ (by unfold S0; omega))
    rw [mul_add, mul_add]; omega
  · rw [if_neg h1, b0 (by omega), zero_mul, add_zero]
    by_cases h2 : i < n
    · rw [if_pos h2]
      have k : ∀ t, c t ≤ if t < 3 then 2 ^ 35 else 0 := fun t => cs_f (by omega) h2
      have z : ∀ t, ¬ t < 3 → c t * δ t = 0 := fun t ht => by have := k t; rw [if_neg ht] at this; rw [Nat.le_zero.1 this, zero_mul]
      rw [z 3 (by norm_num), z 4 (by norm_num), z 5 (by norm_num), Finset.sum_eq_zero fun k _ => z (6 + k) (by omega), Finset.sum_eq_zero fun k _ => z (6 + (2 * L + 1) + k) (by omega)]
      have a0 := Nat.mul_le_mul_right (δ 0) (k 0); have a1 := Nat.mul_le_mul_right (δ 1) (k 1); have a2 := Nat.mul_le_mul_right (δ 2) (k 2)
      norm_num at a0 a1 a2 ⊢; omega
    · rw [if_neg h2]
      have k : ∀ t, c t ≤ if S0 L ≤ t ∧ i = n + qaS m + (t - S0 L) then 2 ^ 34 else 0 := fun t => cs_a (by omega)
      have z : ∀ t, ¬ (S0 L ≤ t ∧ i = n + qaS m + (t - S0 L)) → c t * δ t = 0 := fun t ht => by have := k t; rw [if_neg ht] at this; rw [Nat.le_zero.1 this, zero_mul]
      have lo : ∀ t < 6 + (2 * L + 1), c t * δ t = 0 := fun t ht => z t fun h => absurd h.1 (by unfold S0; omega)
      rw [lo 0 (by omega), lo 1 (by omega), lo 2 (by omega), lo 3 (by omega), lo 4 (by omega), lo 5 (by omega), Finset.sum_eq_zero fun k hk => lo (6 + k) (by have := Finset.mem_range.1 hk; omega)]
      by_cases h3 : i < n + qaS m
      · rw [if_pos h3, Finset.sum_eq_zero fun v _ => z _ fun h => by omega]; simp
      · rw [if_neg h3, nlt_eq _ _ _ (show i - (n + qaS m) < nbS m by omega)]
        rw [Finset.sum_eq_single (i - (n + qaS m)) (fun v _ hv => z _ fun h => hv (by have := h.2; unfold S0 at this; omega)) fun h => absurd (Finset.mem_range.2 (by omega)) h]
        simp only [zero_add, add_zero]
        exact Nat.mul_le_mul_right _ ((k _).trans (by split_ifs <;> norm_num))
end
end PU
#print axioms PU.nC_le
#print axioms PU.gi0
#print axioms PU.bud_ok
