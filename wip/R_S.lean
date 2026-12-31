import R_R
open Finset

/-! ### chain with two operator lists (the multiplier is constant below a radius) -/
namespace PU
open PK
noncomputable section

/-- the two operators differ in the potential only -/
structure Agr (R' R : OR) : Prop where
  A : ∀ r g, R'.A r g = R.A r g
  B : ∀ r g, R'.B r g = R.B r g
  sf : ∀ b r, R'.sf b r = R.sf b r
  sc : R'.sc = R.sc
lemma Agr.refl (R : OR) : Agr R R := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
lemma srS_ag {R' R : OR} (h : Agr R' R) (m : ℕ) : srS R' m = srS R m := by funext v r; unfold srS; rw [h.sf]
lemma G_ag {R' R : OR} (h : Agr R' R) (a : ℕ) (r : ℝ) : R'.G a r = R.G a r := by unfold OR.G; rw [h.sc, h.A, h.B]
lemma FS_ag {R' R : OR} (h : Agr R' R) (m n : ℕ) : FS R' m n = FS R m n := by funext r a j; unfold FS gS; simp only [G_ag h]

/-- **certificate for the true operator from the steps of a chain**, counted from outside; the potential `W` may use another operator list in every cell -/
theorem chain_cert3 {R : OR} {Rk : ℕ → OR} {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {K Y M : ℕ} (hM : 0 < M) {cd : ℕ → CN} {V : ℕ → List ℕ} {y : ℝ} {ρ : ℕ → ℝ}
    (ag : ∀ k < M, Agr (Rk k) R) (st : ∀ k < M, StepOk (Rk k) P hP.S.hn K Y (cd k) (V k) y (ρ k)) (cj : ∀ k, k + 1 < M → jcS P (V k) (V (k + 1)) = true)
    (hρ : ∀ k ≤ M, 0 < ρ k) (hs : ∀ k < M, ρ (k + 1) = ρ k * (1 - 1 / (cd k).C.h))
    {W R1 R2 q2 lam : ℝ → ℝ} {bp : ℝ → ℕ → ℝ} {bk : ℕ → ℝ → ℕ → ℝ} (hR1 : ∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) (hR2 : ∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r))
    (hq2 : ∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3)))
    (hW : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, (cd k).C.fL (Rk k) P.m P.L (ρ k) (ρ k / y) 3 x ≤ (ρ k * (1 + x / (cd k).C.h)) ^ 2 * W (ρ k * (1 + x / (cd k).C.h)))
    (hbp : ∀ k < M, ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < P.L + 1 - P.m, (ρ k * (1 + x / (cd k).C.h)) ^ 2 * bk k (ρ k * (1 + x / (cd k).C.h)) (P.m + i) ≤
      nlt (cd k).bl i / 2 ^ 34 * (cd k).C.fL (Rk k) P.m P.L (ρ k) (ρ k / y) (P.RL (cd k).C.inn i).jb x)
    (hl : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), lam r = (cd k).C.yh / 2 ^ 43 / y) (hb : ∀ k < M, ∀ r ∈ Set.Ioo (ρ (k + 1)) (ρ k), bp r = bk k r) {κ : ℝ → Fin P.n → ℝ} (hκ : ∀ r i, 1 / κ r i = KlS P.m P.L i / 2 ^ 10) :
    ∃ (U : HU.UCert (Fin P.n ⊕ Fin (qS P.m)) (HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn)))
        (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m))) (HU.Gb (FS R P.m P.n)) HU.eb (HU.Kb κ)) (d : ℕ → ℕ → ℕ → ℕ), U.n = M ∧ (∀ k ≤ M, U.ρ k = ρ (M - k)) ∧ (∀ k < M, VDig P (cd k).C.h (V k) (d k)) ∧
      (∀ i j, U.S 0 (ρ M) i j = SV P (d (M - 1)) (ix P.n i) (ix P.n j) (-1)) ∧ ∀ i j, U.S (M - 1) (ρ 0) i j = SV P (d 0) (ix P.n i) (ix P.n j) 0 := by
  have H := fun k (hk : k < M) => (st k hk).2.2 (bp := bk k) (fun r hr => by rw [(ag k hk).A]; exact hR1 r hr) (fun r hr => by rw [(ag k hk).A]; exact hR2 r hr) (fun r hr => by rw [(ag k hk).B]; exact hq2 r hr) (hW k hk) (hbp k hk) hκ
  have h2 : ∀ k < M, 2 ≤ (cd k).C.h := fun k hk => (st k hk).1
  choose! d d1 d2 d3 d4 d5 using fun k (hk : k < M) => H k hk
  have dig : ∀ k < M, VDig P (cd k).C.h (V k) (d k) := fun k hk => ⟨d1 k hk, d2 k hk, d3 k hk⟩
  let c : ℕ → UC := fun k => cuS P.N P.n P.AB (cd k).C.h
  have hh : ∀ k < M, (0 : ℝ) < (cd k).C.h := fun k hk => by exact_mod_cast (by have := h2 k hk; omega : 0 < (cd k).C.h)
  have mo : ∀ k < M, ρ (k + 1) ≤ ρ k := fun k hk => by
    have p1 := hh k hk
    have p2 : 0 ≤ 1 / ((cd k).C.h : ℝ) := by positivity
    rw [hs k hk]; exact mul_le_of_le_one_right (hρ k hk.le).le (by linarith)
  have xo : ∀ k < M, ((cd k).C.h : ℝ) * (ρ k / ρ k - 1) = 0 := fun k hk => by rw [div_self (hρ k hk.le).ne']; ring
  have xi : ∀ k < M, ((cd k).C.h : ℝ) * (ρ (k + 1) / ρ k - 1) = -1 := fun k hk => by
    rw [hs k hk, mul_div_cancel_left₀ _ (hρ k hk.le).ne']; have := (hh k hk).ne'; field_simp; ring
  have nN : P.N = P.n + qS P.m := hP.S.hN
  have ixl : ∀ i : Fin P.n ⊕ Fin (qS P.m), ix P.n i < P.N := fun i => by
    rcases i with i | i
    · show (i : ℕ) < P.N; have := i.2; omega
    · show P.n + (i : ℕ) < P.N; have := i.2; omega
  refine ⟨⟨M, fun k => ρ (M - k), fun k r i j => sR (c (M - 1 - k)) (d (M - 1 - k)) (ρ (M - 1 - k)) (ix P.n i) (ix P.n j) r, fun k r i j => dRr (c (M - 1 - k)) (d (M - 1 - k)) (ρ (M - 1 - k)) (ix P.n i) (ix P.n j) r,
    hM, hρ _ (Nat.sub_le _ _), fun k hk => ?_, fun k hk r i j => ?_, fun k hk r i j => sR_deriv _ _ _ _ _ _, fun k hk r hr z => ?_, fun k hk z => ?_⟩, d, rfl, fun k _ => rfl, dig, fun i j => ?_, fun i j => ?_⟩
  · have := mo (M - 1 - k) (by omega)
    rwa [show M - 1 - k + 1 = M - k by omega, show M - 1 - k = M - (k + 1) by omega] at this
  · exact d4 (M - 1 - k) (by omega) _ (ixl i) _ (ixl j) r
  · have kk : M - 1 - k < M := by omega
    have hr' : r ∈ Set.Ioo (ρ (M - 1 - k + 1)) (ρ (M - 1 - k)) := by
      have : r ∈ Set.Ioo (ρ (M - k)) (ρ (M - (k + 1))) := hr
      rwa [show M - k = M - 1 - k + 1 by omega, show M - (k + 1) = M - 1 - k by omega] at this
    have q := d5 (M - 1 - k) kk r ⟨by rw [← hs _ kk]; exact hr'.1.le, hr'.2.le⟩ z
    have es : srS R P.m = srS (Rk (M - 1 - k)) P.m := (srS_ag (ag _ kk) _).symm
    have ef : FS R P.m P.n = FS (Rk (M - 1 - k)) P.m P.n := (FS_ag (ag _ kk) _ _).symm
    rw [es, ef]
    have e : HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (lam r) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn))) (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS (Rk (M - 1 - k)) P.m) (k := qS P.m)) r =
        HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) ((cd (M - 1 - k)).C.yh / 2 ^ 43 / y) (HR.gp P.L r y) (bk (M - 1 - k) r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn))) (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS (Rk (M - 1 - k)) P.m) (k := qS P.m)) r := by
      funext i j
      rcases i with i | i <;> rcases j with j | j
      · show r ^ 2 * HR.Mx _ _ _ _ _ _ _ _ (lam r) _ (bp r) _ _ = _
        rw [hl _ kk r hr', hb _ kk r hr']; rfl
      · rfl
      · rfl
      · rfl
    rw [e]; exact q
  · have kk : M - 1 - k < M := by omega
    have k' : M - 1 - (k + 1) < M := by omega
    have j := jcS_sound (dig _ k') (dig _ kk) (by have := cj (M - 1 - (k + 1)) (by omega); rwa [show M - 1 - (k + 1) + 1 = M - 1 - k by omega] at this)
    refine le_of_eq ?_
    show HU.qf _ z = HU.qf _ z
    congr 1
    funext i j'
    show sE (c (M - 1 - k)) (d (M - 1 - k)) _ _ (((cd (M - 1 - k)).C.h : ℝ) * (ρ (M - (k + 1)) / ρ (M - 1 - k) - 1)) = sE (c (M - 1 - (k + 1))) (d (M - 1 - (k + 1))) _ _ (((cd (M - 1 - (k + 1))).C.h : ℝ) * (ρ (M - (k + 1)) / ρ (M - 1 - (k + 1)) - 1))
    have e1 : M - (k + 1) = M - 1 - k := by omega
    have x1 := xo _ kk
    have x2 := xi _ k'
    rw [show M - 1 - (k + 1) + 1 = M - (k + 1) by omega] at x2
    rw [x2, e1, x1]
    exact j _ (ixl i) _ (ixl j')
  · show sE (c (M - 1 - 0)) (d (M - 1 - 0)) _ _ (((cd (M - 1 - 0)).C.h : ℝ) * (ρ M / ρ (M - 1 - 0) - 1)) = _
    have x2 := xi (M - 1) (by omega)
    rw [show M - 1 + 1 = M by omega] at x2
    rw [show M - 1 - 0 = M - 1 from rfl, x2]; rfl
  · show sE (c (M - 1 - (M - 1))) (d (M - 1 - (M - 1))) _ _ (((cd (M - 1 - (M - 1))).C.h : ℝ) * (ρ 0 / ρ (M - 1 - (M - 1)) - 1)) = _
    rw [Nat.sub_self, xo 0 hM]; rfl


lemma gd_l {α : Type} (d : α) : ∀ (l m : List α) (k : ℕ), k < l.length → (l ++ m).getD k d = l.getD k d
  | [], _, k, h => absurd h (Nat.not_lt_zero k)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, m, k + 1, h => gd_l d l m k (Nat.lt_of_succ_lt_succ h)
lemma gd_r {α : Type} (d : α) : ∀ (l m : List α) (k : ℕ), (l ++ m).getD (l.length + k) d = m.getD k d
  | [], m, k => by show m.getD (0 + k) d = _; rw [Nat.zero_add]
  | a :: l, m, k => by
    show (a :: (l ++ m)).getD (l.length + 1 + k) d = _
    rw [show l.length + 1 + k = l.length + k + 1 by omega]; exact gd_r d l m k

/-- outer cells with the first list, inner cells with the second one -/
theorem ch2_sound {O1 O0 : OR0} {R1 R0 : OR} (h1 : O1.Ok R1) (h0 : O0.Ok R0) {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {G : GC} {K Y : ℕ} {b e : List ℕ → Bool} {S0 : List ℕ} {D : CN} {d1 d0 : List CN} {y : ℝ} (hy : 0 < y) {ρ0 : ℝ}
    (ck : chF (toON O1) P G (toKN P) K Y b (chN (toON O0) P G (toKN P) K Y e d0) S0 D d1 = true)
    (g : ∀ k < (D :: d1 ++ d0).length, 0 < rhoC (D :: d1 ++ d0) ρ0 k ∧ Geo ((D :: d1 ++ d0).getD k dC).C y (rhoC (D :: d1 ++ d0) ρ0 k)) :
    ∃ V : ℕ → List ℕ, b (V 0) = true ∧ e (V (d1.length + d0.length)) = true ∧
      (∀ k < (D :: d1 ++ d0).length, StepOk (if k ≤ d1.length then R1 else R0) P hP.S.hn K Y ((D :: d1 ++ d0).getD k dC) (V k) y (rhoC (D :: d1 ++ d0) ρ0 k)) ∧
      ∀ k, k + 1 < (D :: d1 ++ d0).length → jcS P (V k) (V (k + 1)) = true := by
  have len : (D :: d1 ++ d0).length = d1.length + 1 + d0.length := by simp; omega
  have gl : ∀ k ≤ d1.length, (D :: d1 ++ d0).getD k dC = (D :: d1).getD k dC := fun k hk => by
    exact gd_l _ (D :: d1) d0 k (by show k < d1.length + 1; omega)
  have gr : ∀ k, (D :: d1 ++ d0).getD (d1.length + 1 + k) dC = d0.getD k dC := fun k => by
    exact gd_r _ (D :: d1) d0 k
  have rl : ∀ k ≤ d1.length + 1, rhoC (D :: d1 ++ d0) ρ0 k = rhoC (D :: d1) ρ0 k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      show rhoC (D :: d1 ++ d0) ρ0 k * (1 - 1 / (((D :: d1 ++ d0).getD k dC).C.h : ℝ)) = rhoC (D :: d1) ρ0 k * (1 - 1 / (((D :: d1).getD k dC).C.h : ℝ))
      rw [ih (by omega), gl k (by omega)]
  have rr : ∀ k, rhoC (D :: d1 ++ d0) ρ0 (d1.length + 1 + k) = rhoC d0 (rhoC (D :: d1) ρ0 (d1.length + 1)) k := by
    intro k
    induction k with
    | zero => exact rl _ le_rfl
    | succ k ih =>
      show rhoC (D :: d1 ++ d0) ρ0 (d1.length + 1 + k) * (1 - 1 / (((D :: d1 ++ d0).getD (d1.length + 1 + k) dC).C.h : ℝ)) = rhoC d0 _ k * (1 - 1 / ((d0.getD k dC).C.h : ℝ))
      rw [ih, gr k]
  obtain ⟨V, v1, v2, v3, v4⟩ := chF_sound h1 hP hy (ρ0 := ρ0) ck fun k hk => by
    have := g k (by rw [len]; omega)
    rwa [gl k (by omega), rl k (by omega)] at this
  obtain ⟨V', w1, w2, w3⟩ := chN_sound h0 hP hy d0 (V d1.length) (rhoC (D :: d1) ρ0 (d1.length + 1)) v2 fun k hk => by
    have := g (d1.length + 1 + k) (by rw [len]; omega)
    rwa [gr k, rr k] at this
  refine ⟨fun k => if k ≤ d1.length then V k else V' (k - d1.length), ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · show b (if 0 ≤ d1.length then V 0 else _) = true; rw [if_pos (Nat.zero_le _)]; exact v1
  · show e (if d1.length + d0.length ≤ d1.length then V (d1.length + d0.length) else V' (d1.length + d0.length - d1.length)) = true
    by_cases q : d0.length = 0
    · rw [if_pos (by omega), q, add_zero, ← w1, ← q]; exact w3
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact w3
  · show StepOk _ _ _ _ _ _ (if k ≤ d1.length then V k else V' (k - d1.length)) _ _
    by_cases q : k ≤ d1.length
    · rw [if_pos q, if_pos q, gl k q, rl k (by omega)]; exact v3 k (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, k = d1.length + 1 + j := ⟨k - (d1.length + 1), by omega⟩
      rw [if_neg q, if_neg q, gr j, rr j, show d1.length + 1 + j - d1.length = j + 1 by omega]
      exact (w2 j (by rw [len] at hk; omega)).1
  · show jcS P (if k ≤ d1.length then V k else V' (k - d1.length)) (if k + 1 ≤ d1.length then V (k + 1) else V' (k + 1 - d1.length)) = true
    by_cases q : k + 1 ≤ d1.length
    · rw [if_pos (by omega), if_pos q]; exact v4 k (by omega)
    · rw [if_neg q]
      by_cases q' : k ≤ d1.length
      · have : k = d1.length := by omega
        subst this
        rw [if_pos le_rfl, Nat.add_sub_cancel_left, ← w1]
        exact (w2 0 (by rw [len] at hk; omega)).2
      · obtain ⟨j, rfl⟩ : ∃ j, k = d1.length + 1 + j := ⟨k - (d1.length + 1), by omega⟩
        rw [if_neg q', show d1.length + 1 + j - d1.length = j + 1 by omega, show d1.length + 1 + j + 1 - d1.length = j + 1 + 1 by omega]
        exact (w2 (j + 1) (by rw [len] at hk; omega)).2
end
end PU
#print axioms PU.chain_cert3
#print axioms PU.ch2_sound
