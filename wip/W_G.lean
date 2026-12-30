import W_F
open Finset MvPolynomial

noncomputable section

namespace PK

lemma D1_app (c : Cst) : c.D1 0 = c.q ∧ c.D1 1 = c.p ∧ c.D1 2 = 0 ∧ c.D1 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Cst.D1]

/-- degrees of the blocks -/
def Cst.D2 (c : Cst) : Fin 4 → ℕ := ![c.q + c.q + 1, c.p + c.p + 1, 0, 0]

/-- degrees of the given functions -/
def Cst.DF (c : Cst) : Fin 4 → ℕ := ![c.q, c.p + 1, 0, 0]

/-- polynomials of the entries of the certificate -/
def Pp (c : Cst) (l : ℕ → ℕ → ℕ → ℕ) (i j : ℕ) : Q := sy (fun i j => pE c (l i j)) i j
def Pd (c : Cst) (l : ℕ → ℕ → ℕ → ℕ) (i j : ℕ) : Q := sy (fun i j => pDE c (l i j)) i j

/-- polynomials of the given functions -/
structure Dat.Pol (c : Cst) (nM nF1 nF2 nN : ℕ → ℕ → ℤ) (nr : ℤ) (M F1 F2 N : ℕ → ℕ → Q) (rr : Q) : Prop where
  M : ∀ i < c.n, ∀ j < c.n, Good c.R (M i j) (nM i j) c.D2 c.Km
  F1 : ∀ a < c.k, ∀ j < c.n, Good c.R (F1 a j) (nF1 a j) c.DF c.Kf
  F2 : ∀ a < c.k, ∀ j < c.n, Good c.R (F2 a j) (nF2 a j) c.DF c.Kf
  N : ∀ i < c.n, ∀ a < c.k, Good c.R (N i a) (nN i a) c.D2 c.Kn
  rr : Good c.R rr nr ![1, 1, 0, 0] c.Kr

/-- **soundness of the cell test**: at every point of the box all four rows are dominated -/
theorem cellck_sound (c : Cst) (K : Kon) (d : Dat) (hf : Fit c) (hK : K.OK c) {l : ℕ → ℕ → ℕ → ℕ}
    (hl : ∀ i j a, i ≤ j → j < c.n + c.k → a < c.p + 1 → l i j a < 2 ^ (c.w * (c.q + 1)) ∧ l i j a &&& rep c.w (2 ^ c.w - 2 ^ (c.b + 1)) (c.q + 1) = 0)
    {U : List (List (List ℕ))} (hU : U = lst (c.n + c.k) fun i => lst (c.n + c.k - i) fun j => lst (c.p + 1) (l i (i + j)))
    {Kv : ℕ → ℤ} (hKv : ∀ i < c.n, (Kv i).natAbs ≤ c.kb) {nM nF1 nF2 nN : ℕ → ℕ → ℤ} {eD eG eGt eH : ℕ → ℤ} (hd : d.Is c.n c.k (Int.ofNat K.Y) Kv nM nF1 nF2 nN eD eG eGt eH)
    {M F1 F2 N : ℕ → ℕ → Q} {rr : Q} (hp : Dat.Pol c nM nF1 nF2 nN d.rr M F1 F2 N rr) (ck : cellck c K d U = true) {x : Fin 4 → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    let P := Pp c l; let dP := Pd c l; let Q' := fun i a => P i (c.n + a); let dQ := fun i a => dP i (c.n + a); let R := fun a b => P (c.n + a) (c.n + b); let dR := fun a b => dP (c.n + a) (c.n + b)
    let DD := dP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv P dP M Q' F2; let GG := gP' c.n c.k (2 ^ (c.s + c.e)) c.h Kv P Q' dQ R F1 N; let HH := hP' c.n (2 ^ (2 * c.s + c.e)) c.h rr Kv Q' dR
    ∃ g gt : ℕ → ℝ, (∀ i < c.n, ∑ a ∈ range c.k, |evr x (GG i a)| ≤ g i) ∧ (∀ a < c.k, ∑ i ∈ range c.n, |evr x (GG i a)| ≤ gt a) ∧
      (∀ i < c.n, (eD i : ℝ) + c.ln * (g i + eG i) / c.ld ≤ evr x (DD i i) - ∑ j ∈ (range c.n).erase i, |evr x (DD i j)|) ∧
      (∀ a < c.k, (eH a : ℝ) + c.rm * c.ld * (gt a + eGt a) / c.ln ≤ evr x (HH a a) - ∑ b ∈ (range c.k).erase a, |evr x (HH a b)|) ∧
      ∑ i ∈ range c.n, ∑ a ∈ range c.k, |evr x (Q' i a)| + ∑ b ∈ range c.k, ∑ a ∈ range c.k, |evr x (R b a)| ≤ c.qB := by
  intro P dP Q' dQ R dR DD GG HH
  obtain ⟨q0, q1, q2, q3⟩ := D1_app c
  -- entries
  have ge : ∀ i j, i ≤ j → j < c.n + c.k → Good c.R (pE c (l i j)) (eV K.X K.bv (lst (c.p + 1) (l i j))) c.D1 c.K0 ∧
      Good c.R (pDE c (l i j)) (PK.eD K.X K.bd (lst (c.p + 1) (l i j))) c.D1 c.Kd := fun i j hij hj => by
    rw [hK.X, hK.bv, hK.bd]
    exact entry_good c hf.b (fun a ha => (hl i j a hij hj ha).1) fun a ha => (hl i j a hij hj ha).2
  let nP := sy fun i j => eV K.X K.bv (lst (c.p + 1) (l i j))
  let ndP := sy fun i j => PK.eD K.X K.bd (lst (c.p + 1) (l i j))
  have gP : ∀ i < c.n + c.k, ∀ j < c.n + c.k, Good c.R (P i j) (nP i j) c.D1 c.K0 := fun i hi j hj => by
    simp only [P, Pp, nP, sy]; split_ifs with h
    · exact (ge i j h hj).1
    · exact (ge j i (by omega) hi).1
  have gdP : ∀ i < c.n + c.k, ∀ j < c.n + c.k, Good c.R (dP i j) (ndP i j) c.D1 c.Kd := fun i hi j hj => by
    simp only [dP, Pd, ndP, sy]; split_ifs with h
    · exact (ge i j h hj).2
    · exact (ge j i (by omega) hi).2
  have num := cellck_num c K d (u := fun i j => lst (c.p + 1) (l i j)) hU hf.kn hd ck
  obtain ⟨nD, nH, nQ⟩ := num
  have w1 := hf.w
  -- degrees
  have dd : ∀ i, c.D1 i + c.D1 i ≤ c.D2 i := fun i => by
    fin_cases i
    · show c.D1 0 + c.D1 0 ≤ c.q + c.q + 1; omega
    · show c.D1 1 + c.D1 1 ≤ c.p + c.p + 1; omega
    · show c.D1 2 + c.D1 2 ≤ 0; omega
    · show c.D1 3 + c.D1 3 ≤ 0; omega
  have dx : ∀ i, (Pi.single 1 1 : Fin 4 → ℕ) i + c.D1 i ≤ c.D2 i := fun i => by
    have := hf.p0
    fin_cases i
    · show (Pi.single 1 1 : Fin 4 → ℕ) 0 + c.D1 0 ≤ c.q + c.q + 1; rw [Pi.single_eq_of_ne (by decide)]; omega
    · show (Pi.single 1 1 : Fin 4 → ℕ) 1 + c.D1 1 ≤ c.p + c.p + 1; rw [Pi.single_eq_same]; omega
    · show (Pi.single 1 1 : Fin 4 → ℕ) 2 + c.D1 2 ≤ 0; rw [Pi.single_eq_of_ne (by decide)]; omega
    · show (Pi.single 1 1 : Fin 4 → ℕ) 3 + c.D1 3 ≤ 0; rw [Pi.single_eq_of_ne (by decide)]; omega
  have df : ∀ i, c.D1 i + c.DF i ≤ c.D2 i := fun i => by
    fin_cases i
    · show c.D1 0 + c.q ≤ c.q + c.q + 1; omega
    · show c.D1 1 + (c.p + 1) ≤ c.p + c.p + 1; omega
    · show c.D1 2 + 0 ≤ 0; omega
    · show c.D1 3 + 0 ≤ 0; omega
  have dr : ∀ i, (![1, 1, 0, 0] : Fin 4 → ℕ) i + c.D1 i + c.D1 i ≤ c.D2 i := fun i => by
    fin_cases i
    · show 1 + c.D1 0 + c.D1 0 ≤ c.q + c.q + 1; omega
    · show 1 + c.D1 1 + c.D1 1 ≤ c.p + c.p + 1; omega
    · show 0 + c.D1 2 + c.D1 2 ≤ 0; omega
    · show 0 + c.D1 3 + c.D1 3 ≤ 0; omega
  have n0 := hf.n0
  have fits : ∀ m, m ≤ c.n → 0 < m → ∀ i, (Function.update c.D2 2 (m - 1)) i < c.R.d i := fun m hm m0 i => by
    have h1 := hf.De; have h2 := hf.Dx
    fin_cases i
    · show c.q + c.q + 1 < c.De; exact h1
    · show c.p + c.p + 1 < c.Dx; exact h2
    · show (Function.update c.D2 2 (m - 1)) 2 < c.n; rw [Function.update_self]; omega
    · show 0 < 1; exact one_pos
  have hXe : K.hX = (c.h : ℤ) + 2 ^ (c.R.w * c.R.st 1 * 1) := by rw [hK.hX, st1, mul_one]; rfl
  have na : (2 ^ (c.s + c.e) : ℤ).natAbs = 2 ^ (c.s + c.e) := by rw [Int.natAbs_pow]; rfl
  have na3 : (2 ^ (2 * c.s + c.e) : ℤ).natAbs = 2 ^ (2 * c.s + c.e) := by rw [Int.natAbs_pow]; rfl
  have Yp : ∀ j : ℕ, (Int.ofNat K.Y) ^ j = (2 : ℤ) ^ (c.R.w * c.R.st 2 * j) := fun j => by
    rw [hK.Y, st2, pow_mul (2 : ℤ)]; simp; rfl
  have Ypn : ∀ j : ℕ, 1 * K.Y ^ j = 2 ^ (c.R.w * c.R.st 2 * j) := fun j => by rw [hK.Y, one_mul, ← pow_mul, st2]; rfl
  have hH' : K.H * (2 ^ c.R.w - 1) = 2 ^ (c.R.w - 1) * (2 ^ (c.R.w * c.R.size) - 1) := hK.H
  have KDx : ∀ i < c.n, ∀ j < c.n, Good c.R (DD i j) (dn c.n c.k (2 ^ (c.s + c.e)) ((c.h : ℤ) + 2 ^ (c.R.w * c.R.st 1 * 1)) Kv nP ndP nM (fun i a => nP i (c.n + a)) nF2 i j) c.D2
      (2 ^ (c.s + c.e) * (c.K0 + (c.h + 1) * c.Kd) + c.Km + c.k * (c.K0 * c.Kf + c.Kf * c.K0) + c.n * (c.kb * c.K0 * c.K0)) := fun i hi j hj => by
    have := dn_good (R := c.R) (n := c.n) (k := c.k) (D1 := c.D1) (D2 := c.D2) (s2 := 2 ^ (c.s + c.e)) (h := (c.h : ℤ)) (Kv := Kv) (fun i hi j hj => gP i (by omega) j (by omega)) (fun i hi j hj => gdP i (by omega) j (by omega)) hp.M
      (fun i hi a ha => gP i (by omega) (c.n + a) (by omega)) hp.F2 hKv dd dx df hi hj
    rwa [na, Int.natAbs_natCast] at this
  have KDn : ∀ i < c.n, ∀ j < c.n, Good c.R (DD i j) (dn c.n c.k (2 ^ (c.s + c.e)) ((c.h : ℤ) + 2 ^ (c.R.w * c.R.st 1 * 1)) Kv nP ndP nM (fun i a => nP i (c.n + a)) nF2 i j) c.D2
      (2 ^ (c.s + c.e) * (c.K0 + (c.h + 1) * c.Kd) + (c.Km + c.Kn) + c.k * (c.K0 * c.Kf + c.Kf * c.K0) + c.n * (c.kb * c.K0 * c.K0)) := fun i hi j hj =>
    (KDx i hi j hj).mono (fun _ => le_rfl) (by omega)
  have KGn : ∀ i < c.n, ∀ a < c.k, Good c.R (GG i a) (gn c.n c.k (2 ^ (c.s + c.e)) ((c.h : ℤ) + 2 ^ (c.R.w * c.R.st 1 * 1)) Kv nP (fun i a => nP i (c.n + a)) (fun i a => ndP i (c.n + a))
      (fun a b => nP (c.n + a) (c.n + b)) nF1 nN i a) c.D2 (c.Kn + 2 ^ (c.s + c.e) * (c.K0 + (c.h + 1) * c.Kd) + c.k * (c.Kf * c.K0) + c.n * (c.kb * c.K0 * c.K0)) := fun i hi a ha => by
    have := gn_good (R := c.R) (n := c.n) (k := c.k) (D1 := c.D1) (D2 := c.D2) (s2 := 2 ^ (c.s + c.e)) (h := (c.h : ℤ)) (Kv := Kv) (P := P) (Q' := Q') (dQ := dQ) (R' := R) (F1 := F1) (fun i hi j hj => gP i (by omega) j (by omega))
      (fun i hi a ha => gP i (by omega) (c.n + a) (by omega)) (fun i hi a ha => gdP i (by omega) (c.n + a) (by omega)) (fun a ha b hb => gP (c.n + a) (by omega) (c.n + b) (by omega)) hp.F1 hp.N hKv dd dx df hi ha
    rwa [na, Int.natAbs_natCast] at this
  have KHn : ∀ a < c.k, ∀ b < c.k, Good c.R (HH a b) (hn c.n (2 ^ (2 * c.s + c.e)) ((c.h : ℤ) + 2 ^ (c.R.w * c.R.st 1 * 1)) d.rr Kv (fun i a => nP i (c.n + a)) (fun a b => ndP (c.n + a) (c.n + b)) a b) c.D2
      (2 ^ (2 * c.s + c.e) * ((c.h + 1) * c.Kd) + c.n * (c.Kr * (c.kb * c.K0) * c.K0)) := fun a ha b hb => by
    have := hn_good (R := c.R) (n := c.n) (k := c.k) (D1 := c.D1) (D2 := c.D2) (s3 := 2 ^ (2 * c.s + c.e)) (h := (c.h : ℤ)) (Kv := Kv) (fun i hi a ha => gP i (by omega) (c.n + a) (by omega))
      (fun a ha b hb => gdP (c.n + a) (by omega) (c.n + b) (by omega)) hp.rr hKv dr dx ha hb
    rwa [na3, Int.natAbs_natCast] at this
  have z2 : ∀ {P : Q} {N : ℤ} {K : ℕ}, Good c.R P N c.D2 K → ∀ u ∈ P.support, u 2 = 0 := fun h u hu => Nat.le_zero.1 (h.deg u hu 2)
  have bG : ∀ m, m ≤ c.n → m * (c.Kn + 2 ^ (c.s + c.e) * (c.K0 + (c.h + 1) * c.Kd) + c.k * (c.Kf * c.K0) + c.n * (c.kb * c.K0 * c.K0)) < 2 ^ (c.w - 1) := fun m hm => by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (Nat.le_add_right _ _) hf.KD)
    refine Nat.mul_le_mul hm ?_
    have : c.k * (c.Kf * c.K0) ≤ c.k * (c.K0 * c.Kf + c.Kf * c.K0) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega
  have ldp : (0 : ℤ) < (c.ld : ℤ) := by exact_mod_cast hf.ld
  have lnp : (0 : ℤ) < (c.ln : ℤ) := by exact_mod_cast hf.ln
  refine ⟨fun i => (aK K.B1 K.H1 K.H (∑ a ∈ range c.k, gn c.n c.k K.s2 K.hX Kv nP (fun i a => nP i (c.n + a)) (fun i a => ndP i (c.n + a)) (fun a b => nP (c.n + a) (c.n + b)) nF1 nN i a * (Int.ofNat K.Y) ^ a) : ℕ),
    fun a => (aK K.B1 K.H1 K.H (∑ i ∈ range c.n, gn c.n c.k K.s2 K.hX Kv nP (fun i a => nP i (c.n + a)) (fun i a => ndP i (c.n + a)) (fun a b => nP (c.n + a) (c.n + b)) nF1 nN i a * (Int.ofNat K.Y) ^ i) : ℕ), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases k0 : c.k = 0
    · rw [k0, Finset.range_zero, Finset.sum_empty]; exact Nat.cast_nonneg _
    have g := row_good (R := c.R) (D := c.D2) rfl c.k (e := GG i) fun a ha => KGn i hi a ha
    have := rowS_sound (R := c.R) (fun a ha => z2 (KGn i hi a ha)) g (fits c.k hf.kn (by omega)) w1 hH' (bG c.k hf.kn) hx
    simp only [hK.B1, hK.H1, hK.s2, hXe, Yp]
    exact this
  · intro a ha
    have g := row_good (R := c.R) (D := c.D2) rfl c.n (e := fun i => GG i a) fun i hi => KGn i hi a ha
    have := rowS_sound (R := c.R) (fun i hi => z2 (KGn i hi a ha)) g (fits c.n le_rfl n0) w1 hH' (bG c.n le_rfl) hx
    simp only [hK.B1, hK.H1, hK.s2, hXe, Yp]
    exact this
  · intro i hi
    have g := row_good (R := c.R) (D := c.D2) rfl c.n (e := DD i) fun j hj => KDn i hi j hj
    have t := nD i hi
    simp only [hK.B, hK.B1, hK.H1, hK.s2, hXe, Yp, Ypn, im_eq, ia_eq] at t
    have := rowT_sound (R := c.R) hi (fun j hj => z2 (KDn i hi j hj)) g (fits c.n le_rfl n0) (by rw [Function.update_self]; omega) w1 hH' hf.KD ldp t hx
    refine le_trans (le_of_eq ?_) this
    simp only [hK.B1, hK.H1, hK.s2, hXe, Yp]
    push_cast
    rfl
  · intro a ha
    have g := row_good (R := c.R) (D := c.D2) rfl c.k (e := HH a) fun b hb => KHn a ha b hb
    have t := nH a ha
    simp only [hK.B, hK.B1, hK.H1, hK.s2, hK.s3, hXe, Yp, Ypn, im_eq, ia_eq] at t
    have := rowT_sound (R := c.R) ha (fun b hb => z2 (KHn a ha b hb)) g (fits c.k hf.kn (by omega)) (by rw [Function.update_self]; omega) w1 hH' hf.KH lnp t hx
    refine le_trans (le_of_eq ?_) this
    simp only [hK.B1, hK.H1, hK.s2, hXe, Yp]
    push_cast
    rw [show ((Int.ofNat (Nat.mul c.rm c.ld) : ℤ) : ℝ) = (c.rm : ℝ) * c.ld from by
      show (((c.rm * c.ld : ℕ) : ℤ) : ℝ) = _
      push_cast; ring]
    rfl
  · -- norms of Q and R
    have hb : c.k * c.K0 < 2 ^ (c.w - 1) := by
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (Nat.le_add_right _ _) hf.KD)
      refine Nat.mul_le_mul hf.kn ?_
      have : c.K0 ≤ 2 ^ (c.s + c.e) * (c.K0 + (c.h + 1) * c.Kd) := by
        have h1 : 1 ≤ 2 ^ (c.s + c.e) := Nat.one_le_two_pow
        calc c.K0 = 1 * c.K0 := (one_mul _).symm
          _ ≤ 2 ^ (c.s + c.e) * (c.K0 + (c.h + 1) * c.Kd) := Nat.mul_le_mul h1 (Nat.le_add_right _ _)
      omega
    have z1 : ∀ {P : Q} {N : ℤ} {K : ℕ}, Good c.R P N c.D1 K → ∀ u ∈ P.support, u 2 = 0 := fun h u hu => Nat.le_zero.1 ((h.deg u hu 2).trans q2.le)
    have fit1 : 0 < c.k → ∀ i, (Function.update c.D1 2 (c.k - 1)) i < c.R.d i := fun k0 i => by
      have h1 := hf.De; have h2 := hf.Dx; have h3 := hf.kn
      fin_cases i
      · show c.D1 0 < c.De; omega
      · show c.D1 1 < c.Dx; omega
      · show (Function.update c.D1 2 (c.k - 1)) 2 < c.n; rw [Function.update_self]; omega
      · show c.D1 3 < 1; omega
    have rowb : ∀ i < c.n + c.k, ∑ a ∈ range c.k, |evr x (P i (c.n + a))| ≤ (aK K.B1 K.H1 K.H (∑ a ∈ range c.k, nP i (c.n + a) * (Int.ofNat K.Y) ^ a) : ℕ) := fun i hi => by
      by_cases k0 : c.k = 0
      · rw [k0, Finset.range_zero, Finset.sum_empty]; exact Nat.cast_nonneg _
      have g := row_good (R := c.R) (D := c.D1) q2 c.k (e := fun a => P i (c.n + a)) fun a ha => gP i hi (c.n + a) (by omega)
      have := rowS_sound (R := c.R) (fun a ha => z1 (gP i hi (c.n + a) (by omega))) g (fit1 (by omega)) w1 hH' hb hx
      simp only [hK.B1, hK.H1, Yp]
      exact this
    have s1 := Finset.sum_le_sum fun i (hi : i ∈ range c.n) => rowb i (by have := Finset.mem_range.1 hi; omega)
    have s2 := Finset.sum_le_sum fun b (hb : b ∈ range c.k) => rowb (c.n + b) (by have := Finset.mem_range.1 hb; omega)
    refine (add_le_add s1 s2).trans ?_
    exact_mod_cast nQ

end PK

#print axioms PK.cellck_sound
