import S_U
open Finset

/-! ### the packed numbers of a family are correct -/
namespace PU
open PK
noncomputable section
universe u
variable {β : Type u}

/-- all exponentials valid, with bounds -/
def okl (ms : List MD) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and (and a.ok (and (Nat.ble a.B (Nat.pow 2 62)) (Nat.ble a.d (Nat.pow 2 62)))) ih) ms
def s0l (ms : List MD) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => Nat.add (Nat.add a.B a.d) ih) ms
def Xn (BS : ℕ) (F : FN) (ms : List MD) : ℕ := Nat.sub (Nat.add F.P (dtN F.cp (mp (ebn BS) ms))) (Nat.add F.M (dtN F.cn (mp (ebn BS) ms)))
def Yn (F : FN) (ms : List MD) : ℕ := Nat.add (dtN F.ab (mp (fun m : MD => Nat.add m.B (Nat.shiftLeft m.d 2000)) ms)) (Nat.mul (Nat.shiftLeft (s0l ms) 2000) F.J1)

lemma famN_eq (BS BR MK : ℕ) (F : FN) (xs : List MD) (R : ℕ) (k : ℤ → List ℕ → List ℕ → Bool → β) : famN BS BR MK F xs R k =
    hoB2L BR MK (Yn F (selG F.gp xs)) F.m F.L (io F.m 0) fun bs es o2 => hoN (Nat.mul 24 F.m) F.MT F.hT (Xn BS F (selG F.gp xs)) R (fun a => k a bs es (and (okl (selG F.gp xs)) o2)) (mp (fun k => Nat.mul (Nat.mul 4224 F.m) k) (io F.L 0)) (Int.ofNat 0) := by
  unfold famN; simp only [frML_eq, frL_eq, frB_eq, frc_eq, frH_eq]; rfl

lemma okl_lst : ∀ (J : ℕ) (M : ℕ → MD), okl (lst J M) = true → ∀ j < J, (M j).ok = true ∧ (M j).B ≤ 2 ^ 62 ∧ (M j).d ≤ 2 ^ 62
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | J + 1, M, h, j, hj => by
    rw [lst_succ] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 (show and (and (M 0).ok (and (Nat.ble (M 0).B (Nat.pow 2 62)) (Nat.ble (M 0).d (Nat.pow 2 62)))) (okl (lst J fun i => M (i + 1))) = true from h)
    rcases j with _ | j
    · obtain ⟨h3, h4⟩ := (Bool.and_eq_true_iff).1 h1
      obtain ⟨h5, h6⟩ := (Bool.and_eq_true_iff).1 h4
      exact ⟨h3, Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6⟩
    · exact okl_lst J _ h2 j (by omega)
lemma s0l_lst : ∀ (J : ℕ) (M : ℕ → MD), s0l (lst J M) = ∑ j ∈ range J, ((M j).B + (M j).d)
  | 0, _ => rfl
  | J + 1, M => by
    rw [lst_succ, Finset.sum_range_succ', ← s0l_lst J, add_comm]; rfl

lemma geomZ {z : ℕ} (hz : 0 < z) (L : ℕ) : (2 ^ (z * L) - 1) / (2 ^ z - 1) = ∑ k ∈ range L, (2 ^ z) ^ k := by
  rw [Nat.geomSum_eq (by calc 2 = 2 ^ 1 := rfl
                           _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz) L, ← pow_mul]

lemma hoS_lt {BR : ℕ} : ∀ (ys : List ℕ) (q B d : ℕ) (o : Bool), q + ys.length ≤ 1000 → B < 2 ^ 175 → (hoS BR ys q B d o).2.2 = true → (hoS BR ys q B d o).1 < 2 ^ 175
  | [], _, _, _, _, _, h, _ => h
  | y :: ys, q, B, d, o, hq, h, ok => by
    have h1 := hoS_ok ys _ _ _ _ ok
    obtain ⟨-, h3⟩ := (Bool.and_eq_true_iff).1 h1
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true_iff).1 h3
    have h4 := Nat.le_of_ble_eq_true h4; have h5 := Nat.le_of_ble_eq_true h5
    simp only [List.length_cons] at hq
    refine hoS_lt ys (q + 1) _ _ _ (by omega) ?_ ok
    have e1 : B * BR / 2 ^ 60 ≤ 2 ^ 115 := Nat.div_le_of_le_mul (by rw [← pow_add]; omega)
    have e2 : y % 2 ^ 2000 / 2 ^ 44 ≤ 2 ^ 131 := Nat.div_le_of_le_mul (by rw [← pow_add]; omega)
    have e3 : 2 ^ 115 + 1001 + (2 ^ 131 + 14) < 2 ^ 175 := by norm_num
    omega

/-- shifted values -/
lemma X_val {J BS H : ℕ} {cp cn Es : ℕ → ℕ} {E : ℕ → ℤ} (h : ∀ j < J, ((Es j : ℕ) : ℤ) = E j + BS) (h0 : 0 ≤ ∑ j ∈ range J, ((cp j : ℤ) - cn j) * E j + H) :
    (((BS * ∑ j ∈ range J, cn j + H + ∑ j ∈ range J, cp j * Es j) - (BS * ∑ j ∈ range J, cp j + ∑ j ∈ range J, cn j * Es j) : ℕ) : ℤ) = ∑ j ∈ range J, ((cp j : ℤ) - cn j) * E j + H := by
  have e : ((BS * ∑ j ∈ range J, cn j + H + ∑ j ∈ range J, cp j * Es j : ℕ) : ℤ) - ((BS * ∑ j ∈ range J, cp j + ∑ j ∈ range J, cn j * Es j : ℕ) : ℤ) = ∑ j ∈ range J, ((cp j : ℤ) - cn j) * E j + H := by
    push_cast
    have : ∑ j ∈ range J, ((cp j : ℤ) - cn j) * E j = ∑ j ∈ range J, (cp j : ℤ) * Es j - ∑ j ∈ range J, (cn j : ℤ) * Es j - BS * ∑ j ∈ range J, (cp j : ℤ) + BS * ∑ j ∈ range J, (cn j : ℤ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]; ring
    rw [this]; ring
  omega

/-- **a family at a cell** -/
theorem famN_ok {F : FR} {zl : List ℕ} {m L J : ℕ} {z : ℕ → ℕ} {a : ℕ → ℕ → ℕ → ℝ} (hF : F.Ok zl m L J z a) {f : ℝ → ℝ} {xs : List MD} (hl : EL MCd f xs zl) (hlen : xs.length = zl.length)
    {BS : ℕ} (hBS : BS = rep 176 (2 ^ 62) 14) {R BR : ℕ} (hR : Mo 176 2 60 f (R : ℤ) BR 3) :
    ∃ (A : ℤ) (b e : ℕ → ℕ) (o : Bool), (∀ k : ℤ → List ℕ → List ℕ → Bool → β, famN BS BR (2 ^ 4224 - 1) (toFN BS F) xs R k = k A (lst m b) (lst m e) o) ∧ (o = true → Fv 176 24 (14 + L) m 60 (fun g x => fnF L J z a (f x) g) A b e ∧ ∀ g < m, b g < 2 ^ 175) := by
  obtain ⟨g, e1, e2⟩ := hF.gp
  obtain ⟨Ap, An, c1, c2, c3, c4⟩ := hF.cf
  have m0 := hF.m0
  set M : ℕ → MD := fun j => nlm xs (ixG g j) with hM
  have sel : selG (toFN BS F).gp xs = lst J M := by
    show selG F.gp xs = _
    rw [e1]; exact selG_eq J g xs fun j hj => by rw [hlen]; exact (e2 j hj).1
  obtain ⟨o, h1, h2⟩ := hoB2L_eq (β := β) BR (2 ^ 4224 - 1) (Yn (toFN BS F) (lst J M)) m L (io m 0)
  have em : (toFN BS F).m = m := hF.em
  have eL : (toFN BS F).L = L := hF.eL
  have eMT : (toFN BS F).MT = 2 ^ (4224 * m) - 1 := by rw [← hF.em]; rfl
  have ehT : (toFN BS F).hT = 2 ^ (4224 * m - 1) := by rw [← hF.em]; rfl
  rw [io_eq m 0] at h1 h2
  have im : ∀ G : ℕ → ℕ, (lst m fun i => 0 + i).map G = lst m G := fun G => by
    unfold lst; rw [List.map_map]; exact List.map_congr_left fun i _ => by simp
  have esh : (mp (fun k => Nat.mul (Nat.mul 4224 m) k) (io L 0)).map (fun s => sn (Nat.land (Nat.shiftRight (Xn BS (toFN BS F) (lst J M)) s) (2 ^ (4224 * m) - 1)) (2 ^ (4224 * m - 1))) =
      lst L fun k => sn (Nat.land (Nat.shiftRight (Xn BS (toFN BS F) (lst J M)) (4224 * m * k)) (2 ^ (4224 * m) - 1)) (2 ^ (4224 * m - 1)) := by
    rw [io_eq, mp_eq]; unfold lst; rw [List.map_map]
    exact List.map_congr_left fun i _ => by simp only [Function.comp, Nat.zero_add]; rfl
  refine ⟨_, _, _, _, fun k => by rw [famN_eq, sel, em, eL, eMT, ehT, io_eq m 0, h1, hoN_eq, im, im, esh], fun ho => ?_⟩
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 ho
  have ok1 := okl_lst J M o1
  have ok2 := h2 o2
  -- exponentials
  have hE : ∀ j < J, Mo 176 14 60 (fun x => Real.exp (-((z j : ℝ) / 128 * f x))) (M j).N (M j).B (M j).d := fun j hj => by
    have := hl (ixG g j) (ok1 j hj).1
    rw [(e2 j hj).2] at this; exact this
  have en : ∀ j < J, ((ebn BS (M j) : ℕ) : ℤ) = (M j).N + BS := fun j hj => shiftN (by rw [hBS]; exact shift_nn (hE j hj) (ok1 j hj).2.1)
  -- all sums at once
  have AB : ∀ f j, (((Ap f j : ℤ) - An f j)).natAbs ≤ Ap f j + An f j := fun f j => by omega
  have sv := sumv (w := 176) (D := 24) (n := m * L) (sA := 44) (e := fun j x => Real.exp (-((z j : ℝ) / 128 * f x))) (E := fun j => (M j).N) (Be := fun j => (M j).B) (de := fun j => (M j).d) (by norm_num) J hE
    (a := fun f j => a (f / m) (f % m) j) (A := fun f j => (Ap f j : ℤ) - An f j) fun f hf j hj => by have := c3 f hf j hj; push_cast; exact this
  set bS : ℕ → ℕ := fun f => ∑ j ∈ range J, (Ap f j + An f j) * (M j).B with hbS
  set dS : ℕ → ℕ := fun f => ∑ j ∈ range J, (Ap f j + An f j) * (M j).d + ∑ j ∈ range J, ((M j).B + (M j).d) with hdS
  have sv' := sv.mono (B' := bS) (δ' := dS) (fun f _ => Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (AB f j)) (fun f _ => by
    rw [hdS]; simp only [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => Nat.add_le_add_right (Nat.mul_le_mul_right _ (AB f j)) _)
  have small : ∀ f < m * L, ∀ u : ℕ → ℕ, (∀ j < J, u j ≤ 2 ^ 62) → ∑ j ∈ range J, (Ap f j + An f j) * u j ≤ 2 ^ 1072 := fun f hf u hu => by
    calc _ ≤ ∑ j ∈ range J, 2 ^ 1000 * 2 ^ 62 := Finset.sum_le_sum fun j hj => Nat.mul_le_mul (c4 f hf j (Finset.mem_range.1 hj)).le (hu j (Finset.mem_range.1 hj))
      _ = J * 2 ^ 1062 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add]
      _ ≤ 2 ^ 10 * 2 ^ 1062 := Nat.mul_le_mul_right _ (hF.J1.trans (by norm_num))
      _ = 2 ^ 1072 := by rw [← pow_add]
  have b1 : ∀ f < m * L, bS f ≤ 2 ^ 1072 := fun f hf => small f hf _ fun j hj => (ok1 j hj).2.1
  have b2 : ∀ f < m * L, dS f ≤ 2 ^ 1073 := fun f hf => by
    have h1 := small f hf _ fun j hj => (ok1 j hj).2.2
    have h2 : ∑ j ∈ range J, ((M j).B + (M j).d) ≤ 2 ^ 73 := by
      have e : 2 ^ 63 = 2 ^ 62 + 2 ^ 62 := by norm_num
      have h0 : ∀ j ∈ range J, (M j).B + (M j).d ≤ 2 ^ 63 := fun j hj => by have := ok1 j (Finset.mem_range.1 hj); omega
      calc _ ≤ ∑ j ∈ range J, 2 ^ 63 := Finset.sum_le_sum h0
        _ = J * 2 ^ 63 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ 2 ^ 10 * 2 ^ 63 := Nat.mul_le_mul_right _ (hF.J1.trans (by norm_num))
        _ = 2 ^ 73 := by rw [← pow_add]
    have h3 : 2 ^ 73 ≤ 2 ^ 1072 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h4 : 2 ^ 1073 = 2 ^ 1072 + 2 ^ 1072 := by rw [← two_mul, ← pow_succ']
    rw [hdS]; show _ + _ ≤ _; omega
  obtain ⟨W, w1, w2, w3⟩ := sv'.block (b := 1073) (by norm_num) (by norm_num) (fun f hf => (b1 f hf).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (by norm_num) m0 (by norm_num)
  rw [show 176 * 24 * m = 4224 * m by ring] at w1 w2
  have zpos : 0 < 4224 * m := by omega
  -- the packed value
  have eX : ((Xn BS (toFN BS F) (lst J M) : ℕ) : ℤ) = ∑ k ∈ range L, W k * (2 ^ (4224 * m)) ^ k + 2 ^ (4224 * m - 1) * ∑ k ∈ range L, (2 ^ (4224 * m)) ^ k := by
    have q1 : Xn BS (toFN BS F) (lst J M) = (BS * ∑ j ∈ range J, (∑ f ∈ range (m * L), An f j * (2 ^ 4224) ^ f) + 2 ^ (4224 * m - 1) * ∑ k ∈ range L, (2 ^ (4224 * m)) ^ k + ∑ j ∈ range J, (∑ f ∈ range (m * L), Ap f j * (2 ^ 4224) ^ f) * ebn BS (M j)) -
        (BS * ∑ j ∈ range J, (∑ f ∈ range (m * L), Ap f j * (2 ^ 4224) ^ f) + ∑ j ∈ range J, (∑ f ∈ range (m * L), An f j * (2 ^ 4224) ^ f) * ebn BS (M j)) := by
      unfold Xn toFN
      show Nat.sub (Nat.add (Nat.add (Nat.mul BS (sN F.cn)) (Nat.mul (Nat.pow 2 (4224 * F.m - 1)) (Nat.div (Nat.sub (Nat.pow 2 (4224 * F.m * F.L)) 1) (Nat.sub (Nat.pow 2 (4224 * F.m)) 1)))) (dtN F.cp (mp (ebn BS) (lst J M))))
        (Nat.add (Nat.mul BS (sN F.cp)) (dtN F.cn (mp (ebn BS) (lst J M)))) = _
      rw [mp_eq, c1, c2, dtN_eq, dtN_eq, sN_eq, sN_eq, hF.em, hF.eL, ← geomZ zpos L]; rfl
    have q2 : (∑ j ∈ range J, (((∑ f ∈ range (m * L), Ap f j * (2 ^ 4224) ^ f : ℕ) : ℤ) - ((∑ f ∈ range (m * L), An f j * (2 ^ 4224) ^ f : ℕ) : ℤ)) * (M j).N) = ∑ k ∈ range L, W k * (2 ^ (4224 * m)) ^ k := by
      rw [← w1]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [q1, X_val en ?_, q2]
    · push_cast; rfl
    · rw [q2]; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun k hk => by
        rw [← add_mul]; exact mul_nonneg (by have := abs_lt.1 (w2 k (Finset.mem_range.1 hk)); linarith) (by positivity)
  have eW : ∀ k < L, sn (Nat.land (Nat.shiftRight (Xn BS (toFN BS F) (lst J M)) (4224 * m * k)) (2 ^ (4224 * m) - 1)) (2 ^ (4224 * m - 1)) = W k := fun k hk => block_get zpos w2 eX hk
  -- the packed bounds
  have eY : Yn (toFN BS F) (lst J M) = dv 4224 (fun f => bS f + 2 ^ 2000 * dS f) (m * L) := by
    have q1 : Yn (toFN BS F) (lst J M) = ∑ j ∈ range J, ((∑ f ∈ range (m * L), Ap f j * (2 ^ 4224) ^ f) + ∑ f ∈ range (m * L), An f j * (2 ^ 4224) ^ f) * ((M j).B + (M j).d * 2 ^ 2000) +
        (∑ j ∈ range J, ((M j).B + (M j).d)) * 2 ^ 2000 * ∑ f ∈ range (m * L), (2 ^ 4224) ^ f := by
      unfold Yn toFN
      show Nat.add (dtN (zp Nat.add F.cp F.cn) (mp (fun m : MD => Nat.add m.B (Nat.shiftLeft m.d 2000)) (lst J M))) (Nat.mul (Nat.shiftLeft (s0l (lst J M)) 2000) (Nat.div (Nat.sub (Nat.pow 2 (4224 * (F.m * F.L))) 1) (Nat.sub (Nat.pow 2 4224) 1))) = _
      rw [mp_eq, c1, c2, zp_eq, dtN_eq, s0l_lst, hF.em, hF.eL, ← geomZ (show 0 < 4224 by norm_num) (m * L)]
      have sl : ∀ a, Nat.shiftLeft a 2000 = a * 2 ^ 2000 := fun a => Nat.shiftLeft_eq a 2000
      simp only [sl, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq]
      have dv' : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
      simp only [dv']
    rw [q1, dv_sum]
    have r1 : ∀ j ∈ range J, ((∑ f ∈ range (m * L), Ap f j * (2 ^ 4224) ^ f) + ∑ f ∈ range (m * L), An f j * (2 ^ 4224) ^ f) * ((M j).B + (M j).d * 2 ^ 2000) = ∑ f ∈ range (m * L), (Ap f j + An f j) * ((M j).B + (M j).d * 2 ^ 2000) * (2 ^ 4224) ^ f := fun j _ => by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
    rw [Finset.sum_congr rfl r1, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_mul, ← add_mul]; refine congrArg (· * (2 ^ 4224) ^ f) ?_
    rw [hbS, hdS]
    show _ = ∑ j ∈ range J, (Ap f j + An f j) * (M j).B + 2 ^ 2000 * (∑ j ∈ range J, (Ap f j + An f j) * (M j).d + ∑ j ∈ range J, ((M j).B + (M j).d))
    rw [mul_add, Finset.mul_sum (s := range J) (f := fun j => (Ap f j + An f j) * (M j).d), ← add_assoc, ← Finset.sum_add_distrib]
    exact congrArg₂ _ (Finset.sum_congr rfl fun j _ => by ring) (mul_comm _ _)
  have p1 : (2 : ℕ) ^ 1072 < 2 ^ 2000 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have p2 : (2 : ℕ) ^ 2000 * 2 ^ 1073 + 2 ^ 2000 < 2 ^ 4224 := by
    have e : (2 : ℕ) ^ 2000 * 2 ^ 1073 = 2 ^ 3073 := by rw [← pow_add]
    have e1 : (2 : ℕ) ^ 2000 ≤ 2 ^ 3073 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have e2 : (2 : ℕ) ^ 3074 < 2 ^ 4224 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    have e3 : (2 : ℕ) ^ 3074 = 2 ^ 3073 + 2 ^ 3073 := by rw [← two_mul, ← pow_succ']
    rw [e]; omega
  have eD : ∀ f < m * L, Nat.land (Nat.shiftRight (Yn (toFN BS F) (lst J M)) (4224 * f)) (2 ^ 4224 - 1) = bS f + 2 ^ 2000 * dS f := fun f hf => by
    show (Yn (toFN BS F) (lst J M)) >>> (4224 * f) &&& (2 ^ 4224 - 1) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, eY]
    refine dig_dv (m * L) _ (fun f hf => ?_) f hf
    have h1 := b1 f hf; have h2 := Nat.mul_le_mul_left (2 ^ 2000) (b2 f hf)
    omega
  have mk : ∀ k < L, ∀ g < m, m * k + g < m * L := fun k hk g hg => by nlinarith [Nat.mul_le_mul_left m (Nat.succ_le_of_lt hk)]
  have fin := hoV m0 hR L a (fun k => sn (Nat.land (Nat.shiftRight (Xn BS (toFN BS F) (lst J M)) (4224 * m * k)) (2 ^ (4224 * m) - 1)) (2 ^ (4224 * m - 1)))
    (fun k g => Nat.land (Nat.shiftRight (Yn (toFN BS F) (lst J M)) (4224 * (m * k + g))) (2 ^ 4224 - 1)) (e := fun j x => Real.exp (-((z j : ℝ) / 128 * f x))) (J := J) (fun k hk => by
      rw [eW k hk]
      refine ((w3 k hk).mono (fun g hg => ?_) fun g hg => ?_).congr fun g hg x _ => ?_
      · show bS (m * k + g) ≤ _ % _
        rw [eD _ (mk k hk g hg), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((b1 _ (mk k hk g hg)).trans_lt p1)]
      · show dS (m * k + g) ≤ _ / _
        rw [eD _ (mk k hk g hg), Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ((b1 _ (mk k hk g hg)).trans_lt p1), Nat.zero_add]
      · show ∑ j ∈ range J, a ((m * k + g) / m) ((m * k + g) % m) j * _ = _
        rw [Nat.mul_add_div m0, Nat.div_eq_of_lt hg, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hg])
    14 le_rfl (by have := hF.L10; omega) (fun _ _ => 0) 0 (fun _ => 0) (fun _ => 0) (fun _ => true) (Fv.zero _ _ _ _) fun g hg => ok2 g (by
      unfold lst; exact List.mem_map.2 ⟨g, List.mem_range.2 hg, by simp⟩)
  refine ⟨?_, fun g hg => hoS_lt _ _ _ _ _ (by unfold lst; simp; have := hF.L10; omega) (by positivity) (ok2 g (by
    unfold lst; exact List.mem_map.2 ⟨g, List.mem_range.2 hg, by simp⟩))⟩
  refine fin.congr fun g _ x _ => ?_
  rw [hr_eq]; unfold fnF; simp only [zero_mul, zero_add]
end
end PU
#print axioms PU.hoS_lt
#print axioms PU.X_val
#print axioms PU.famN_ok
