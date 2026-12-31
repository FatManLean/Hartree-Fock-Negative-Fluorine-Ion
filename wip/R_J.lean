import R_I
open Finset

/-! ### a kernel step proves the inequality on its cell -/
namespace PU
open PK
noncomputable section
universe w
variable {δ : Type w}

lemma famN_ex (BS BR MK : ℕ) (F : FN) (xs : List MD) (R : ℕ) : ∃ (a : ℤ) (b e : List ℕ) (o : Bool), ∀ k : ℤ → List ℕ → List ℕ → Bool → δ, famN BS BR MK F xs R k = k a b e o := by
  obtain ⟨o, h, _⟩ := hoB2L_eq (β := δ) BR MK (Yn F (selG F.gp xs)) F.m F.L (io F.m 0)
  exact ⟨_, _, _, _, fun k => by rw [famN_eq, h, hoN_eq]⟩
/-- the data of a cell exist for every input -/
lemma datN_ex (O : ON) (C : CI) (MK nK b0 nb : ℕ) : ∃ (ph gl : List MD) (o : Bool), ∀ k : List MD → List MD → Bool → δ, datN O C MK nK b0 nb k = k ph gl o := by
  unfold datN
  simp only [frM_eq, frc_eq, ex0F_eq, exSF_eq, tlMF_eq, phMF_eq, frML_eq, frI_eq]
  obtain ⟨A, ba, ea, oa, ha⟩ := famN_ex (δ := δ) O.BS (Nat.add C.p (Nat.div C.p C.h)) MK O.FA (exS MCd O.st (ex0 MCd (RM C.p C.h))) (tn (RM C.p C.h).N)
  obtain ⟨B, bb, eb, ob, hb⟩ := famN_ex (δ := δ) O.BS (Nat.add C.p (Nat.div C.p C.h)) MK O.FB (exS MCd O.st (ex0 MCd (RM C.p C.h))) (tn (RM C.p C.h).N)
  obtain ⟨Cc, bc, ec, oc, hc⟩ := famN_ex (δ := δ) O.BS (Nat.add C.p (Nat.div C.p C.h)) MK O.FC (exS MCd O.st (ex0 MCd (RM C.p C.h))) (tn (RM C.p C.h).N)
  obtain ⟨Dd, bd, ed, od, hd⟩ := famN_ex (δ := δ) O.BS (Nat.add C.p (Nat.div C.p C.h)) MK O.FD (exS MCd O.st (ex0 MCd (RM C.p C.h))) (tn (RM C.p C.h).N)
  simp only [ha, hb, hc, hd, wMN_eq]
  rcases nb with _ | nb
  · exact ⟨_, _, _, fun k => rfl⟩
  · exact ⟨_, _, _, fun k => rfl⟩

lemma allB_lst (f : MD → Bool) : ∀ (n : ℕ) (a : ℕ → MD), allB f (lst n a) = true → ∀ i < n, f (a i) = true
  | 0, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, a, h, i, hi => by
    rw [lst_succ] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true_iff).1 (show and (f (a 0)) (allB f (lst n fun i => a (i + 1))) = true from h)
    rcases i with _ | i
    · exact h1
    · exact allB_lst f n _ h2 i (by omega)
lemma bnd3_is {BT B0 nK nb : ℕ} {ph : ℕ → MD} (h : bnd3 BT B0 nK (lst (6 + nK + nb) ph) = true) : ∀ t < 6 + nK + nb, (ph t).ok = true ∧ (ph t).B ≤ if t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 + nK ≤ t then B0 else BT := by
  unfold bnd3 at h
  rw [tk_lst (by omega), dp_lst (by omega), dp_lst (by omega), tk_lst (by omega), tk_lst (by omega), dp_lst (by omega)] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have g : ∀ {X : ℕ} {a : MD}, (a.ok && Nat.ble a.B X) = true → a.ok = true ∧ a.B ≤ X := fun h => by
    obtain ⟨x, y⟩ := (Bool.and_eq_true_iff).1 h
    exact ⟨x, Nat.le_of_ble_eq_true y⟩
  intro t ht
  by_cases c1 : t < 3
  · rw [if_neg (by omega)]; exact g (allB_lst _ _ _ h1 t c1)
  · by_cases c2 : t < 6
    · rw [if_pos (by omega)]
      have := g (allB_lst _ _ _ h2 (t - 3) (by omega)); rwa [show 3 + (t - 3) = t by omega] at this
    · by_cases c3 : t < 6 + nK
      · rw [if_neg (by omega)]
        have := g (allB_lst _ _ _ h3 (t - 6) (by omega)); rwa [show 6 + (t - 6) = t by omega] at this
      · rw [if_pos (by omega)]
        have := g (allB_lst _ _ _ h4 (t - (6 + nK)) (by omega)); rwa [show 6 + (nK + (t - (6 + nK))) = t by omega] at this

lemma lenN_lst {α : Type} : ∀ (n : ℕ) (f : ℕ → α), lenN (lst n f) = n
  | 0, _ => rfl
  | n + 1, f => by rw [lst_succ]; exact congrArg Nat.succ (lenN_lst n _)
lemma rowL_eq (BI N S : ℕ) (R : ℕ → RW) (bl : List ℕ) (ph : ℕ → MD) (k : List ℕ → δ) :
    rowL BI (lst N R) bl (lst S ph) k = k (lst N fun i => rowF BI (lst S fun t => tn (ia (ph t).N (Int.ofNat BI))) (R i) (nlt bl i)) := by
  unfold rowL
  simp only [frL_eq, mp_lstM, lenN_lst, io_eq, zp_eq, Nat.zero_add]

/-- valid constants of a sector -/
structure SP.Okc (P : SP) (na : ℕ) (a : ℕ → ℕ) : Prop where
  A : P.A = lst na fun i => ((a i : ℕ) : ℤ)
  S : SecC P.m P.L P.n P.N P.AB P.BI P.RL 2 P.CM P.km (cmS P.m P.L P.nc P.n P.s (αS a na P.s P.m))
  f : FitQ (cuS P.N P.n P.AB P.H) (qS P.m) P.KA P.KG P.KT 2048 23 14 26
  KA : P.KA < 2 ^ 110
  B0 : P.B0 ≤ 2 ^ 111
  KG : P.KG ≤ 2 ^ P.bg
  q0 : P.q0 ≤ P.n
  al : ∀ a < qS P.m, alS P.m a < P.q0
  cg : P.cg = rep 112 (2 ^ P.bg) 15
  C2 : P.C2 = ∑ j ∈ range P.q0, P.cg * (2 ^ (112 * 27)) ^ j
  nc : P.nc = P.L + 1 - P.m
  N51 : P.N ≤ 51
  l4 : 4 ≤ P.L
  hna : P.nc + (2 * P.L + 1) ≤ na
  hk : ∀ i < P.nc, tbk (tbR P.s P.nc (2 * P.L + 1) (lst na fun i => ((a i : ℕ) : ℤ)) i) = true

lemma qS_pos (m : ℕ) : 0 < qS m := by unfold qS qaS nbS b0S; split_ifs <;> omega
lemma b0S_nbS (m : ℕ) : b0S m + nbS m ≤ 14 := by unfold nbS b0S; split_ifs <;> omega
lemma jbF_lt {m L nc n i : ℕ} {AB BI s : ℕ} {A : List ℤ} {v : Bool} (hnc : nc = L + 1 - m) (l3 : 4 ≤ L) : (RLf m L nc n AB BI s A v i).jb < S0 L := by
  unfold RLf
  split_ifs with h1 h2 h3
  · show jbF m L nc v i < _; unfold jbF S0; rw [if_pos h1]; split_ifs <;> omega
  · show 6 < _; unfold S0; omega
  · show 6 < _; unfold S0; omega
  · show 6 < _; unfold S0; omega

/-- **soundness of a kernel step** -/
theorem stepN_sound {O : OR0} {R : OR} (hO : O.Ok R) {P : SP} {na : ℕ} {a : ℕ → ℕ} (hP : P.Okc na a) {G : GC} {K Y : ℕ} {D : CN} {S : List ℕ} {k : List ℕ → Bool} (ck : stepN (toON O) P G (toKN P) K Y D S k = true)
    {y ρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) (hp : |2 ^ 60 * ρ - D.C.p| ≤ 1) (ht : |2 ^ 44 * (ρ / y) - D.C.t| ≤ 1) (s1 : D.C.inn = true → ρ ≤ y) (s2 : D.C.inn = false → y ≤ ρ * (1 - 1 / D.C.h)) :
    ∃ V : List ℕ, k V = true ∧ 2 ≤ D.C.h ∧
      (∃ m5, MCu.Is (D.C.fL R P.m P.L ρ (ρ / y) 5) m5 ∧ (D.near = true → nearB P.L Y D.C m5 D.pd = true) ∧ (D.near = false → D.C.yh = Y ∧ penB P.m P.L K Y D.C m5 D.bl D.pd = true)) ∧
      ∀ {W R1 R2 q2 : ℝ → ℝ} {bp : ℝ → ℕ → ℝ}, (∀ r, 0 < r → R.A r 0 = r ^ 2 * (√(4 * Real.pi) * R1 r)) → (∀ r, 0 < r → R.A r 1 = r ^ 2 * (√(4 * Real.pi) * R2 r)) →
        (∀ r, 0 < r → R.B r 0 = r ^ 2 * (√(4 * Real.pi) * (q2 r / √3))) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 0, D.C.fL R P.m P.L ρ (ρ / y) 3 x ≤ (ρ * (1 + x / D.C.h)) ^ 2 * W (ρ * (1 + x / D.C.h))) →
        (∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ i < P.L + 1 - P.m, (ρ * (1 + x / D.C.h)) ^ 2 * bp (ρ * (1 + x / D.C.h)) (P.m + i) ≤ nlt D.bl i / 2 ^ 34 * D.C.fL R P.m P.L ρ (ρ / y) (P.RL D.C.inn i).jb x) →
        ∀ {κ : ℝ → Fin P.n → ℝ}, (∀ r i, 1 / κ r i = KlS P.m P.L i / 2 ^ 10) →
        ∃ d : ℕ → ℕ → ℕ, (∀ a < 13, ∀ j < P.N * P.N, d a j < 2 ^ 41) ∧ lenN V = P.N ∧ (∀ r < P.N, nlt V r = dv (cuS P.N P.n P.AB D.C.h).u (vb (cuS P.N P.n P.AB D.C.h) d r) P.N) ∧
          (∀ i < P.N, ∀ j < P.N, ∀ r, sR (cuS P.N P.n P.AB D.C.h) d ρ i j r = sR (cuS P.N P.n P.AB D.C.h) d ρ j i r) ∧
          ∀ r ∈ Set.Icc (ρ * (1 - 1 / D.C.h)) ρ, ∀ z, 0 ≤ HU.Xq r (HU.Ab (fun r (i j : Fin P.n) => HR.Mx P.m P.L r 1 (W r) (R1 r) (R2 r) (q2 r) (D.C.yh / 2 ^ 43 / y) (HR.gp P.L r y) (bp r) (HR.eI P.m P.L (i.cast hP.S.hn)) (HR.eI P.m P.L (j.cast hP.S.hn)))
              (NS P.m P.L (qaS P.m) (fun v => lbS (b0S P.m + v)) (srS R P.m) (k := qS P.m)) r)
            (fun i j => sR (cuS P.N P.n P.AB D.C.h) d ρ (ix P.n i) (ix P.n j) r) (fun i j => dRr (cuS P.N P.n P.AB D.C.h) d ρ (ix P.n i) (ix P.n j) r) (HU.Gb (FS R P.m P.n) r) HU.eb (HU.Kb κ r) z := by
  unfold stepN at ck
  have mL := hP.S.mL
  have hn : P.n = P.nc + HR.nf P.m := by rw [hP.nc]; exact hP.S.hn
  have hN : P.N = P.n + (qaS P.m + nbS P.m) := hP.S.hN
  have qp := qS_pos P.m
  have n0 : 0 < P.n := by rw [hn, hP.nc]; omega
  -- conditions that do not depend on the data
  obtain ⟨h2, hH, n1, n2, n3, hBR⟩ : 2 ≤ D.C.h ∧ D.C.h ≤ P.H ∧ lenN D.C.ri ≤ 24 ∧ lenN D.C.ti ≤ 14 ∧ lenN D.C.ep ≤ 24 ∧ D.C.p + D.C.p / D.C.h ≤ O.BR := by
    obtain ⟨ph, gl, o, h⟩ := datN_ex (δ := Bool) (toON O) D.C (toKN P).MK (toKN P).nK (toKN P).b0 (toKN P).nb
    rw [h] at ck
    obtain ⟨c, _⟩ := (Bool.and_eq_true_iff).1 ck
    simp only [Bool.and_eq_true] at c
    obtain ⟨_, c1, _, _, c2, c3, c4, c5, c6, _⟩ := c
    exact ⟨Nat.le_of_ble_eq_true c2, Nat.le_of_ble_eq_true c3, Nat.le_of_ble_eq_true c4, Nat.le_of_ble_eq_true c5, Nat.le_of_ble_eq_true c6, Nat.le_of_ble_eq_true c1⟩
  obtain ⟨pv, g, o, hd, ho⟩ := datN_ok (β := Bool) hO (C := D.C) (nK := 2 * P.L + 1) (b0 := b0S P.m) (nb := nbS P.m) (b0S_nbS _) (by omega) n1 n2 n3 (list_lstz D.C.ri) (list_lstz D.C.ti) (list_lstz D.C.ep) hρ (div_pos hρ hy) hp ht hBR
  have ck : _ = true := (hd _).symm.trans ck
  obtain ⟨c, ck⟩ := (Bool.and_eq_true_iff).1 ck
  obtain ⟨ckp, ck⟩ := (Bool.and_eq_true_iff).1 ck
  simp only [Bool.and_eq_true] at c
  obtain ⟨c0, c1, c2, c3, _, _, _, _, _, c4, c5, c6, c7, c8⟩ := c
  obtain ⟨D1, D2⟩ := ho c0
  have b3 := bnd3_is c2
  have bg := allB_lst _ _ _ c3
  -- rows of the side
  have hinn : (Bool.rec (motive := fun _ => (List RW → List (List ℕ) → Bool) → Bool) (fun k' => k' (toKN P).RF (toKN P).EF) (fun k' => k' (toKN P).RT (toKN P).ET) D.C.inn) = fun k' => k' (lst P.N (P.RL D.C.inn)) (lst P.N fun i => rtl (2 ^ 3024 - 1) (2 * P.L + 1) (P.RL D.C.inn i)) := by
    cases D.C.inn <;> rfl
  have ck : ((Bool.rec (motive := fun _ => (List RW → List (List ℕ) → Bool) → Bool) (fun k' => k' (toKN P).RF (toKN P).EF) (fun k' => k' (toKN P).RT (toKN P).ET) D.C.inn) fun Rl RE =>
    rowL P.BI Rl D.bl (lst (6 + (2 * P.L + 1) + nbS P.m) pv) fun As =>
    frL (lstK (toKN P).q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a (lst 9 g)).N) (Int.ofNat P.C2))) fun Gb =>
    frLL (lstK P.N fun i => if i < P.q0 then lstK (toKN P).q (fun a => tn (ia (if alS P.m a = i then (giS P.m a (lst 9 g)).N else 0) (Int.ofNat P.cg))) else []) fun Gq =>
    frL (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) fun mg =>
    gnF G D.C.h (toKN P).Kl As Gb Gq mg S P.C2 P.cg fun V =>
    and (Nat.beq (lenN V) P.N) (and (budF P.m P.N P.n P.nc P.q0 (toKN P).nK (toKN P).nC (qaS P.m) (toKN P).HN (toKN P).oH (dp P.n V) RE Rl D.bl D.er (lst (6 + (2 * P.L + 1) + nbS P.m) pv) (lst 9 g))
      (and (ucvF (toKN P).K D.C.h P.N P.n P.C2 P.cg (toKN P).q (toKN P).Kl V Gb Gq As D.er) (k V)))) = true := by
    cases hi : D.C.inn <;> (rw [hi] at ck; exact ck)
  rw [hinn] at ck
  dsimp only at ck
  rw [rowL_eq] at ck
  simp only [frL_eq, frLL_eq] at ck
  obtain ⟨V, hV⟩ := gnF_ex (δ := Bool) G D.C.h (toKN P).Kl (lst P.N fun i => rowF P.BI (lst (6 + (2 * P.L + 1) + nbS P.m) fun t => tn (ia (pv t).N (Int.ofNat P.BI))) (P.RL D.C.inn i) (nlt D.bl i))
    (lstK (toKN P).q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a (lst 9 g)).N) (Int.ofNat P.C2)))
    (lstK P.N fun i => if i < P.q0 then lstK (toKN P).q (fun a => tn (ia (if alS P.m a = i then (giS P.m a (lst 9 g)).N else 0) (Int.ofNat P.cg))) else [])
    (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) S P.C2 P.cg
  rw [hV] at ck
  obtain ⟨k1, ck⟩ := (Bool.and_eq_true_iff).1 ck
  obtain ⟨k2, ck⟩ := (Bool.and_eq_true_iff).1 ck
  obtain ⟨k3, k4⟩ := (Bool.and_eq_true_iff).1 ck
  have lV := Nat.eq_of_beq_eq_true k1
  have lE := Nat.eq_of_beq_eq_true c8
  have eV : V = lst P.N (nlt V) := by conv_lhs => rw [list_lst V, lV]
  have eE : D.er = lst P.N (nlt D.er) := by conv_lhs => rw [list_lst D.er, lE]
  refine ⟨V, k4, h2, ?_, ?_⟩
  · have m5 : nlm (lst (6 + (2 * P.L + 1) + nbS P.m) pv) 5 = pv 5 := by rw [nlm_lst, if_pos (by omega)]
    rw [m5] at ckp
    refine ⟨pv 5, D1 5 (by omega), fun h => ?_, fun h => ?_⟩
    · rw [h] at ckp; exact ckp
    · rw [h] at ckp
      obtain ⟨x, z⟩ := (Bool.and_eq_true_iff).1 (show (Nat.beq D.C.yh Y && penB P.m P.L K Y D.C (pv 5) D.bl D.pd) = true from ckp)
      exact ⟨Nat.eq_of_beq_eq_true x, z⟩
  · intro W R1 R2 q2 bp hR1 hR2 hq2 hW hbp κ hκ
    have eR : P.RL = RLf P.m P.L P.nc P.n P.AB P.BI P.s (lst na fun i => ((a i : ℕ) : ℤ)) := by unfold SP.RL; rw [hP.A]
    have lb := Nat.le_of_ble_eq_true c5
    have hu : ucv (cuS P.N P.n P.AB D.C.h) P.C2 P.cg (qS P.m) (lst P.n (KlS P.m P.L)) (lst P.N (nlt V)) (lst (qS P.m) fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS P.m a)))) (giS P.m a (lst 9 g)).N) (Int.ofNat P.C2)))
        (lst P.N fun i => if i < P.q0 then lst (qS P.m) (fun a => tn (ia (if alS P.m a = i then (giS P.m a (lst 9 g)).N else 0) (Int.ofNat P.cg))) else [])
        (lst P.N fun i => rowF P.BI (lst (S0 P.L + nbS P.m) fun t => tn (ia (pv t).N (Int.ofNat P.BI))) (P.RL D.C.inn i) (nlt D.bl i)) (lst P.N (nlt D.er)) = true := by
      rw [← ucvF_eq n0 (by omega) hP.N51 qp (by have := hP.N51; have : qS P.m = qaS P.m + nbS P.m := rfl; omega), ← eV, ← eE]
      simp only [lstK_eq] at k3
      exact k3
    have hb : ∀ i < P.L + 1 - P.m, nlt D.bl i ≤ D.bm := fun i hi => by
      by_cases h : i < lenN D.bl
      · exact Nat.le_of_ble_eq_true (allN_is D.bl c6 i h)
      · rw [nlt_out D.bl i (by omega)]; exact Nat.zero_le _
    have b0 : ∀ i, P.L + 1 - P.m ≤ i → nlt D.bl i = 0 := fun i hi => nlt_out D.bl i (by rw [← hP.nc] at hi; omega)
    have bd : ∀ d : ℕ → ℕ → ℕ, (∀ a < 13, ∀ j < P.N * P.N, d a j < 2 ^ 41) → (∀ r < P.N, nlt V r = dv (cuS P.N P.n P.AB D.C.h).u (vb (cuS P.N P.n P.AB D.C.h) d r) P.N) → (∀ i < P.N, ∀ j < P.N, ∀ a < 13, d a (i * P.N + j) = d a (j * P.N + i)) →
        ∀ i < P.N, ∑ j ∈ range P.N, (EA (S0 P.L + nbS P.m) (cmS P.m P.L P.nc P.n P.s (αS a na P.s P.m)) (fun t => (pv t).B) (fun t => (pv t).d) (epS P.L 2) (nlt D.bl) (fun i => (P.RL D.C.inn i).jb) i j +
          (∑ a ∈ range (qS P.m), sbd (cuS P.N P.n P.AB D.C.h) d i (P.n + a) * (if j = alS P.m a then (giS P.m a (lst 9 g)).d else 0) + ∑ a ∈ range (qS P.m), sbd (cuS P.N P.n P.AB D.C.h) d (P.n + a) j * (if i = alS P.m a then (giS P.m a (lst 9 g)).d else 0))) ≤ nlt D.er i := by
      intro d q1 q2 q3
      rw [eR] at k2 ⊢
      refine bud_ok (AB := P.AB) (AB' := P.AB) (h := D.C.h) (v := D.C.inn) hP.nc hn hN (by have := hP.N51; omega) hP.hna hP.hk hP.al hP.q0 lb (fun i _ => (jbF_lt hP.nc hP.l4).trans_le (Nat.le_add_right _ _)) (V := nlt V) ?_ d q1 q2 q3
      rw [eV, dp_lst (by omega), eE] at k2
      exact k2
    have := cell_true2 hP.S (R := R) (C := D.C) (B0 := P.B0) (BT := D.BT) (KG := P.KG) (fitq_mono hP.f (by omega) hH) hP.KA h2 (n3 := lenN D.C.ep) (ep := nlz D.C.ep) ⟨hP.B0, Nat.le_of_ble_eq_true c4⟩ hP.KG (b := nlt D.bl) (bm := D.bm) hb b0 (Nat.le_of_ble_eq_true c7)
      (V := nlt V) (er := nlt D.er) (pv := pv) (g := g) hP.q0 hP.al hP.cg hP.C2 hu bd hy hρ hp ht s1 s2 (fun t ht => D1 t ht (b3 t ht).1) (fun t ht => (b3 t ht).2) (fun a ha => ?_) hR1 hR2 hq2 hW hbp hκ
    · obtain ⟨d, d1, d2, d3, d4⟩ := this
      exact ⟨d, d1, lV, d2, d3, d4⟩
    · obtain ⟨x, z⟩ := (Bool.and_eq_true_iff).1 (bg a ha)
      obtain ⟨Q, q1, q2, q3⟩ := (D2 a ha x).ex
      exact ⟨Q, q1, q2.trans (Nat.le_of_ble_eq_true z), q3⟩
end
end PU
#print axioms PU.b0S_nbS
#print axioms PU.jbF_lt
#print axioms PU.stepN_sound
