import S_W
open Finset

/-! ### the data of a cell are models of the functions and couplings of the operator -/
namespace PU
open PK
noncomputable section
universe u
variable {β : Type u}

lemma tn_RM (p h : ℕ) : ((tn (RM p h).N : ℕ) : ℤ) = (RM p h).N := by
  unfold RM mR; rfl

lemma listM : ∀ l : List MD, l = lst l.length (nlm l)
  | [] => rfl
  | a :: l => by rw [List.length_cons, lst_succ]; exact congrArg (a :: ·) (listM l)
lemma appM_len : ∀ l l' : List MD, (appM l l').length = l.length + l'.length
  | [], l' => by show l'.length = 0 + _; omega
  | a :: l, l' => by
    have : appM (a :: l) l' = a :: appM l l' := rfl
    rw [this, List.length_cons, List.length_cons, appM_len l l']; omega
lemma lst_len {α : Type} (n : ℕ) (f : ℕ → α) : (lst n f).length = n := by unfold lst; simp

theorem datN_ok {O : OR0} {R : OR} (hO : O.Ok R) {C : CI} {nK b0 nb n1 n2 n3 : ℕ} (hb : b0 + nb ≤ 14) (hh : 0 < C.h) (hn1 : n1 ≤ 24) (hn2 : n2 ≤ 14) (hn3 : n3 ≤ 24) {ri ti ep : ℕ → ℤ} (e1 : C.ri = lst n1 ri) (e2 : C.ti = lst n2 ti) (e3 : C.ep = lst n3 ep)
    {ρ τ : ℝ} (r0 : 0 < ρ) (t0 : 0 < τ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1) (ht : |2 ^ 44 * τ - C.t| ≤ 1) (hBR : C.p + C.p / C.h ≤ O.BR) :
    ∃ (ph g : ℕ → MD) (o : Bool), (∀ k : List MD → List MD → Bool → β, datN (toON O) C (2 ^ 4224 - 1) nK b0 nb k = k (lst (6 + nK + nb) ph) (lst 9 g) o) ∧ (o = true → (∀ t < 6 + nK + nb, MCu.Is (C.fn R nK b0 n3 ep ρ τ t) (ph t)) ∧
      ∀ a < 9, MCg.Is (fun x => R.G a (ρ * (1 + x / C.h))) (g a)) := by
  have hR : Mo 176 2 60 (fun x => ρ * (1 + x / C.h)) ((tn (RM C.p C.h).N : ℕ) : ℤ) (Nat.add C.p (Nat.div C.p C.h)) 3 := by rw [tn_RM]; exact mR_is (e := 1) hh (by simpa using hp) le_rfl
  have hr : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ ρ * (1 + x / C.h) ∧ ρ * (1 + x / C.h) ≤ 32 := fun x hx => by
    have h1 : (1 : ℝ) ≤ C.h := by exact_mod_cast hh
    have b := abs_le.1 (show |x / C.h| ≤ 1 by rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < C.h), div_le_one (by linarith)]; linarith)
    refine ⟨mul_nonneg r0.le (by linarith [b.1]), ?_⟩
    have p1 : (C.p : ℝ) ≤ 15 * 2 ^ 60 := by exact_mod_cast (Nat.le_add_right _ _).trans (hBR.trans hO.BR)
    have p2 := (abs_le.1 hp).2
    have r16 : ρ ≤ 16 := by
      have h3 : (2 : ℝ) ^ 60 * ρ ≤ 2 ^ 60 * 16 := by
        have : (1 : ℝ) ≤ 2 ^ 60 := by norm_num
        linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have q : ρ * (1 + x / C.h) ≤ ρ * 2 := mul_le_mul_of_nonneg_left (by linarith [b.2]) r0.le
    linarith
  set xs := exS MCd O.st (ex0 MCd (RM C.p C.h)) with hxs
  have E : EL MCd (fun x => ρ * (1 + x / C.h)) xs (zS O.st [4, 0]) := exS_is MCd_ok O.st _ _ (ex0_is MCd_ok rfl (rad_is MCd_ok hh hp) hr)
  have len : xs.length = (zS O.st [4, 0]).length := by rw [hxs, exS_len, zS_len]; rfl
  obtain ⟨NA, ba, ea, oa, kA, FA⟩ := famN_ok (β := β) hO.A E len hO.BS hR
  obtain ⟨NB, bb, eb, ob, kB, FB⟩ := famN_ok (β := β) hO.B E len hO.BS hR
  obtain ⟨NC, bc, ec, oc, kC, FC⟩ := famN_ok (β := β) hO.C E len hO.BS hR
  obtain ⟨ND, bd, ed, od, kD, FD⟩ := famN_ok (β := β) hO.D E len hO.BS hR
  have la := hO.A.L10; have lb := hO.B.L10; have lc := hO.C.L10; have ld := hO.D.L10
  set w1 := mn MCu (fO 96 (bc 2) (ec 2) 2 (rN 176 96 16 NC)) with hw1
  set w2 := mn MCu (fO 96 (bc 3) (ec 3) 3 (rN 176 96 16 NC)) with hw2
  -- sources
  obtain ⟨sv, os, kS, FS⟩ : ∃ (sv : ℕ → MD) (os : Bool), (∀ k' : List MD → Bool → β, Nat.rec (motive := fun _ => β) (k' [] true) (fun _ _ => famN O.BS (Nat.add C.p (Nat.div C.p C.h)) (2 ^ 4224 - 1) (toFN O.BS O.FD) xs (tn (RM C.p C.h).N)
      fun a bd ed od => k' (mp (fMN w1 w2 (rN 176 336 16 a) bd ed) (io nb b0)) od) nb = k' (lst nb sv) os) ∧ (os = true → oc = true → ∀ k < nb, MCu.Is (fun x => R.sf (b0 + k) (ρ * (1 + x / C.h))) (sv k)) := by
    rcases nb with _ | nb
    · exact ⟨fun _ => ⟨Int.ofNat 0, 0, 0, false⟩, true, fun _ => rfl, fun _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
    · refine ⟨fun i => fMN w1 w2 (rN 176 336 16 ND) (lst 14 bd) (lst 14 ed) (b0 + i), od, fun k' => ?_, fun h1 h2 k hk => ?_⟩
      · show famN O.BS _ _ _ xs _ _ = _
        rw [kD, io_eq, mp_eq]
      · obtain ⟨D1, D2⟩ := FD h1
        obtain ⟨C1, C2⟩ := FC h2
        have d := mn_is MCu_ok (fOv_is D1 (by omega) D2 (T := 336) rfl (g := b0 + k) (b' := nlt (lst 14 bd) (b0 + k)) (e' := nlt (lst 14 ed) (b0 + k)) (by omega) (nlt_lst _ _ _ (by omega)) (nlt_lst _ _ _ (by omega)))
        have c1 := mn_is MCu_ok (fOv_is C1 (by omega) C2 (T := 96) rfl (g := 2) (by norm_num) rfl rfl)
        have c2 := mn_is MCu_ok (fOv_is C1 (by omega) C2 (T := 96) rfl (g := 3) (by norm_num) rfl rfl)
        show MCu.Is _ (mm MCu (if isw1 (b0 + k) then w1 else w2) _)
        split_ifs with q2
        · refine (mm_is MCu_ok c1 d).congr fun x _ => ?_
          unfold OR.sf; rw [if_pos q2]; rfl
        · refine (mm_is MCu_ok c2 d).congr fun x _ => ?_
          unfold OR.sf; rw [if_neg q2]; rfl
  set P0 := mn MCu (fO 144 (ba 0) (ea 0) 0 (rN 176 144 16 NA)) with hP0
  set P1 := mn MCu (fO 144 (ba 1) (ea 1) 1 (rN 176 144 16 NA)) with hP1
  set P2 := mn MCu (fO 72 (bb 0) (eb 0) 0 (rN 176 72 16 NB)) with hP2
  set Wm := wMv (bc 0) (ec 0) (bc 1) (ec 1) C.p C.h C.ri C.ep NC with hWm
  set phl := phM P0 P1 P2 Wm (appM (tlM C.inn C.t C.h C.yh nK C.ti) (lst nb sv)) with hphl
  set gl0 : ℕ → MD := fun a => if a < 6 then fO 144 (ba a) (ea a) a (rN 176 144 16 NA) else fO 72 (bb (a - 6)) (eb (a - 6)) (a - 6) (rN 176 72 16 NB) with hgl0
  have egl : app2 (mp (fun g => fO 144 (nlt (lst 6 ba) g) (nlt (lst 6 ea) g) g (rN 176 144 16 NA)) (io 6 0)) (mp (fun g => fO 72 (nlt (lst 3 bb) g) (nlt (lst 3 eb) g) g (rN 176 72 16 NB)) (io 3 0)) = lst 9 gl0 := rfl
  have ephl : phl = lst (6 + nK + nb) (nlm phl) := by
    have l1 : phl.length = 6 + nK + nb := by
      obtain ⟨a, ha⟩ := tlM_lst C.inn C.t C.h C.yh nK C.ti
      have : phl.length = 6 + (appM (tlM C.inn C.t C.h C.yh nK C.ti) (lst nb sv)).length := by rw [hphl]; show _ + 1 + 1 + 1 + 1 + 1 + 1 = _; omega
      rw [this, appM_len, ha, lst_len, lst_len]; omega
    conv_lhs => rw [listM phl, l1]
  refine ⟨nlm phl, fun a => rnd 112 15 24 (R.sc a).2 (mz (Int.ofNat (R.sc a).1) (gl0 a)), and oa (and ob (and oc os)), fun k => ?_, fun ho => ?_⟩
  · rw [← ephl]
    unfold datN
    simp only [frM_eq, frc_eq, ex0F_eq, exSF_eq, tlMF_eq, phMF_eq, frML_eq, frI_eq]
    show famN O.BS _ _ (toFN O.BS O.FA) xs _ _ = _
    rw [kA]
    show famN O.BS _ _ (toFN O.BS O.FB) xs _ _ = _
    rw [kB]
    show famN O.BS _ _ (toFN O.BS O.FC) xs _ _ = _
    rw [kC]
    simp only [wMN_eq]
    let K' : List MD → Bool → β := fun sl od => k (phM P0 P1 P2 Wm (appM (tlM C.inn C.t C.h C.yh nK C.ti) sl)) (zp (fun s m => rnd 112 15 24 s.2 (mz (Int.ofNat s.1) m)) O.sc (lst 9 gl0)) (and oa (and ob (and oc od)))
    refine Eq.trans ?_ ((kS K').trans ?_)
    · exact rfl
    · show k _ (zp _ O.sc (lst 9 gl0)) _ = _
      rw [hO.sc, zp_eq]
  · obtain ⟨o1, h⟩ := (Bool.and_eq_true_iff).1 ho
    obtain ⟨o2, h⟩ := (Bool.and_eq_true_iff).1 h
    obtain ⟨o3, o4⟩ := (Bool.and_eq_true_iff).1 h
    obtain ⟨A1, A2⟩ := FA o1
    obtain ⟨B1, B2⟩ := FB o2
    obtain ⟨C1, C2⟩ := FC o3
    constructor
    · intro t htt
      have P := phM_is (mn_is MCu_ok (fOv_is A1 (by omega) A2 (T := 144) rfl (g := 0) (by norm_num) rfl rfl)) (mn_is MCu_ok (fOv_is A1 (by omega) A2 (T := 144) rfl (g := 1) (by norm_num) rfl rfl)) (mn_is MCu_ok (fOv_is B1 (by omega) B2 (T := 72) rfl (g := 0) (by norm_num) rfl rfl))
        (wMv_is hn1 hn3 (ri := ri) (ep := ep) (NC := NC) (G := fun g x => fnF R.LC R.JC R.zC R.aC (ρ * (1 + x / C.h)) g) (fGv_is C1 (by omega) C2 (T := 96) rfl (g := 0) (by norm_num) rfl rfl) (fGv_is C1 (by omega) C2 (T := 96) rfl (g := 1) (by norm_num) rfl rfl) hh r0 hp)
        (appM_is (l' := lst nb sv) (g := fun k x => R.sf (b0 + k) (ρ * (1 + x / C.h))) (tlM_lst C.inn C.t C.h C.yh nK (lst n2 ti)) (fun k _ => tlM_is hn2 (inn := C.inn) (yh := C.yh) (n := nK) (P := ti) hh t0 ht k) fun k => by
          rw [nlm_lst]; split_ifs with q
          · exact FS o4 o3 k q
          · exact fun o => Bool.noConfusion (show false = true from o))
      rw [← e1, ← e2, ← e3] at P
      exact P t
    · intro a ha
      have key : MCu.Is (fun x => if a < 6 then R.A (ρ * (1 + x / C.h)) a else R.B (ρ * (1 + x / C.h)) (a - 6)) (gl0 a) := by
        rw [hgl0]; simp only
        by_cases h : a < 6
        · simp only [if_pos h]; exact fOv_is A1 (by omega) A2 (T := 144) rfl h rfl rfl
        · simp only [if_neg h]; exact fOv_is B1 (by omega) B2 (T := 72) rfl (by omega) rfl rfl
      have := scale_mv (hO.s2 a ha) (rnd_is (w := 112) (q := 15) (q' := 24) (s := 44) (d := (R.sc a).2) (by norm_num) (by norm_num) (hO.s2 a ha) (by have := hO.s2 a ha; omega) (mz_is (c := MCu) (Int.ofNat (R.sc a).1) key))
      refine MC.Is.congr (c := MCg) this fun x _ => ?_
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]; rfl
end
end PU
#print axioms PU.appM_len
#print axioms PU.lst_len
#print axioms PU.datN_ok
