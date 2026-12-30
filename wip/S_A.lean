import T_Z
open Finset

/-! ### the data of one cell and the check that proves it -/
namespace PU
open PK
noncomputable section

/-- lists and bounds of the operator -/
structure OD where
  FA : FL
  FB : FL
  FC : FL
  st : List (ℕ × ℕ)
  sc : List (ℕ × ℕ)
  BS : ℕ
  BE : ℕ
  dE : ℕ
  BR : ℕ
  bA : ℕ
  eA : ℕ
  bB : ℕ
  eB : ℕ
  bC : ℕ
  eC : ℕ
  tA : ℕ
  tB : ℕ
/-- a cell: radius, width, ratio to the position of the charge, side, inverse of radius and ratio, loss, strength of the charge -/
structure CI where
  p : ℕ
  h : ℕ
  t : ℕ
  inn : Bool
  ri : List ℤ
  ti : List ℤ
  ep : List ℤ
  yh : ℕ

def CI.xs (C : CI) (O : OD) : List MD := exS MCd O.st (ex0 MCd (RM C.p C.h))
def CI.NA (C : CI) (O : OD) : ℤ := rN 176 144 16 (O.FA.N 176 60 44 O.BS (C.xs O) (RM C.p C.h).N)
def CI.NB (C : CI) (O : OD) : ℤ := rN 176 72 16 (O.FB.N 176 60 44 O.BS (C.xs O) (RM C.p C.h).N)
def CI.NC (C : CI) (O : OD) : ℤ := O.FC.N 176 60 44 O.BS (C.xs O) (RM C.p C.h).N
/-- models of the functions -/
def CI.ph (C : CI) (O : OD) (nK : ℕ) : List MD :=
  phM (mn MCu (fO 144 O.bA O.eA 0 (C.NA O))) (mn MCu (fO 144 O.bA O.eA 1 (C.NA O))) (mn MCu (fO 72 O.bB O.eB 0 (C.NB O))) (wM O.bC O.eC C.p C.h C.ri C.ep (C.NC O)) (tlM C.inn C.t C.h C.yh nK C.ti)
/-- models of the couplings -/
def CI.gl (C : CI) (O : OD) : List MD :=
  gM O.sc (fC 144 O.bA O.eA O.tA 0 (C.NA O) :: fC 144 O.bA O.eA O.tA 1 (C.NA O) :: fC 144 O.bA O.eA O.tA 2 (C.NA O) :: fC 144 O.bA O.eA O.tA 3 (C.NA O) :: fC 144 O.bA O.eA O.tA 4 (C.NA O) :: fC 144 O.bA O.eA O.tA 5 (C.NA O) ::
    fC 72 O.bB O.eB O.tB 0 (C.NB O) :: fC 72 O.bB O.eB O.tB 1 (C.NB O) :: fC 72 O.bB O.eB O.tB 2 (C.NB O) :: [])
/-- **the check of the data** -/
def CI.okc (C : CI) (O : OD) (nK B0 BT d0 KG DG : ℕ) : Bool :=
  and (Nat.ble (Nat.add C.p (Nat.div C.p C.h)) O.BR) (and (allm O.BE O.dE (C.xs O) O.FA.ix) (and (allm O.BE O.dE (C.xs O) O.FB.ix) (and (allm O.BE O.dE (C.xs O) O.FC.ix)
    (and (allm BT d0 (C.ph O nK) (0 :: 1 :: 2 :: io nK 6)) (and (allm B0 d0 (C.ph O nK) (3 :: 4 :: 5 :: [])) (allm KG DG (C.gl O) (io 9 0)))))))

/-- the real functions of the operator -/
structure OR where
  LA : ℕ
  JA : ℕ
  zA : ℕ → ℕ
  aA : ℕ → ℕ → ℕ → ℝ
  LB : ℕ
  JB : ℕ
  zB : ℕ → ℕ
  aB : ℕ → ℕ → ℕ → ℝ
  LC : ℕ
  JC : ℕ
  zC : ℕ → ℕ
  aC : ℕ → ℕ → ℕ → ℝ
  sc : ℕ → ℕ × ℕ
def OR.A (R : OR) (r : ℝ) (g : ℕ) : ℝ := fnF R.LA R.JA R.zA R.aA r g
def OR.B (R : OR) (r : ℝ) (g : ℕ) : ℝ := fnF R.LB R.JB R.zB R.aB r g
def OR.C (R : OR) (r : ℝ) (g : ℕ) : ℝ := fnF R.LC R.JC R.zC R.aC r g
/-- rank functions with their scaling -/
def OR.G (R : OR) (a : ℕ) (r : ℝ) : ℝ := (R.sc a).1 * (if a < 6 then R.A r a else R.B r (a - 6)) / 2 ^ (R.sc a).2

/-- the lists belong to the functions -/
structure OD.Ok (O : OD) (R : OR) : Prop where
  A : ∃ dA BA, O.FA.Ok 176 24 44 O.BS (zS O.st [4, 0]) 6 R.LA R.JA R.zA R.aA dA BA ∧ FK R.LA R.JA BA dA O.BE O.dE O.BR O.bA O.eA
  B : ∃ dA BA, O.FB.Ok 176 24 44 O.BS (zS O.st [4, 0]) 3 R.LB R.JB R.zB R.aB dA BA ∧ FK R.LB R.JB BA dA O.BE O.dE O.BR O.bB O.eB
  C : ∃ dA BA, O.FC.Ok 176 24 44 O.BS (zS O.st [4, 0]) 2 R.LC R.JC R.zC R.aC dA BA ∧ FK R.LC R.JC BA dA O.BE O.dE O.BR O.bC O.eC
  A1 : 1 ≤ R.LA
  B1 : 1 ≤ R.LB
  BE : O.BE ≤ 2 ^ 62
  BS : O.BS = rep 176 (2 ^ 62) 14
  BR : O.BR ≤ 15 * 2 ^ 60
  sc : O.sc = lst 9 R.sc
  s2 : ∀ a < 9, (R.sc a).2 ≤ 44

/-- the functions of a cell -/
def CI.fn (C : CI) (R : OR) (nK n3 : ℕ) (ep : ℕ → ℤ) (ρ τ : ℝ) : ℕ → ℝ → ℝ :=
  phR (fun x => R.A (ρ * (1 + x / C.h)) 0) (fun x => R.A (ρ * (1 + x / C.h)) 1) (fun x => R.B (ρ * (1 + x / C.h)) 0)
    (fun x => (∑ i ∈ range n3, (ep i : ℝ) * x ^ i) / 2 ^ 44 + (R.C (ρ * (1 + x / C.h)) 0 + R.C (ρ * (1 + x / C.h)) 1 * (ρ * (1 + x / C.h))⁻¹)) (tlR C.inn τ C.h C.yh nK)

lemma allm_app {BE dE : ℕ} {l : List MD} {i : ℕ} {ix : List ℕ} (h : allm BE dE l (i :: ix) = true) : okm BE dE (nlm l i) = true ∧ allm BE dE l ix = true :=
  (Bool.and_eq_true_iff).1 (show and (okm BE dE (nlm l i)) (allm BE dE l ix) = true from h)

theorem CI.data {C : CI} {O : OD} {R : OR} (hO : O.Ok R) {nK B0 BT d0 KG DG : ℕ} (ck : C.okc O nK B0 BT d0 KG DG = true) (hh : 0 < C.h) {n1 n2 n3 : ℕ} (hn1 : n1 ≤ 24) (hn2 : n2 ≤ 14) (hn3 : n3 ≤ 24) {ri ti ep : ℕ → ℤ} (e1 : C.ri = lst n1 ri) (e2 : C.ti = lst n2 ti) (e3 : C.ep = lst n3 ep)
    {ρ τ : ℝ} (r0 : 0 < ρ) (t0 : 0 < τ) (hp : |2 ^ 60 * ρ - C.p| ≤ 1) (ht : |2 ^ 44 * τ - C.t| ≤ 1) :
    (∀ t < 6 + nK, Mo 112 24 44 (C.fn R nK n3 ep ρ τ t) (nlm (C.ph O nK) t).N (if t = 3 ∨ t = 4 ∨ t = 5 then B0 else BT) d0) ∧
      ∀ a < 9, Mo 112 15 44 (fun x => R.G a (ρ * (1 + x / C.h))) (nlm (C.gl O) a).N KG DG := by
  unfold CI.okc at ck
  simp only [Bool.and_eq_true] at ck
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := ck
  have hR : Mo 176 2 60 (fun x => ρ * (1 + x / C.h)) (RM C.p C.h).N O.BR 3 := mR_is (e := 1) hh (by simpa using hp) (Nat.le_of_ble_eq_true k1)
  have hr : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ ρ * (1 + x / C.h) ∧ ρ * (1 + x / C.h) ≤ 32 := fun x hx => by
    have h1 : (1 : ℝ) ≤ C.h := by exact_mod_cast hh
    have b := abs_le.1 (show |x / C.h| ≤ 1 by rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < C.h), div_le_one (by linarith)]; linarith)
    refine ⟨mul_nonneg r0.le (by linarith [b.1]), ?_⟩
    have p1 : (C.p : ℝ) ≤ 15 * 2 ^ 60 := by exact_mod_cast (Nat.le_add_right _ _).trans ((Nat.le_of_ble_eq_true k1).trans hO.BR)
    have p2 := (abs_le.1 hp).2
    have r16 : ρ ≤ 16 := by
      have h3 : (2 : ℝ) ^ 60 * ρ ≤ 2 ^ 60 * 16 := by
        have : (1 : ℝ) ≤ 2 ^ 60 := by norm_num
        linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have q : ρ * (1 + x / C.h) ≤ ρ * 2 := mul_le_mul_of_nonneg_left (by linarith [b.2]) r0.le
    linarith
  have E : EL MCd (fun x => ρ * (1 + x / C.h)) (C.xs O) (zS O.st [4, 0]) := exS_is MCd_ok O.st _ _ (ex0_is MCd_ok rfl (rad_is MCd_ok hh hp) hr)
  obtain ⟨dA, BA, a1, a2⟩ := hO.A
  obtain ⟨dB, BB, b1, b2⟩ := hO.B
  obtain ⟨dC, BC, c1, c2⟩ := hO.C
  have FA := famS E a1 k2 hO.BE hO.BS a2 hR
  have FB := famS E b1 k3 hO.BE hO.BS b2 hR
  have FC := famS E c1 k4 hO.BE hO.BS c2 hR
  have la := a2.hL
  have lb := b2.hL
  have lc := c2.hL
  have a1' := hO.A1
  have b1' := hO.B1
  have P := phM_is (mn_is MCu_ok (fO_is FA la a2.b1 (T := 144) rfl (g := 0) (by norm_num))) (mn_is MCu_ok (fO_is FA la a2.b1 (T := 144) rfl (g := 1) (by norm_num))) (mn_is MCu_ok (fO_is FB lb b2.b1 (T := 72) rfl (g := 0) (by norm_num)))
    (wM_is hn1 hn3 (ri := ri) (ep := ep) FC lc c2.b1 hh r0 hp) (tlM_is hn2 (inn := C.inn) (yh := C.yh) (n := nK) (P := ti) hh t0 ht)
  rw [← e1, ← e2, ← e3] at P
  constructor
  · obtain ⟨m0, k5⟩ := allm_app k5
    obtain ⟨m1, k5⟩ := allm_app k5
    obtain ⟨m2, k5⟩ := allm_app k5
    obtain ⟨m3, k6⟩ := allm_app k6
    obtain ⟨m4, k6⟩ := allm_app k6
    obtain ⟨m5, -⟩ := allm_app k6
    rw [io_eq] at k5
    intro t htt
    match t with
    | 0 => exact okm_is (P 0) m0
    | 1 => exact okm_is (P 1) m1
    | 2 => exact okm_is (P 2) m2
    | 3 => exact okm_is (P 3) m3
    | 4 => exact okm_is (P 4) m4
    | 5 => exact okm_is (P 5) m5
    | k + 6 =>
      rw [if_neg (by omega)]
      have := allm_is nK _ k5 k (by omega)
      rw [Nat.add_comm 6 k] at this
      exact okm_is (P (k + 6)) this
  · rw [io_eq] at k7
    have key : ∀ a < 9, MCg.Is (fun x => if a < 6 then R.A (ρ * (1 + x / C.h)) a else R.B (ρ * (1 + x / C.h)) (a - 6)) (if a < 6 then fC 144 O.bA O.eA O.tA a (C.NA O) else fC 72 O.bB O.eB O.tB (a - 6) (C.NB O)) := fun a ha => by
      by_cases h : a < 6
      · simp only [if_pos h]; exact fC_is FA la (by omega) a2.b1 rfl h
      · simp only [if_neg h]; exact fC_is FB lb (by omega) b2.b1 rfl (by omega)
    obtain ⟨g, g1, g2⟩ := gM_is hO.s2 key
    have e : C.gl O = lst 9 g := by rw [← g1, ← hO.sc]; rfl
    intro a ha
    have o := allm_is 9 _ k7 a ha
    rw [Nat.zero_add] at o
    have i := g2 a ha
    rw [e] at o ⊢
    rw [nlm_lst, if_pos ha] at o ⊢
    exact okm_is i o

end
end PU
#print axioms PU.CI.data
