import T_Y
open Finset

/-! ### all functions and couplings of one cell from the operator's lists -/
namespace PU
open PK
noncomputable section

/-- bounds of a family: before rounding (scale 60) -/
structure FK (L J BA dA BE dE BR : ℕ) (b e : ℕ) : Prop where
  hL : 14 + L ≤ 24
  hS : J * (BA * BE) < 2 ^ 175
  ok : hoOK 176 60 BR (J * (BA * BE) / 2 ^ 44 + 14) L 14 0
  hb : hoBL 60 BR (J * (BA * BE) / 2 ^ 44 + 14) L 14 0 ≤ b
  b1 : b < 2 ^ 175
  he : hoDL 60 BR 3 (J * (BA * BE) / 2 ^ 44 + 14) (J * (BA * dE + BE * dA + dA * dE) / 2 ^ 44 + 15) L 14 0 0 ≤ e

/-- radius of a cell -/
def RM (p h : ℕ) : MD := ⟨mR 176 p h, Nat.add p (Nat.div p h), 3, true⟩
/-- a function of a family, scale 60, as a model with 24 digits of 176 bits -/
def fG (T b e g : ℕ) (N : ℤ) : MD := ⟨gtN 176 24 T g N, b, e, true⟩
/-- a function of a family in the format of the test, from the rounded numbers -/
def fO (T b e g : ℕ) (N' : ℤ) : MD := ⟨cvF 176 112 24 T 24 g N', Nat.add (Nat.div b (Nat.pow 2 16)) 24, Nat.add (Nat.div e (Nat.pow 2 16)) 25, true⟩
/-- the same with 15 digits; `t` = bits that may be lost per digit -/
def fC (T b e t g : ℕ) (N' : ℤ) : MD := ⟨cvF 176 112 24 T 15 g N', Nat.add (Nat.div b (Nat.pow 2 16)) 24, Nat.add (Nat.add (Nat.div e (Nat.pow 2 16)) 25) (Nat.mul 9 (Nat.pow 2 t)), and (Nat.ble t 174) (cutok 176 T 24 15 t N')⟩

section
variable {F : FL} {l : List MD} {zl : List ℕ} {f : ℝ → ℝ} {BS BE dE BR m L J dA BA b e p h : ℕ} {z : ℕ → ℕ} {a : ℕ → ℕ → ℕ → ℝ}

lemma famS (hl : EL MCd f l zl) (hF : F.Ok 176 24 44 BS zl m L J z a dA BA) (ck : allm BE dE l F.ix = true) (hBE : BE ≤ 2 ^ 62) (hBS : BS = rep 176 (2 ^ 62) 14) (K : FK L J BA dA BE dE BR b e)
    {R : ℤ} (hR : Mo 176 2 60 f R BR 3) : Fm 176 24 (14 + L) m 60 (fun g x => fnF L J z a (f x) g) (F.N 176 60 44 BS l R) b e :=
  (FL.is (c := MCd) MCd_ok hl hF ck hBE hBS (by decide) (by norm_num) K.hL K.hS hR K.ok).mono K.hb K.he

lemma fG_is {F : ℕ → ℝ → ℝ} {N : ℤ} {q : ℕ} (h : Fm 176 24 q m 60 F N b e) (hq : q ≤ 24) (hb : b < 2 ^ 175) {T : ℕ} (hT : T = 24 * m) {g : ℕ} (hg : g < m) : MCe.Is (F g) (fG T b e g N) := fun _ => by
  subst hT
  have e1 : (fG (24 * m) b e g N).N = gtN 176 24 (24 * m) g N := by rw [fG]
  show Mo 176 24 60 (F g) (fG (24 * m) b e g N).N b e
  rw [e1]; exact (h.get (by norm_num) hq (by norm_num) hb hg).widen hq

lemma fO_is {F : ℕ → ℝ → ℝ} {N : ℤ} {q : ℕ} (h : Fm 176 24 q m 60 F N b e) (hq : q ≤ 24) (hb : b < 2 ^ 175) {T : ℕ} (hT : T = 24 * m) {g : ℕ} (hg : g < m) : MCu.Is (F g) (fO T b e g (rN 176 T 16 N)) := fun _ => by
  subst hT
  have h2 : b / 2 ^ 16 + q < 2 ^ 175 := by
    have : b / 2 ^ 16 ≤ 2 ^ 175 / 2 ^ 16 := Nat.div_le_div_right hb.le
    norm_num at this ⊢; omega
  have h3 := h.out (n := 24) (d := 16) (by norm_num) (by norm_num) hq le_rfl (by norm_num) (by norm_num) hb h2 112 hg
  rw [show 60 - 16 = 44 from rfl] at h3
  have e1 : (fO (24 * m) b e g (rN 176 (24 * m) 16 N)).B = b / 2 ^ 16 + 24 := rfl
  have e2 : (fO (24 * m) b e g (rN 176 (24 * m) 16 N)).d = e / 2 ^ 16 + 25 := rfl
  have e3 : (fO (24 * m) b e g (rN 176 (24 * m) 16 N)).N = cvF 176 112 24 (24 * m) 24 g (rN 176 (24 * m) 16 N) := by rw [fO]
  show Mo 112 24 44 (F g) (fO (24 * m) b e g (rN 176 (24 * m) 16 N)).N (fO (24 * m) b e g (rN 176 (24 * m) 16 N)).B (fO (24 * m) b e g (rN 176 (24 * m) 16 N)).d
  rw [e1, e2, e3]; exact h3.mono (by omega) (by omega)

lemma fC_is {F : ℕ → ℝ → ℝ} {N : ℤ} {q t : ℕ} (h : Fm 176 24 q m 60 F N b e) (hq : q ≤ 24) (hq' : 15 ≤ q) (hb : b < 2 ^ 175) {T : ℕ} (hT : T = 24 * m) {g : ℕ} (hg : g < m) : MCg.Is (F g) (fC T b e t g (rN 176 T 16 N)) := fun o => by
  subst hT
  obtain ⟨o1, o2⟩ := (Bool.and_eq_true_iff).1 (show and (Nat.ble t 174) (cutok 176 (24 * m) 24 15 t (rN 176 (24 * m) 16 N)) = true from o)
  have ht : t ≤ 174 := Nat.le_of_ble_eq_true o1
  have h2 : b / 2 ^ 16 + q < 2 ^ 174 := by
    have : b / 2 ^ 16 ≤ 2 ^ 175 / 2 ^ 16 := Nat.div_le_div_right hb.le
    norm_num at this ⊢; omega
  have h3 := h.outc (n := 15) (d := 16) (t := t) (by norm_num) (by norm_num) hq hq' (by norm_num) (by norm_num) hb h2 112 (by omega) o2 hg
  rw [show 60 - 16 = 44 from rfl] at h3
  have e1 : (fC (24 * m) b e t g (rN 176 (24 * m) 16 N)).B = b / 2 ^ 16 + 24 := rfl
  have e2 : (fC (24 * m) b e t g (rN 176 (24 * m) 16 N)).d = e / 2 ^ 16 + 25 + 9 * 2 ^ t := rfl
  have e3 : (fC (24 * m) b e t g (rN 176 (24 * m) 16 N)).N = cvF 176 112 24 (24 * m) 15 g (rN 176 (24 * m) 16 N) := by rw [fC]
  show Mo 112 15 44 (F g) (fC (24 * m) b e t g (rN 176 (24 * m) 16 N)).N (fC (24 * m) b e t g (rN 176 (24 * m) 16 N)).B (fC (24 * m) b e t g (rN 176 (24 * m) 16 N)).d
  rw [e1, e2, e3]
  have : (q - 15) * 2 ^ t ≤ 9 * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
  exact h3.mono (by omega) (by omega)
end

/-- `r² W`: two functions of the family `C`, the second divided by `r`, and a polynomial -/
def wM (b e p h : ℕ) (ri ep : List ℤ) (NC : ℤ) : MD :=
  mn MCu (madd (mpl MCu ep) (cvM (madd (fG 96 b e 0 NC) (mm MCe (fG 96 b e 1 NC) (mi MCe (RM p h) (mpl MCe ri) (rlo p h))))))
/-- the first six functions and the powers -/
def phM (P0 P1 P2 W : MD) (tl : List MD) : List MD :=
  (fun hs hp => P0 :: P1 :: P2 :: W :: madd W (mz (Int.negSucc 0) (madd (mr MCu (Int.ofNat 183251937963) 40 hs) (mr MCu (Int.ofNat 989560464999) 40 hp))) ::
    madd W (mz (Int.negSucc 0) (madd (mr MCu (Int.ofNat 183251937963) 40 hs) (mr MCu (Int.ofNat 1) 1 hp))) :: tl) (madd (mm MCu P0 P0) (mm MCu P1 P1)) (mm MCu P2 P2)

def cc1 : ℝ := 183251937963 / 2 ^ 40
def cc2 : ℝ := 989560464999 / 2 ^ 40
lemma cc1_ge : 1 / 6 ≤ cc1 := by unfold cc1; norm_num
lemma cc2_ge : 9 / 10 ≤ cc2 := by unfold cc2; norm_num
/-- the functions that belong to `phM` -/
def phR (p0 p1 p2 w : ℝ → ℝ) (tl : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => p0 x
  | 1, x => p1 x
  | 2, x => p2 x
  | 3, x => w x
  | 4, x => w x - cc1 * (p0 x ^ 2 + p1 x ^ 2) - cc2 * p2 x ^ 2
  | 5, x => w x - cc1 * (p0 x ^ 2 + p1 x ^ 2) - 1 / 2 * p2 x ^ 2
  | k + 6, x => tl k x

theorem phM_is {P0 P1 P2 W : MD} {tl : List MD} {p0 p1 p2 w : ℝ → ℝ} {tr : ℕ → ℝ → ℝ} (h0 : MCu.Is p0 P0) (h1 : MCu.Is p1 P1) (h2 : MCu.Is p2 P2) (hw : MCu.Is w W) (ht : ∀ k, MCu.Is (tr k) (nlm tl k)) :
    ∀ k, MCu.Is (phR p0 p1 p2 w tr k) (nlm (phM P0 P1 P2 W tl) k) := by
  have hs := madd_is (mm_is MCu_ok h0 h0) (mm_is MCu_ok h1 h1)
  have hp := mm_is MCu_ok h2 h2
  have s40 : (40 : ℕ) ≤ MCu.s := by decide
  have s1 : (1 : ℕ) ≤ MCu.s := by decide
  have c1 : ((Int.ofNat 183251937963 : ℤ) : ℝ) = 183251937963 := by norm_num
  have c2 : ((Int.ofNat 989560464999 : ℤ) : ℝ) = 989560464999 := by norm_num
  have c3 : ((Int.ofNat 1 : ℤ) : ℝ) = 1 := by norm_num
  have c4 : ((Int.negSucc 0 : ℤ) : ℝ) = -1 := by norm_num
  intro k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact hw
  | 4 =>
    refine (madd_is hw (mz_is (Int.negSucc 0) (madd_is (mr_is MCu_ok (Int.ofNat 183251937963) s40 hs) (mr_is MCu_ok (Int.ofNat 989560464999) s40 hp)))).congr fun x _ => ?_
    rw [c1, c2, c4]; unfold phR cc1 cc2; ring
  | 5 =>
    refine (madd_is hw (mz_is (Int.negSucc 0) (madd_is (mr_is MCu_ok (Int.ofNat 183251937963) s40 hs) (mr_is MCu_ok (Int.ofNat 1) s1 hp)))).congr fun x _ => ?_
    rw [c1, c3, c4]; unfold phR cc1; ring
  | k + 6 => exact ht k

theorem wM_is {b e p h n1 n3 : ℕ} (hn1 : n1 ≤ 24) (hn3 : n3 ≤ 24) {ri ep : ℕ → ℤ} {NC : ℤ} {G : ℕ → ℝ → ℝ} {q mm : ℕ} (hC : Fm 176 24 q mm 60 G NC b e) (hmm : 96 = 24 * mm) (hm1 : 1 < mm) (hq : q ≤ 24) (hb : b < 2 ^ 175) (hh : 0 < h) {ρ : ℝ} (r0 : 0 < ρ) (hp : |2 ^ 60 * ρ - p| ≤ 1) :
    MCu.Is (fun x => (∑ i ∈ range n3, (ep i : ℝ) * x ^ i) / 2 ^ 44 + (G 0 x + G 1 x * (ρ * (1 + x / h))⁻¹)) (wM b e p h (lst n1 ri) (lst n3 ep) NC) := by
  have T : MCe.Is (fun x => ρ * (1 + x / h)) (RM p h) := rad_is MCe_ok hh hp
  have I := mi_is MCe_ok T (mpl_sh (c := MCe) hn1 ri) (r0 := rlo p h) fun x hx => rlo_le hh r0 hp hx
  have g0 := fG_is hC hq hb (T := 96) hmm (g := 0) (by omega)
  have g1 := fG_is hC hq hb (T := 96) hmm (g := 1) hm1
  exact mn_is MCu_ok (madd_is (mpl_sh (c := MCu) hn3 ep) (cvM_is (madd_is g0 (mm_is MCe_ok g1 I))))

/-- couplings: rank functions scaled by `z / 2^e` -/
def gM (sc : List (ℕ × ℕ)) (gl : List MD) : List MD := zp (fun s m => mr MCg (Int.ofNat s.1) s.2 m) sc gl
theorem gM_is {n : ℕ} {sc : ℕ → ℕ × ℕ} {gl : ℕ → MD} {G : ℕ → ℝ → ℝ} (hs : ∀ a < n, (sc a).2 ≤ 44) (hg : ∀ a < n, MCg.Is (G a) (gl a)) :
    ∃ g : ℕ → MD, gM (lst n sc) (lst n gl) = lst n g ∧ ∀ a < n, MCg.Is (fun x => (sc a).1 * G a x / 2 ^ (sc a).2) (g a) :=
  ⟨fun a => mr MCg (Int.ofNat (sc a).1) (sc a).2 (gl a), by unfold gM; rw [zp_eq], fun a ha => (mr_is MCg_ok (Int.ofNat (sc a).1) (hs a ha) (hg a ha)).congr fun x _ => by rw [Int.ofNat_eq_natCast, Int.cast_natCast]⟩

end
end PU
#print axioms PU.phM_is
#print axioms PU.wM_is
#print axioms PU.gM_is
#print axioms PU.fC_is
