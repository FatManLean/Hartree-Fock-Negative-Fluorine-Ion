import S_V
open Finset

/-! ### all functions and couplings of a cell, evaluated once -/
namespace PU
open PK
noncomputable section
universe u
variable {β : Type u}
/-- the operator's lists -/
structure OR0 where
  FA : FR
  FB : FR
  FC : FR
  FD : FR
  st : List (Nat × Nat)
  sc : List (Nat × Nat)
  BS : Nat
  BR : Nat
structure ON where
  FA : FN
  FB : FN
  FC : FN
  FD : FN
  st : List (Nat × Nat)
  sc : List (Nat × Nat)
  BS : Nat
  BR : Nat
def mkON (O : OR0) (k : ON → β) : β := frc O.BS fun BS => mkFN BS O.FA fun A => mkFN BS O.FB fun B => mkFN BS O.FC fun C => mkFN BS O.FD fun D => k ⟨A, B, C, D, O.st, O.sc, BS, O.BR⟩
def app2 {α : Type} (l m : List α) : List α := List.rec (motive := fun _ => List α) m (fun a _ ih => a :: ih) l
def fMN (w1 w2 : MD) (ND : Int) (bs es : List Nat) (b : Nat) : MD := mm MCu (if isw1 b then w1 else w2) (mn MCu (fO 336 (nlt bs b) (nlt es b) b ND))
def wMN (b0 e0 b1 e1 : Nat) (R : MD) (p h : Nat) (ri ep : List Int) (NC : Int) (k : MD → β) : β :=
  frM (mpl MCe ri) fun v => frM (mi MCe R v (rlo p h)) fun I => frM (fG 96 b1 e1 1 NC) fun g1 => frM (mm MCe g1 I) fun q => frM (madd (fG 96 b0 e0 0 NC) q) fun s => frM (cvM s) fun s => frM (mn MCu (madd (mpl MCu ep) s)) k
/-- all functions of a cell with their bounds; `tA`, `tB` = bits lost by the couplings -/
def datN (O : ON) (C : CI) (MK nK b0 nb : Nat) (k : List MD → List MD → Bool → β) : β :=
  frM (RM C.p C.h) fun R => frc (Nat.add C.p (Nat.div C.p C.h)) fun BR => ex0F MCd R fun l => exSF MCd O.st l fun xs =>
  famN O.BS BR MK O.FA xs (tn R.N) fun a ba ea oa => frI (rN 176 144 16 a) fun NA => famN O.BS BR MK O.FB xs (tn R.N) fun a bb eb ob => frI (rN 176 72 16 a) fun NB =>
  famN O.BS BR MK O.FC xs (tn R.N) fun NC bc ec oc =>
  tlMF C.inn C.t C.h C.yh nK C.ti fun tl =>
  (fun k' : List MD → Bool → β => Nat.rec (motive := fun _ => β) (k' [] true) (fun _ _ => famN O.BS BR MK O.FD xs (tn R.N) fun a bd ed od => frI (rN 176 336 16 a) fun ND => frI (rN 176 96 16 NC) fun Nw =>
     frM (mn MCu (fO 96 (nlt bc 2) (nlt ec 2) 2 Nw)) fun w1 => frM (mn MCu (fO 96 (nlt bc 3) (nlt ec 3) 3 Nw)) fun w2 => frML (mp (fMN w1 w2 ND bd ed) (io nb b0)) fun sl => k' sl od) nb) fun sl od =>
  frM (mn MCu (fO 144 (nlt ba 0) (nlt ea 0) 0 NA)) fun P0 => frM (mn MCu (fO 144 (nlt ba 1) (nlt ea 1) 1 NA)) fun P1 => frM (mn MCu (fO 72 (nlt bb 0) (nlt eb 0) 0 NB)) fun P2 =>
  wMN (nlt bc 0) (nlt ec 0) (nlt bc 1) (nlt ec 1) R C.p C.h C.ri C.ep NC fun W =>
  phMF P0 P1 P2 W (appM tl sl) fun ph =>
  frML (zp (fun s m => rnd 112 15 24 s.2 (mz (Int.ofNat s.1) m)) O.sc (app2 (mp (fun g => fO 144 (nlt ba g) (nlt ea g) g NA) (io 6 0)) (mp (fun g => fO 72 (nlt bb g) (nlt eb g) g NB) (io 3 0)))) fun gl => k ph gl (and oa (and ob (and oc od)))

def toON (O : OR0) : ON := ⟨toFN O.BS O.FA, toFN O.BS O.FB, toFN O.BS O.FC, toFN O.BS O.FD, O.st, O.sc, O.BS, O.BR⟩
lemma mkON_eq (O : OR0) (k : ON → β) : mkON O k = k (toON O) := by
  unfold mkON toON; simp only [frc_eq, mkFN_eq]

/-- potential, without fixed order -/
def wMv (b0 e0 b1 e1 p h : ℕ) (ri ep : List ℤ) (NC : ℤ) : MD :=
  mn MCu (madd (mpl MCu ep) (cvM (madd (fG 96 b0 e0 0 NC) (mm MCe (fG 96 b1 e1 1 NC) (mi MCe (RM p h) (mpl MCe ri) (rlo p h))))))
lemma wMN_eq (b0 e0 b1 e1 p h : ℕ) (ri ep : List ℤ) (NC : ℤ) (k : MD → β) : wMN b0 e0 b1 e1 (RM p h) p h ri ep NC k = k (wMv b0 e0 b1 e1 p h ri ep NC) := by
  unfold wMN; simp only [frM_eq]; rfl

/-- the lists belong to the functions -/
structure OR0.Ok (O : OR0) (R : OR) : Prop where
  A : O.FA.Ok (zS O.st [4, 0]) 6 R.LA R.JA R.zA R.aA
  B : O.FB.Ok (zS O.st [4, 0]) 3 R.LB R.JB R.zB R.aB
  C : O.FC.Ok (zS O.st [4, 0]) 4 R.LC R.JC R.zC R.aC
  D : O.FD.Ok (zS O.st [4, 0]) 14 R.LD R.JD R.zD R.aD
  BS : O.BS = rep 176 (2 ^ 62) 14
  BR : O.BR ≤ 15 * 2 ^ 60
  sc : O.sc = lst 9 R.sc
  s2 : ∀ a < 9, (R.sc a).2 ≤ 44

section
variable {m b' e' : ℕ} {b e : ℕ → ℕ}
lemma fGv_is {F : ℕ → ℝ → ℝ} {N : ℤ} {q : ℕ} (h : Fv 176 24 q m 60 F N b e) (hq : q ≤ 24) (hb : ∀ g < m, b g < 2 ^ 175) {T : ℕ} (hT : T = 24 * m) {g : ℕ} (hg : g < m) (hb' : b' = b g) (he' : e' = e g) : MCe.Is (F g) (fG T b' e' g N) := fun _ => by
  subst hT; subst hb'; subst he'
  have e1 : (fG (24 * m) (b g) (e g) g N).N = gtN 176 24 (24 * m) g N := by rw [fG]
  show Mo 176 24 60 (F g) (fG (24 * m) (b g) (e g) g N).N (b g) (e g)
  rw [e1]; exact (h.get (by norm_num) hq (by norm_num) hb hg).widen hq
lemma fOv_is {F : ℕ → ℝ → ℝ} {N : ℤ} {q : ℕ} (h : Fv 176 24 q m 60 F N b e) (hq : q ≤ 24) (hb : ∀ g < m, b g < 2 ^ 175) {T : ℕ} (hT : T = 24 * m) {g : ℕ} (hg : g < m) (hb' : b' = b g) (he' : e' = e g) : MCu.Is (F g) (fO T b' e' g (rN 176 T 16 N)) := fun _ => by
  subst hT; subst hb'; subst he'
  have h2 : ∀ g < m, b g / 2 ^ 16 + q < 2 ^ 175 := fun g hg => by
    have : b g / 2 ^ 16 ≤ 2 ^ 175 / 2 ^ 16 := Nat.div_le_div_right (hb g hg).le
    norm_num at this ⊢; omega
  have h3 := ((h.rnd (by norm_num) hq (by norm_num) (d := 16) (by norm_num) (by norm_num) hb).cvt (by norm_num) (by norm_num) hq le_rfl h2 112 hg).widen hq
  rw [show 60 - 16 = 44 from rfl] at h3
  have e1 : (fO (24 * m) (b g) (e g) g (rN 176 (24 * m) 16 N)).B = b g / 2 ^ 16 + 24 := rfl
  have e2 : (fO (24 * m) (b g) (e g) g (rN 176 (24 * m) 16 N)).d = e g / 2 ^ 16 + 25 := rfl
  have e3 : (fO (24 * m) (b g) (e g) g (rN 176 (24 * m) 16 N)).N = cvF 176 112 24 (24 * m) 24 g (rN 176 (24 * m) 16 N) := by rw [fO]
  show Mo 112 24 44 (F g) (fO (24 * m) (b g) (e g) g (rN 176 (24 * m) 16 N)).N (fO (24 * m) (b g) (e g) g (rN 176 (24 * m) 16 N)).B (fO (24 * m) (b g) (e g) g (rN 176 (24 * m) 16 N)).d
  rw [e1, e2, e3]; exact h3.mono (by omega) (by omega)
end

theorem wMv_is {b0 e0 b1 e1 p h n1 n3 : ℕ} (hn1 : n1 ≤ 24) (hn3 : n3 ≤ 24) {ri ep : ℕ → ℤ} {NC : ℤ} {G : ℕ → ℝ → ℝ} (g0 : MCe.Is (G 0) (fG 96 b0 e0 0 NC)) (g1 : MCe.Is (G 1) (fG 96 b1 e1 1 NC)) (hh : 0 < h) {ρ : ℝ} (r0 : 0 < ρ) (hp : |2 ^ 60 * ρ - p| ≤ 1) :
    MCu.Is (fun x => (∑ i ∈ range n3, (ep i : ℝ) * x ^ i) / 2 ^ 44 + (G 0 x + G 1 x * (ρ * (1 + x / h))⁻¹)) (wMv b0 e0 b1 e1 p h (lst n1 ri) (lst n3 ep) NC) := by
  have T : MCe.Is (fun x => ρ * (1 + x / h)) (RM p h) := rad_is MCe_ok hh hp
  have I := mi_is MCe_ok T (mpl_sh (c := MCe) hn1 ri) (r0 := rlo p h) fun x hx => rlo_le hh r0 hp hx
  exact mn_is MCu_ok (madd_is (mpl_sh (c := MCu) hn3 ep) (cvM_is (madd_is g0 (mm_is MCe_ok g1 I))))

lemma nlt_lst : ∀ (n : ℕ) (b : ℕ → ℕ) (i : ℕ), i < n → nlt (lst n b) i = b i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, b, 0, _ => by rw [lst_succ]; rfl
  | n + 1, b, i + 1, h => by rw [lst_succ]; exact nlt_lst n _ i (by omega)
end
end PU
#print axioms PU.fOv_is
#print axioms PU.wMv_is
#print axioms PU.nlt_lst
