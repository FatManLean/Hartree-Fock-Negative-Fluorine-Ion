o='''import TF
set_option linter.unusedVariables false
set_option maxRecDepth 100000
noncomputable section
namespace PU
open PK
universe w
variable {δ : Type w}
def app2 {α : Type} (l m : List α) : List α := List.rec (motive := fun _ => List α) m (fun a _ ih => a :: ih) l
/-- a family of `m` functions with `L` powers of the radius: every exponential has one packed positive and one packed negative coefficient number (all powers and functions together) -/
structure FR where
  L : Nat
  m : Nat
  gp : List Nat
  cp : List Nat
  cn : List Nat
structure FN where
  L : Nat
  m : Nat
  gp : List Nat
  cp : List Nat
  cn : List Nat
  ab : List Nat
  P : Nat
  M : Nat
  J1 : Nat
  MT : Nat
  hT : Nat
def mkFN (BS : Nat) (F : FR) (k : FN → δ) : δ :=
  frc F.L fun L => frc F.m fun m => frL F.gp fun gp => frL F.cp fun cp => frL F.cn fun cn => frL (zp Nat.add cp cn) fun ab => frc (Nat.sub (Nat.pow 2 (4224 * m)) 1) fun MT => frc (Nat.pow 2 (4224 * m - 1)) fun hT =>
  frc (Nat.add (Nat.mul BS (sN cn)) (Nat.mul hT (Nat.div (Nat.sub (Nat.pow 2 (4224 * m * L)) 1) MT))) fun P => frc (Nat.mul BS (sN cp)) fun M => frc (Nat.div (Nat.sub (Nat.pow 2 (4224 * (m * L))) 1) (Nat.sub (Nat.pow 2 4224) 1)) fun J1 => k ⟨L, m, gp, cp, cn, ab, P, M, J1, MT, hT⟩
/-- the exponentials of a family, in the order of the list -/
def selG (gp : List Nat) : List MD → List MD := List.rec (motive := fun _ => List MD → List MD) (fun _ => []) (fun g _ ih xs => List.rec (motive := fun _ => List MD) [] (fun h t _ => h :: ih t) (dp g xs)) gp
/-- Horner in the radius over the packed blocks -/
def hoN (T MT hT X R : Nat) (k : Int → δ) (sh : List Nat) : Int → δ :=
  List.rec (motive := fun _ => Int → δ) k (fun s _ ih a => frI (ia (rN 176 T 60 (im a (Int.ofNat R))) (rN 176 T 44 (sn (Nat.land (Nat.shiftRight X s) MT) hT))) ih) sh
def hoB2 (BR MK Y : Nat) (k : Nat → Nat → Bool → δ) (sh : List Nat) : δ :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool → δ) (fun _ B d o => k B d o)
    (fun s _ ih q B d o => frc (Nat.land (Nat.shiftRight Y s) MK) fun y => frc (Nat.mod y (Nat.pow 2 2000)) fun x => frc (Nat.shiftRight y 2000) fun y =>
      frB (and o (and (Nat.ble (Nat.succ (Nat.mul B BR)) (Nat.pow 2 175)) (Nat.ble (Nat.succ x) (Nat.pow 2 175)))) fun o =>
      frc (Nat.add (Nat.add (Nat.shiftRight (Nat.mul B BR) 60) (Nat.succ q)) (Nat.add (Nat.shiftRight x 44) 14)) fun B' =>
      frc (Nat.add (Nat.add (Nat.shiftRight (Nat.add (Nat.mul B 3) (Nat.add (Nat.mul BR d) (Nat.mul d 3))) 60) (Nat.add q 2)) (Nat.add (Nat.shiftRight y 44) 15)) fun d' => ih (Nat.succ q) B' d' o) sh 14 0 0 true
def hoB2L (BR MK Y m L : Nat) (gs : List Nat) (k : List Nat → List Nat → Bool → δ) : δ :=
  List.rec (motive := fun _ => (List Nat → List Nat → Bool → δ) → δ) (fun k => k [] [] true) (fun g _ ih k => hoB2 BR MK Y (fun b e o => ih fun bs es o' => frB (and o o') fun o => k (b :: bs) (e :: es) o) (mp (fun k => Nat.mul 4224 (Nat.add (Nat.mul m k) g)) (io L 0))) gs k
/-- a family at a cell: packed values and the bounds of its functions -/
def famN (BS BR MK : Nat) (F : FN) (xs : List MD) (R : Nat) (k : Int → List Nat → List Nat → Bool → δ) : δ :=
  frML (selG F.gp xs) fun ms => frL (mp (ebn BS) ms) fun Es => frB (List.rec (motive := fun _ => Bool) true (fun a _ ih => and (and a.ok (and (Nat.ble a.B (Nat.pow 2 62)) (Nat.ble a.d (Nat.pow 2 62)))) ih) ms) fun o1 =>
  frL (mp (fun m : MD => Nat.add m.B (Nat.shiftLeft m.d 2000)) ms) fun Bd => frc (List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (Nat.add a.B a.d) ih) ms) fun s0 =>
  frH (Nat.sub (Nat.add F.P (dtN F.cp Es)) (Nat.add F.M (dtN F.cn Es))) fun X => frH (Nat.add (dtN F.ab Bd) (Nat.mul (Nat.shiftLeft s0 2000) F.J1)) fun Y =>
  frc F.m fun m => frc F.L fun L => hoB2L BR MK Y m L (io m 0) fun bs es o2 => frB (and o1 o2) fun o =>
  frH F.MT fun MT => frH F.hT fun hT => hoN (Nat.mul 24 m) MT hT X R (fun a => k a bs es o) (mp (fun k => Nat.mul (Nat.mul 4224 m) k) (io L 0)) (Int.ofNat 0)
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
def mkON (O : OR0) (k : ON → δ) : δ := frc O.BS fun BS => mkFN BS O.FA fun A => mkFN BS O.FB fun B => mkFN BS O.FC fun C => mkFN BS O.FD fun D => k ⟨A, B, C, D, O.st, O.sc, BS, O.BR⟩
def fMN (w1 w2 : MD) (ND : Int) (bs es : List Nat) (b : Nat) : MD := mm MCu (if isw1 b then w1 else w2) (mn MCu (fO 336 (nlt bs b) (nlt es b) b ND))
def wMN (b0 e0 b1 e1 : Nat) (R : MD) (p h : Nat) (ri ep : List Int) (NC : Int) (k : MD → δ) : δ :=
  frM (mpl MCe ri) fun v => frM (mi MCe R v (rlo p h)) fun I => frM (fG 96 b1 e1 1 NC) fun g1 => frM (mm MCe g1 I) fun q => frM (madd (fG 96 b0 e0 0 NC) q) fun s => frM (cvM s) fun s => frM (mn MCu (madd (mpl MCu ep) s)) k
/-- all functions of a cell with their bounds; `tA`, `tB` = bits lost by the couplings -/
def datN (O : ON) (C : CI) (MK nK b0 nb : Nat) (k : List MD → List MD → Bool → δ) : δ :=
  frM (RM C.p C.h) fun R => frc (Nat.add C.p (Nat.div C.p C.h)) fun BR => ex0F MCd R fun l => exSF MCd O.st l fun xs =>
  famN O.BS BR MK O.FA xs (tn R.N) fun a ba ea oa => frI (rN 176 144 16 a) fun NA => famN O.BS BR MK O.FB xs (tn R.N) fun a bb eb ob => frI (rN 176 72 16 a) fun NB =>
  famN O.BS BR MK O.FC xs (tn R.N) fun NC bc ec oc =>
  tlMF C.inn C.t C.h C.yh nK C.ti fun tl =>
  (fun k' : List MD → Bool → δ => Nat.rec (motive := fun _ => δ) (k' [] true) (fun _ _ => famN O.BS BR MK O.FD xs (tn R.N) fun a bd ed od => frI (rN 176 336 16 a) fun ND => frI (rN 176 96 16 NC) fun Nw =>
     frM (mn MCu (fO 96 (nlt bc 2) (nlt ec 2) 2 Nw)) fun w1 => frM (mn MCu (fO 96 (nlt bc 3) (nlt ec 3) 3 Nw)) fun w2 => frML (mp (fMN w1 w2 ND bd ed) (io nb b0)) fun sl => k' sl od) nb) fun sl od =>
  frM (mn MCu (fO 144 (nlt ba 0) (nlt ea 0) 0 NA)) fun P0 => frM (mn MCu (fO 144 (nlt ba 1) (nlt ea 1) 1 NA)) fun P1 => frM (mn MCu (fO 72 (nlt bb 0) (nlt eb 0) 0 NB)) fun P2 =>
  wMN (nlt bc 0) (nlt ec 0) (nlt bc 1) (nlt ec 1) R C.p C.h C.ri C.ep NC fun W =>
  phMF P0 P1 P2 W (appM tl sl) fun ph =>
  frML (zp (fun s m => rnd 112 15 24 s.2 (mz (Int.ofNat s.1) m)) O.sc (app2 (mp (fun g => fO 144 (nlt ba g) (nlt ea g) g NA) (io 6 0)) (mp (fun g => fO 72 (nlt bb g) (nlt eb g) g NB) (io 3 0)))) fun gl => k ph gl (and oa (and ob (and oc od)))
def allB (f : MD → Bool) (l : List MD) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and (f a) ih) l
def bnd3 (BT B0 : Nat) (nK : Nat) (ph : List MD) : Bool := and (allB (fun a => and a.ok (Nat.ble a.B BT)) (tk 3 ph)) (and (allB (fun a => and a.ok (Nat.ble a.B B0)) (tk 3 (dp 3 ph))) (and (allB (fun a => and a.ok (Nat.ble a.B BT)) (tk nK (dp 6 ph))) (allB (fun a => and a.ok (Nat.ble a.B B0)) (dp nK (dp 6 ph)))))
/-- sums of the angular coefficients of a row -/
def rtl (M nK : Nat) (R : RW) : List Nat := zp (fun p n => Nat.add (Nat.mod p M) (Nat.mod n M)) (tk nK (dp 6 R.cp)) (tk nK (dp 6 R.cn))
/-- error budget, row by row: waves, fields, accumulators, sources -/
def budF (m N n nc q0 nK nC qa HN offH : Nat) (Vs : List Nat) (RE : List (List Nat)) (Rl : List RW) (bl er : List Nat) (ph gl : List MD) : Bool :=
  frL (mp (fun m : MD => m.d) ph) fun ds => frL (mp (fun m : MD => m.B) ph) fun Bs => frL (lstK nC fun a => (giS m a gl).d) fun dg => frL (mp (fun V => mS 112 HN (Nat.add V offH)) (tk nC Vs)) fun sg =>
  frc (sN (tk 3 ds)) fun d3 => frc (sN (tk nK (dp 6 ds))) fun dt => frL (tk nK (dp 6 ds)) fun dk => frL (dp nK (dp 6 ds)) fun dq =>
  frc (Nat.mul N (Nat.add (Nat.add d3 (sN (tk 3 Bs))) (Nat.mul 2 (Nat.add dt (sN (tk nK (dp 6 Bs))))))) fun EP => frL (zp Nat.mul sg dg) fun cs => frc (sN cs) fun cT => frc (Nat.add cT EP) fun cE =>
  frc (Nat.add (Nat.mul 17179869184 (Nat.add (Nat.add (Nat.mul 14 d3) (sN (tk 3 (dp 3 ds)))) (sN dq))) (Nat.add EP cT)) fun eW => frc (Nat.add (Nat.mul 34359738368 d3) (Nat.add EP cT)) fun eF =>
  andl (zp (fun (f : Nat → Bool) x => f x) (zp (fun (f : RW → Nat → Bool) x => f x) (zp (fun (i : Nat) (RE : List Nat) (R : RW) (e : Nat) => Nat.ble (Nat.add
     (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.add cE (Nat.mul 17179869184 (nlt dq (Nat.sub i (Nat.add n qa))))) (Bool.rec (motive := fun _ => Nat) cE eF (Nat.blt i n)) (Nat.blt i (Nat.add n qa))) (Nat.add (Nat.add eW (dtN RE dk)) (Nat.mul (nlt bl i) (nlt ds R.jb))) (Nat.blt i nc))
     (Bool.rec (motive := fun _ => Nat) 0 (sN (zp (fun a c => if alS m a = i then c else 0) (io nC 0) cs)) (Nat.blt i q0))) e) (io N 0) RE) Rl) er)
/-- a cell of the certificate -/
structure CN where
  C : CI
  bl : List Nat
  er : List Nat
  mg : List Nat
  BT : Nat
  bm : Nat
  near : Bool
  pd : PD
/-- constants of a sector used in every cell, computed once -/
structure KN where
  K : UK
  RT : List RW
  RF : List RW
  ET : List (List Nat)
  EF : List (List Nat)
  MK : Nat
  HN : Nat
  oH : Nat
  Kl : List Nat
  nK : Nat
  b0 : Nat
  nb : Nat
  q : Nat
  nC : Nat
def nCS (m : Nat) : Nat := if m = 0 then 9 else if m = 1 then 3 else 0
def mkKN (P : SP) (k : KN → δ) : δ :=
  mkUK P.N P.n P.AB fun K => RLA P true P.N 0 fun RT => RLA P false P.N 0 fun RF => frLL (mp (rtl K.M (2 * P.L + 1)) RT) fun ET => frLL (mp (rtl K.M (2 * P.L + 1)) RF) fun EF =>
  frc (Nat.sub (Nat.pow 2 4224) 1) fun MK => frc (mH 112 (27 * P.N)) fun HN => frc (Nat.sub HN (Nat.mul K.bb K.jN)) fun oH => frL (lstK P.n (KlS P.m P.L)) fun Kl =>
  frc (2 * P.L + 1) fun nK => frc (b0S P.m) fun b0 => frc (nbS P.m) fun nb => frc (qS P.m) fun q => frc (nCS P.m) fun nC => k ⟨K, RT, RF, ET, EF, MK, HN, oH, Kl, nK, b0, nb, q, nC⟩
/-- start values of the next cell: value at the inner end (`x = -1`) with offset -/
def nxF (Jm : Nat) (V : List Nat) : List Nat := mp (fun V => Nat.sub (ev0 112 Jm [0, 2, 4, 6, 8, 10, 12] V) (ev0 112 Jm [1, 3, 5, 7, 9, 11] V)) V
/-- one cell: data, generator, tests, next cell -/
def stepN (O : ON) (P : SP) (G : GC) (X : KN) (K Y : Nat) (D : CN) (S : List Nat) (k : List Nat → Bool) : Bool :=
  datN O D.C X.MK X.nK X.b0 X.nb fun ph gl o1 =>
  and (and o1 (and (Nat.ble (Nat.add D.C.p (Nat.div D.C.p D.C.h)) O.BR) (and (bnd3 D.BT P.B0 X.nK ph) (and (allB (fun a => and a.ok (Nat.ble a.B P.KG)) gl)
    (and (Nat.ble 2 D.C.h) (and (Nat.ble D.C.h P.H) (and (Nat.ble (lenN D.C.ri) 24) (and (Nat.ble (lenN D.C.ti) 14) (and (Nat.ble (lenN D.C.ep) 24)
    (and (Nat.ble D.BT (Nat.pow 2 111)) (and (Nat.ble (lenN D.bl) P.nc) (and (allN (fun x => Nat.ble x D.bm) D.bl) (and (Nat.ble (2 ^ 34 * P.B0 + P.CM * D.BT + (P.km + D.bm * D.BT)) P.KA) (Nat.beq (lenN D.er) P.N))))))))))))))
  (and (Bool.rec (motive := fun _ => Bool) (and (Nat.beq D.C.yh Y) (penB P.m P.L K Y D.C (nlm ph 5) D.bl D.pd)) (nearB P.L Y D.C (nlm ph 5) D.pd) D.near)
  ((fun k' : List RW → List (List Nat) → Bool => Bool.rec (motive := fun _ => Bool) (k' X.RF X.EF) (k' X.RT X.ET) D.C.inn) fun Rl RE =>
  rowL P.BI Rl D.bl ph fun As =>
  frL (lstK X.q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a gl).N) (Int.ofNat P.C2))) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK X.q (fun a => tn (ia (if alS P.m a = i then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) else []) fun Gq =>
  frL (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) fun mg =>
  gnF G D.C.h X.Kl As Gb Gq mg S P.C2 P.cg fun V =>
  and (Nat.beq (lenN V) P.N) (and (budF P.m P.N P.n P.nc P.q0 X.nK X.nC (qaS P.m) X.HN X.oH (dp P.n V) RE Rl D.bl D.er ph gl)
    (and (ucvF X.K D.C.h P.N P.n P.C2 P.cg X.q X.Kl V Gb Gq As D.er) (k V)))))
end PU
end
'''
open('NF.lean','w').write(o)
