o='''import GF
set_option linter.unusedVariables false
set_option maxRecDepth 100000
noncomputable section
namespace PU
open PK
universe w
variable {δ : Type w}
/-- forced value; the lowest 64 bits hold the remainder modulo a prime, so that different numbers have different marks -/
def frH (n : Nat) (f : Nat → δ) : δ := frc (Nat.lor (Nat.shiftLeft n 64) (Nat.mod n 18446744073709551557)) fun m => f (Nat.shiftRight m 64)
def frHL (l : List Nat) (f : List Nat → δ) : δ := List.rec (motive := fun _ => (List Nat → δ) → δ) (fun f => f []) (fun a _ ih f => frH a fun a => ih fun l => f (a :: l)) l f
/-- constants of a sector -/
structure UK where
  c : UC
  k : Nat
  u : Nat
  M : Nat
  jN : Nat
  jn : Nat
  bb : Nat
  C : Nat
  F : Nat
  PC : Nat
  Hn : Nat
  Hk : Nat
  h1 : Nat
  Wn : Nat
  bd : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  dq : Nat
  w1 : Nat
  w2 : Nat
  uk : Nat
def mkUK (N n AB : Nat) (f : UK → δ) : δ :=
  (fun c => frc (Nat.sub N n) fun k => frc c.u fun u => frH c.M fun M => frH (c.jn N) fun jN => frH (c.jn n) fun jn => frc c.bb fun bb => frH c.C fun C => frc c.F fun F => frH (PU.PC c) fun PC => frH (c.H n) fun Hn => frH (c.H k) fun Hk => frc c.h1 fun h1 => frc c.Wn fun Wn => frH (bad c) fun bd =>
   frH (bmk c 0) fun m0 => frH (bmk c 1) fun m1 => frH (bmk c 2) fun m2 => frH (bmk c 3) fun m3 => frc (dq0 c) fun dq => frc (Nat.sub (Nat.pow 2 c.w) 1) fun w1 => frc (Nat.pow 2 c.w) fun w2 => frc (Nat.mul u n) fun uk => f ⟨c, k, u, M, jN, jn, bb, C, F, PC, Hn, Hk, h1, Wn, bd, m0, m1, m2, m3, dq, w1, w2, uk⟩) (cuS N n AB 0)
def asF (h1 w1 H Mx : Nat) : Nat := Nat.mod (Nat.sub (Nat.add (Nat.mul 2 (Nat.land Mx (Nat.mul (Nat.div (Nat.land Mx H) h1) (Nat.sub h1 1)))) H) Mx) w1
/-- test of one row -/
def rtF (K : UK) (lo hi x i er : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.add (asF K.h1 K.w1 K.Hn lo) (asF K.h1 K.w1 K.Hk hi)) er) K.w2)
    (Nat.mul 2 (Nat.mod (Nat.div x (Nat.pow 2 (Nat.mul 112 (Nat.mul 27 i)))) K.w2))
def ucvF (K : UK) (h N n : Nat) (C2 cg q : Nat) (Kl Vr Gb : List Nat) (Gq : List (List Nat)) (As er : List Nat) : Bool :=
  frc K.k fun k => frc K.u fun u => frc K.M fun M => frc K.jN fun jN => frc K.bb fun bb => frc K.C fun C => frc K.F fun F => frc K.PC fun PC => frc K.Wn fun Wn => frc K.uk fun uk => frc (Nat.add h K.w2) fun hX =>
  and ((fun L => and (Nat.ble (Nat.succ L) (Nat.pow 2 (Nat.mul u N))) (Nat.beq (Nat.land L K.bd) 0)) (orl Vr 0))
  (frHL (dp n Vr) fun Vs => frH (Nat.mul bb jN) fun bN =>
   frc (Nat.mul C2 (Nat.mul q bb)) fun c2 => frH (Nat.mul (Nat.mul q cg) bN) fun c4 => frc (Nat.mul bb (sN Gb)) fun c1 => frH (Nat.mul cg (sN Vs)) fun c3 =>
   frHL (zp ap1 (zp (ahi c2 c4 Vs) As (dl (pl q) u M (pd q Gb) (mp (fun V => Nat.shiftRight V uk) Vr))) Gq) fun X =>
   frHL (zp (fun V g => Nat.add (Nat.add (Nat.mul C2 (Nat.mod (Nat.shiftRight V uk) M)) c1) (oc g (Nat.add (Nat.mul bN (sN g)) c3))) Vr Gq) fun Y =>
   and (andl (zp (fun x y => Nat.ble y x) X Y))
   (frHL (zp Nat.sub X Y) fun A0 =>
    frHL (zp (fun K V => Nat.sub (Nat.add C (Nat.mul K bN)) (Nat.mul K V)) Kl (tk n Vr)) fun B =>
    frHL (mp (fun V => Nat.mod V Wn) Vr) fun A =>
    frHL (dl (pl n) u M (pd n B) A) fun T =>
    frH (Nat.add (Nat.add K.c.AB (Nat.mul F (Nat.add (Nat.mul hX (Nat.mul K.dq jN)) (Nat.mul bb K.jn)))) (Nat.mul bb (sN B))) fun qc =>
    frHL (mp (fun V => Nat.shiftRight (Nat.add (Nat.add (Nat.land V K.m0) (Nat.mul 2 (Nat.land V K.m1))) (Nat.add (Nat.mul 4 (Nat.land V K.m2)) (Nat.mul 8 (Nat.land V K.m3)))) 112) Vr) fun Dr =>
    and (andl (zp Nat.beq (tl (pl N) u M (pd N Vr) (mp (fun i => Nat.mul i u) (io N 0))) Vr))
    (and (tst (fun R i e => frH (Nat.mod R Wn) fun lo => frH (Nat.div R Wn) fun hi => rtF K lo hi lo i e)
        (rl (fun Ab D V a T => Nat.sub (Nat.add (Nat.add PC Ab) (Nat.add (Nat.mul F (Nat.add (Nat.mul hX D) (Nat.mod V Wn))) T)) (Nat.add (Nat.mul C (Nat.mod a M)) qc)) (tk n A0) (tk n Dr) (tk n Vr) (tk n A) (tk n T)) (io n 0) (tk n er))
     (frH (Nat.add PC (Nat.mul F bN)) fun PC2 => tst (fun R i e => frH (Nat.mod R Wn) fun lo => frH (Nat.div R Wn) fun hi => rtF K lo hi hi i e)
        (rl (fun Ab D V a T => Nat.sub (Nat.add (Nat.add PC2 Ab) (Nat.add (Nat.mul F (Nat.add (Nat.mul hX D) (Nat.mod V Wn))) T)) (Nat.add (Nat.add (Nat.mul C (Nat.mod a M)) (Nat.mul F V)) qc)) (dp n A0) (dp n Dr) (dp n Vr) (dp n A) (dp n T)) (io k 0) (dp n er)))))
/-- bounds of the data of a cell -/
def okF (C : CI) (O : OD) (nK b0 nb B0 BT d0 KG DG : Nat) (xs ph gl : List MD) : Bool :=
  and (Nat.ble (Nat.add C.p (Nat.div C.p C.h)) O.BR) (and (allm O.BE O.dE xs O.FA.ix) (and (allm O.BE O.dE xs O.FB.ix) (and (allm O.BE O.dE xs O.FC.ix) (and (allm O.BE O.dE xs O.FD.ix)
    (and (allm BT d0 ph (0 :: 1 :: 2 :: io nK 6)) (and (allm B0 d0 ph (3 :: 4 :: 5 :: io nb (6 + nK))) (allm KG DG gl (io 9 0))))))))
end PU
end
'''
open('TF.lean','w').write(o)
