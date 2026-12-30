r=open('/home/claude/kg/RunG.lean').read()
r=r.replace("import GF","import TF")
a=r.index("def PU.asY");
r=r[:a]+'''def tnZ (z : Int) (c : Nat) : Nat := tn (ia z (Int.ofNat c))
/-- the pieces of the test, one bit each (diagnosis) -/
def b2 (b : Bool) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 b
def bits (l : List Bool) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (b2 a) (Nat.mul 2 ih)) l
def PU.st1 (O : OD) (P : SP) (D : CD) (Rl : List RW) (K : UK) (G : GC) (S mg : List Nat) (k : List Nat → List Nat → List Nat → List (List Nat) → List MD → List MD → List MD → Nat) : Nat :=
  frc (2 * P.L + 1) fun nK => frc P.m fun m => frc (b0S m) fun b0 => frc (nbS m) fun nb => frc (qS m) fun q => frc P.C2 fun C2 => frc P.cg fun cg => frc P.BI fun BI => datF O D.C nK b0 nb fun xs ph gl =>
  rowL BI Rl D.bl ph fun As =>
  frL (lstK q fun a => tnZ (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS m a)))) (giS m a gl).N) C2) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK q (fun a => tnZ (if alS m a = i then (giS m a gl).N else 0) cg) else []) fun Gq => k As As Gb Gq xs ph gl
end
'''+r[r.index("def upk"):]
a=r.index("def run");
r=r[:a].replace("rung.log","runt.log")+'''def prof : CoreM Unit := do
  let P := mkConst ``PU.PP; let G ← wh (mkConst ``PU.GG); let N := natv (← fN (fld ``PU.SP.N P))
  let cs ← wh (mkConst ``PU.cells); let ms ← wh (mkConst ``PU.mgsL); let D := cs.appFn!.appArg!; let mg := ms.appFn!.appArg!
  let S := mkL tN (← fL fN (mkConst ``PU.S00))
  let mg ← fP N (mkApp2 (mkConst ``PU.mgX) P mg)
  for t in [TS] do
    let c0 ← cpu
    let v := natv (← fN (mkAppN (mkConst t) #[mkConst ``PU.OP1, P, D, G, S, mg]))
    lg s!"{t} {((← cpu)-c0)/1000} ms, {v}"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM prof
'''
defs='''def PU.mgX (P : SP) (m : List Nat) : List Nat := zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) m
def PU.t0 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) : Nat := mkUK P.N P.n P.AB fun K => K.k
def PU.t1 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) : Nat := RLA P true P.N 0 fun Rl => List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) Rl
def PU.t2 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) : Nat := mkUK P.N P.n P.AB fun K => RLA P true P.N 0 fun Rl => PU.st1 O P D Rl K G S mg fun As _ Gb Gq xs ph gl => lenN As
def PU.t3 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) : Nat := mkUK P.N P.n P.AB fun K => RLA P true P.N 0 fun Rl => PU.st1 O P D Rl K G S mg fun As _ Gb Gq xs ph gl =>
  bits [Nat.ble (Nat.add D.C.p (Nat.div D.C.p D.C.h)) O.BR, allm O.BE O.dE xs O.FA.ix, allm O.BE O.dE xs O.FB.ix, allm O.BE O.dE xs O.FC.ix, allm O.BE O.dE xs O.FD.ix, allm D.BT P.d0 ph (0 :: 1 :: 2 :: io (2*P.L+1) 6), allm P.B0 P.d0 ph (3 :: 4 :: 5 :: io (nbS P.m) (6 + (2*P.L+1))), allm P.KG P.DG gl (io 9 0),
   Nat.ble 2 D.C.h, Nat.ble D.C.h P.H, Nat.ble (lenN D.C.ri) 24, Nat.ble (lenN D.C.ti) 14, Nat.ble (lenN D.C.ep) 24, Nat.ble D.BT (Nat.pow 2 111), Nat.ble (lenN D.bl) P.nc, allN (fun x => Nat.ble x D.bm) D.bl,
   Nat.ble (2 ^ 34 * P.B0 + P.CM * D.BT + (P.km + D.bm * D.BT)) P.KA, Nat.ble (2 ^ 34 * P.d0 + P.CM * P.d0 + (3 + (2 * P.L + 1) * 2) * (D.BT + P.d0) + D.bm * P.d0) D.DA, Nat.beq (lenN D.er) P.N, allN (Nat.ble (P.N * (D.DA + 13 * 2 ^ 40 * (qS P.m * P.DG + qS P.m * P.DG)))) D.er]
def PU.t4 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) : Nat := mkUK P.N P.n P.AB fun K => RLA P true P.N 0 fun Rl => PU.st1 O P D Rl K G S mg fun As _ Gb Gq xs ph gl => gnF G D.C.h (lstK P.n (KlS P.m P.L)) As Gb Gq mg S P.C2 P.cg fun V => lenN V
def PU.t5 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) : Nat := mkUK P.N P.n P.AB fun K => RLA P true P.N 0 fun Rl => PU.st1 O P D Rl K G S mg fun As _ Gb Gq xs ph gl => gnF G D.C.h (lstK P.n (KlS P.m P.L)) As Gb Gq mg S P.C2 P.cg fun V => b2 (ucvF K D.C.h P.N P.n P.C2 P.cg (qS P.m) (lstK P.n (KlS P.m P.L)) V Gb Gq As D.er)
'''
r=r.replace("def tnZ",defs.split("def PU.t0")[0]+"def tnZ").replace("k As As Gb Gq xs ph gl\nend","k As As Gb Gq xs ph gl\ndef PU.t0"+defs.split("def PU.t0")[1]+"end").replace("TS","``PU.t0, ``PU.t1, ``PU.t2, ``PU.t3, ``PU.t4, ``PU.t5")
r=r.replace("import Lean\n","import Lean\nset_option linter.unusedVariables false\n") if False else r.replace("open Lean Meta","set_option linter.unusedVariables false\nopen Lean Meta",1)
open('/home/claude/kg/RunT.lean','w').write(r)
