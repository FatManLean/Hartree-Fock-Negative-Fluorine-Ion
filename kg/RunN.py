import sys
M=sys.argv[1] if len(sys.argv)>1 else 'OPN'
r=open('/home/claude/kg/RunT.lean').read()
h=r[:r.index("noncomputable section")].replace("import OPX","import "+M).replace("import TF","import NF").replace("runt.log","runn.log")
u=r[r.index("def upk"):r.index("def prof")]
o=h+'''noncomputable section
def pk (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.lor a (Nat.shiftLeft ih 160000)) l
def b2 (b : Bool) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 b
def bits (l : List Bool) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (b2 a) (Nat.mul 2 ih)) l
/-- diagnosis: flags and the next start values -/
def PU.stD (O : ON) (P : SP) (G : GC) (X : KN) (D : CN) (S : List Nat) : Nat :=
  datN O D.C X.MK X.nK X.b0 X.nb fun ph gl o1 =>
  ((fun k' : List RW → List (List Nat) → Nat => Bool.rec (motive := fun _ => Nat) (k' X.RF X.EF) (k' X.RT X.ET) D.C.inn) fun Rl RE =>
  rowL P.BI Rl D.bl ph fun As =>
  frL (lstK X.q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a gl).N) (Int.ofNat P.C2))) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK X.q (fun a => tn (ia (if alS P.m a = i then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) else []) fun Gq =>
  frL (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) fun mg =>
  gnF G D.C.h X.Kl As Gb Gq mg S P.C2 P.cg fun V =>
  frc (bits [budF P.m P.N P.n P.nc P.q0 X.nK X.nC (qaS P.m) X.HN X.oH (dp P.n V) RE Rl D.bl D.er ph gl, ucvF X.K D.C.h P.N P.n P.C2 P.cg X.q X.Kl V Gb Gq As D.er, o1, Nat.ble (Nat.add D.C.p (Nat.div D.C.p D.C.h)) O.BR, bnd3 D.BT P.B0 X.nK ph, allB (fun a => and a.ok (Nat.ble a.B P.KG)) gl,
    Nat.ble 2 D.C.h, Nat.ble D.C.h P.H, Nat.ble (lenN D.C.ri) 24, Nat.ble (lenN D.C.ti) 14, Nat.ble (lenN D.C.ep) 24, Nat.ble D.BT (Nat.pow 2 111), Nat.ble (lenN D.bl) P.nc, allN (fun x => Nat.ble x D.bm) D.bl, Nat.ble (2 ^ 34 * P.B0 + P.CM * D.BT + (P.km + D.bm * D.BT)) P.KA, Nat.beq (lenN D.er) P.N, Nat.beq (lenN V) P.N, Bool.rec (motive := fun _ => Bool) (and (Nat.beq D.C.yh PU.Ych) (penB P.m P.L 4096 PU.Ych D.C (nlm ph 5) D.bl D.pd)) (nearB P.L PU.Ych D.C (nlm ph 5) D.pd) D.near]) fun f =>
  pk (f :: nxF G.Jm V))
end
'''+u+'''def run : CoreM Unit := do
  let P := mkConst ``PU.PP; let G ← wh (mkConst ``PU.GG); let N := natv (← fN (fld ``PU.SP.N P))
  let c0 ← cpu
  let X ← wh (mkApp2 (mkConst ``PU.mkKN [1]) (mkConst ``PU.KN) P |> fun _ => mkApp3 (mkConst ``PU.mkKN [1]) (mkConst ``PU.KN) P (mkLambda `x .default (mkConst ``PU.KN) (mkBVar 0)))
  lg s!"constants of the sector {((← cpu)-c0)/1000} ms"
  let c0 ← cpu
  let mkO (n : Name) : CoreM Expr := wh (mkApp3 (mkConst ``PU.mkON [1]) (mkConst ``PU.ON) (mkConst n) (mkLambda `x .default (mkConst ``PU.ON) (mkBVar 0)))
  let O1 ← mkO ``PU.OP1; let O0 ← mkO ``PU.OP0
  lg s!"operator {((← cpu)-c0)/1000} ms"
  let nHi := natv (← fN (mkConst ``PU.nHi))
  let mut cs ← wh (mkConst ``PU.cells); let mut S := mkL tN (← fL fN (mkConst ``PU.S00)); let mut i := 0; let mut tot := 0; let mut bad := 0
  while cs.getAppFn.isConstOf ``List.cons do
    let D ← wh cs.appFn!.appArg!; cs ← wh cs.appArg!
    let c1 ← cpu
    let v := upk (natv (← fN (mkAppN (mkConst ``PU.stD) #[if i < nHi then O1 else O0, P, G, X, D, S]))) (N+1)
    let t := (← cpu) - c1; tot := tot + t
    let f := natv v[0]!; if f != 2^18-1 then bad := bad + 1
    lg s!"cell {i} {t/1000} ms flags {(List.range 18).map fun k => if f.testBit k then 1 else 0}"
    S := mkL tN (v.extract 1 (N+1)); i := i + 1
  lg s!"cells {i} not passed {bad} time {tot/1000} ms"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM run
'''
open('/home/claude/kg/RunN.lean','w').write(o)
