import Lean
import OPN_d
import NF
set_option linter.unusedVariables false
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/rund.log" .append
  h.putStrLn s
  h.flush
def cpu : IO Nat := do
  let s ← IO.FS.readFile "/proc/thread-self/schedstat"
  return ((s.splitOn " ")[0]!).toNat! / 1000
def wh (e : Expr) : CoreM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok e => return e
  | .error _ => throwError "whnf error"
partial def fN (e : Expr) : CoreM Expr := do
  let e ← wh e
  match e with
  | .lit _ => return e
  | _ => match e.getAppFn.constName?, e.getAppNumArgs with
    | some ``Nat.zero, _ => return mkRawNatLit 0
    | some ``Nat.succ, _ => let a ← fN e.appArg!; match a with | .lit (.natVal n) => return mkRawNatLit (n+1) | _ => throwError "succ"
    | _, _ => throwError "not a number {e.getAppFn}"
partial def fI (e : Expr) : CoreM Expr := do
  let e ← wh e
  return mkApp e.appFn! (← fN e.appArg!)
partial def fL (f : Expr → CoreM Expr) (e : Expr) : CoreM (Array Expr) := do
  let mut e ← wh e; let mut a := #[]
  while e.getAppFn.isConstOf ``List.cons do
    a := a.push (← f e.appFn!.appArg!); e ← wh e.appArg!
  return a
def mkL (ty : Expr) (a : Array Expr) : Expr := a.foldr (fun x l => mkApp3 (mkConst ``List.cons [0]) ty x l) (mkApp (mkConst ``List.nil [0]) ty)
def tN := mkConst ``Nat
def tLN := mkApp (mkConst ``List [0]) tN
def natv : Expr → Nat | .lit (.natVal n) => n | _ => 0
noncomputable section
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
def PU.budV (m N n nc q0 nK nC qa HN offH : Nat) (Vs : List Nat) (RE : List (List Nat)) (Rl : List RW) (bl er : List Nat) (ph gl : List MD) : List Nat :=
  frL (mp (fun m : MD => m.d) ph) fun ds => frL (mp (fun m : MD => m.B) ph) fun Bs => frL (lstK nC fun a => (giS m a gl).d) fun dg => frL (mp (fun V => mS 112 HN (Nat.add V offH)) (tk nC Vs)) fun sg =>
  frc (sN (tk 3 ds)) fun d3 => frc (sN (tk nK (dp 6 ds))) fun dt => frL (tk nK (dp 6 ds)) fun dk => frL (dp nK (dp 6 ds)) fun dq =>
  frc (Nat.mul N (Nat.add (Nat.add d3 (sN (tk 3 Bs))) (Nat.mul 2 (Nat.add dt (sN (tk nK (dp 6 Bs))))))) fun EP => frL (zp Nat.mul sg dg) fun cs => frc (sN cs) fun cT => frc (Nat.add cT EP) fun cE =>
  frc (Nat.add (Nat.mul 17179869184 (Nat.add (Nat.add (Nat.mul 14 d3) (sN (tk 3 (dp 3 ds)))) (sN dq))) (Nat.add EP cT)) fun eW => frc (Nat.add (Nat.mul 34359738368 d3) (Nat.add EP cT)) fun eF =>
  (zp (fun (f : Nat → Nat) x => f x) (zp (fun (f : RW → Nat → Nat) x => f x) (zp (fun (i : Nat) (RE : List Nat) (R : RW) (e : Nat) => Nat.div (Nat.mul 1000 (Nat.add
     (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Nat.add cE (Nat.mul 17179869184 (nlt dq (Nat.sub i (Nat.add n qa))))) (Bool.rec (motive := fun _ => Nat) cE eF (Nat.blt i n)) (Nat.blt i (Nat.add n qa))) (Nat.add (Nat.add eW (dtN RE dk)) (Nat.mul (nlt bl i) (nlt ds R.jb))) (Nat.blt i nc))
     (Bool.rec (motive := fun _ => Nat) 0 (sN (zp (fun a c => if alS m a = i then c else 0) (io nC 0) cs)) (Nat.blt i q0)))) e) (io N 0) RE) Rl) er)
/-- diagnosis: flags and the next start values -/
def PU.stB (O : ON) (P : SP) (G : GC) (X : KN) (D : CN) (S : List Nat) : List Nat :=
  datN O D.C X.MK X.nK X.b0 X.nb fun ph gl o1 =>
  ((fun k' : List RW → List (List Nat) → List Nat => Bool.rec (motive := fun _ => List Nat) (k' X.RF X.EF) (k' X.RT X.ET) D.C.inn) fun Rl RE =>
  rowL P.BI Rl D.bl ph fun As =>
  frL (lstK X.q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a gl).N) (Int.ofNat P.C2))) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK X.q (fun a => tn (ia (if alS P.m a = i then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) else []) fun Gq =>
  frL (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) fun mg =>
  gnF G D.C.h X.Kl As Gb Gq mg S P.C2 P.cg fun V =>
  app (PU.budV P.m P.N P.n P.nc P.q0 X.nK X.nC (qaS P.m) X.HN X.oH (dp P.n V) RE Rl D.bl D.er ph gl) (app (mp (fun m : MD => m.d) ph) (app (mp (fun m : MD => m.d) gl) (app (mp (fun m : MD => m.B) ph) (app (mp (fun m : MD => b2 m.ok) ph) [D.BT, P.B0])))))
end
def upk (n k : Nat) : Array Expr := ((List.range k).map fun i => mkRawNatLit ((n >>> (160000*i)) &&& (2^160000 - 1))).toArray
def fP (k : Nat) (e : Expr) : CoreM Expr := do return mkL (mkConst ``Nat) (upk (match (← fN (mkApp (mkConst ``pk) e)) with | .lit (.natVal n) => n | _ => 0) k)
def fld (s : Name) (e : Expr) : Expr := mkApp (mkConst s) e
def boolT (e : Expr) : Bool := e.isConstOf ``Bool.true
def run : CoreM Unit := do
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
    if [33].contains i then
      let r := (← fL fN (mkAppN (mkConst ``PU.stB) #[if i < nHi then O1 else O0, P, G, X, D, S]))
      lg s!"cell {i} budget {r.map natv}"
    if i > 33 then return
    S := mkL tN (v.extract 1 (N+1)); i := i + 1
  lg s!"cells {i} not passed {bad} time {tot/1000} ms"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM run
