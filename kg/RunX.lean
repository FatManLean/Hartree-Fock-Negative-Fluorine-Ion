import Lean
import OPN
import NF
set_option linter.unusedVariables false
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/runx.log" .append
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
def PU.stD (O : OD) (P : SP) (G : GC) (X : KN) (D : CN) (S : List Nat) : Nat :=
  datN O D.C D.tA D.tB X.MK X.J1 X.nK X.b0 X.nb fun ph gl o1 =>
  ((fun k' : List RW → List (List Nat) → Nat => Bool.rec (motive := fun _ => Nat) (k' X.RF X.EF) (k' X.RT X.ET) D.C.inn) fun Rl RE =>
  rowL P.BI Rl D.bl ph fun As =>
  frL (lstK X.q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a gl).N) (Int.ofNat P.C2))) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK X.q (fun a => tn (ia (if alS P.m a = i then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) else []) fun Gq =>
  frL (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) fun mg =>
  gnF G D.C.h X.Kl As Gb Gq mg S P.C2 P.cg fun V =>
  frc (bits [budF P.m P.N P.n P.q0 X.nK X.nC X.HN X.oH (dp P.n V) RE Rl D.bl D.er ph gl, ucvF X.K D.C.h P.N P.n P.C2 P.cg X.q X.Kl V Gb Gq As D.er, o1, Nat.ble (Nat.add D.C.p (Nat.div D.C.p D.C.h)) O.BR, bnd3 D.BT P.B0 X.nK ph, allB (fun a => and a.ok (Nat.ble a.B P.KG)) gl,
    Nat.ble 2 D.C.h, Nat.ble D.C.h P.H, Nat.ble (lenN D.C.ri) 24, Nat.ble (lenN D.C.ti) 14, Nat.ble (lenN D.C.ep) 24, Nat.ble D.BT (Nat.pow 2 111), Nat.ble (lenN D.bl) P.nc, allN (fun x => Nat.ble x D.bm) D.bl, Nat.ble (2 ^ 34 * P.B0 + P.CM * D.BT + (P.km + D.bm * D.BT)) P.KA, Nat.beq (lenN D.er) P.N, Nat.beq (lenN V) P.N]) fun f =>
  pk (f :: nxF G.Jm V))
def PU.nx (O : OD) (D : CN) (X : KN) : Nat := frM (RM D.C.p D.C.h) fun R => frc (Nat.add D.C.p (Nat.div D.C.p D.C.h)) fun BR => ex0F MCd R fun l => exSF MCd O.st l fun xs =>
  famF O.BS BR X.MK X.J1 6 44 O.FA xs R.N fun a ba ea oa => frI (rN 176 144 16 a) fun NA => famF O.BS BR X.MK X.J1 3 44 O.FB xs R.N fun a bb eb ob => frI (rN 176 72 16 a) fun NB =>
   Nat.add (tn (ia NA (Int.ofNat (Nat.div (Nat.pow 2 (176*144)) 2)))) (Nat.mul (Nat.pow 2 40000) (tn (ia NB (Int.ofNat (Nat.div (Nat.pow 2 (176*72)) 2)))))
end
def upk (n k : Nat) : Array Expr := ((List.range k).map fun i => mkRawNatLit ((n >>> (160000*i)) &&& (2^160000 - 1))).toArray
def fP (k : Nat) (e : Expr) : CoreM Expr := do return mkL (mkConst ``Nat) (upk (match (← fN (mkApp (mkConst ``pk) e)) with | .lit (.natVal n) => n | _ => 0) k)
def fld (s : Name) (e : Expr) : Expr := mkApp (mkConst s) e
def boolT (e : Expr) : Bool := e.isConstOf ``Bool.true
def dgs (x n : Nat) : List Int := Id.run do
  let mut y : Int := (x : Int) - 2^(176*n-1); let mut l := []
  for _ in [0:n] do
    let mut d := y % 2^176; if d ≥ 2^175 then d := d - 2^176
    l := d :: l; y := (y - d) / 2^176
  return l.reverse
def run : CoreM Unit := do
  let P := mkConst ``PU.PP
  let X ← wh (mkApp3 (mkConst ``PU.mkKN [1]) (mkConst ``PU.KN) P (mkLambda `x .default (mkConst ``PU.KN) (mkBVar 0)))
  let nHi := natv (← fN (mkConst ``PU.nHi))
  let mut cs ← wh (mkConst ``PU.cells); let mut i := 0
  while cs.getAppFn.isConstOf ``List.cons do
    let D ← wh cs.appFn!.appArg!; cs ← wh cs.appArg!
    if i % 6 == 0 then
      let v := natv (← fN (mkApp3 (mkConst ``PU.nx) (mkConst (if i < nHi then ``PU.OP1 else ``PU.OP0)) D X))
      let a := (dgs (v % 2^40000) 144).toArray; let b := (dgs (v / 2^40000) 72).toArray
      let hi (a : Array Int) (g : Nat) : Nat := (List.range 9).foldl (fun m k => max m a[24*g+15+k]!.natAbs) 0
      lg s!"cell {i} high digits A {(List.range 6).map (hi a)} B {(List.range 3).map (hi b)}"
    i := i + 1
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM run
