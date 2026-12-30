import Lean
import OPX
import TF
set_option linter.unusedVariables false
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/runu.log" .append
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
def PU.mgX (P : SP) (m : List Nat) : List Nat := zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) m
def tnZ (z : Int) (c : Nat) : Nat := tn (ia z (Int.ofNat c))
/-- the pieces of the test, one bit each (diagnosis) -/
def b2 (b : Bool) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 b
def bits (l : List Bool) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (b2 a) (Nat.mul 2 ih)) l
def PU.st1 (O : OD) (P : SP) (D : CD) (Rl : List RW) (K : UK) (G : GC) (S mg : List Nat) (k : List Nat → List Nat → List Nat → List (List Nat) → List MD → List MD → List MD → Nat) : Nat :=
  frc (2 * P.L + 1) fun nK => frc P.m fun m => frc (b0S m) fun b0 => frc (nbS m) fun nb => frc (qS m) fun q => frc P.C2 fun C2 => frc P.cg fun cg => frc P.BI fun BI => datF O D.C nK b0 nb fun xs ph gl =>
  rowL BI Rl D.bl ph fun As =>
  frL (lstK q fun a => tnZ (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS m a)))) (giS m a gl).N) C2) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK q (fun a => tnZ (if alS m a = i then (giS m a gl).N else 0) cg) else []) fun Gq => k As As Gb Gq xs ph gl
def PU.v0 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) (j : Nat) : Nat := RLA P true 1 0 fun Rl => mkUK P.N P.n P.AB fun K => PU.st1 O P D Rl K G S mg fun As _ Gb Gq xs ph gl => nlt (app (mp (fun m : MD => m.B) gl) (app (mp (fun m : MD => m.d) gl) (app (mp (fun m : MD => m.d) ph) (app (mp (fun m : MD => m.B) ph) [D.DA, D.er.headD 0, P.DG, P.KG, D.BT, P.B0])))) j
end
def upk (n k : Nat) : Array Expr := ((List.range k).map fun i => mkRawNatLit ((n >>> (160000*i)) &&& (2^160000 - 1))).toArray
def fP (k : Nat) (e : Expr) : CoreM Expr := do return mkL (mkConst ``Nat) (upk (match (← fN (mkApp (mkConst ``pk) e)) with | .lit (.natVal n) => n | _ => 0) k)
def fld (s : Name) (e : Expr) : Expr := mkApp (mkConst s) e
def boolT (e : Expr) : Bool := e.isConstOf ``Bool.true
def prof : CoreM Unit := do
  let P := mkConst ``PU.PP; let G ← wh (mkConst ``PU.GG)
  let cs ← wh (mkConst ``PU.cells); let D := cs.appFn!.appArg!
  let mut l := #[]
  for j in [0:94] do
    l := l.push (natv (← fN (mkAppN (mkConst ``PU.v0) #[mkConst ``PU.OP1, P, D, G, mkConst ``PU.S00, mkConst ``PU.S00, mkRawNatLit j])))
  lg s!"gl.B {l[0:9]} {(l[0:9].toArray.map Nat.log2)}\ngl.d {l[9:18]}\n {l[18:]}"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM prof
