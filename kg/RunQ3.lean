import Lean
import OPN_b
import NF
set_option linter.unusedVariables false
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/runn.log" .append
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
def PU.pt (O : ON) (P : SP) (X : KN) (D : CN) (j : Nat) : Nat := frM (RM D.C.p D.C.h) fun R => frc (Nat.add D.C.p (Nat.div D.C.p D.C.h)) fun BR => ex0F MCd R fun l => exSF MCd O.st l fun xs => famN O.BS BR X.MK O.FC xs (tn R.N) fun NC bc ec oc =>
  frM (mpl MCe D.C.ri) fun v => frM (mi MCe R v (rlo D.C.p D.C.h)) fun I => nlt (app ec (app bc [I.B, I.d])) j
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
  let mut cs ← wh (mkConst ``PU.cells); let mut i := 0
  while cs.getAppFn.isConstOf ``List.cons do
    let D ← wh cs.appFn!.appArg!; cs ← wh cs.appArg!
    if i % 4 == 0 && i ≥ 44 then
      let mut l := []
      for j in [0:10] do l := natv (← fN (mkAppN (mkConst ``PU.pt) #[if i < nHi then O1 else O0, P, X, D, mkRawNatLit j])) :: l
      let l' := l.reverse
      lg s!"qq cell {i} e {(l'[0:4].toArray.map Nat.log2)} b {(l'[4:8].toArray.map Nat.log2)} I.B {l'[8]!.log2} I.d {l'[9]!.log2}"
    i := i + 1
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM run
