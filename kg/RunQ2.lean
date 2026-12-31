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
def PU.pt (O : ON) (P : SP) (X : KN) (D : CN) (j : Nat) : Nat := datN O D.C X.MK X.nK X.b0 X.nb fun ph gl o1 => 
  (fun m5 : MD => (fun E : MD => nlt [bits [linB m5 D.pd, allN (Nat.ble 1) D.bl, Nat.beq (lenN D.bl) (P.L + 1 - P.m), Nat.ble 1 D.pd.Gn, sideB D.C, Nat.blt (qQ D.C) (Nat.pow 2 44), Nat.blt (vV D.C) (Nat.pow 2 44), Nat.ble 2 D.C.h, Nat.beq (lsB D.pd.ds (P.L + 2 - P.m)) 4096,
    Nat.ble (sgF PU.Ych (vV D.C) (qQ D.C) P.L D.bl P.m (tgB (qQ D.C) D.pd.ds (P.L + 2 - P.m)) 0) D.pd.Gn, Nat.beq D.C.yh PU.Ych], E.B, E.d, D.pd.cc, m5.B, m5.d, b2 E.ok] j) (mn MCu (madd m5 (mpl MCu (ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat (Nat.add D.pd.un D.pd.cc))) :: ia (Int.ofNat (Nat.pow 2 50)) (ineg (Int.ofNat D.pd.vn)) :: []))))) (nlm ph 5)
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
      for j in [0:7] do l := natv (← fN (mkAppN (mkConst ``PU.pt) #[if i < nHi then O1 else O0, P, X, D, mkRawNatLit j])) :: l
      let l' := l.reverse
      lg s!"cell {i} flags {(List.range 11).map fun k => if l'[0]!.testBit k then 1 else 0} E.B {l'[1]!} E.d {l'[2]!} cc {l'[3]!} phi5 B {l'[4]!} d {l'[5]!} ok {l'[6]!}"
    i := i + 1
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM run
