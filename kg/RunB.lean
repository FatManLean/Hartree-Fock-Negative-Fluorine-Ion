import Lean
import OPX
import GF
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/runb.log" .append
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
def PU.b0 (S : List Nat) (n : Nat) : Nat := frL S fun S => lenN S
def PU.b1 (S : List Nat) (n : Nat) : Nat := frL S fun S => frL S fun S => frL S fun S => frL S fun S => frL S fun S => frL S fun S => frL S fun S => frL S fun S => frL S fun S => frL S fun S => frL S fun S => lenN S
def PU.b2 (S : List Nat) (n : Nat) : Nat := frL S fun S => frL (mp (fun V => Nat.mul 2048 V) S) fun X => lenN X
def PU.b3 (S : List Nat) (n : Nat) : Nat := frL S fun S => frL (dl 28 3024 (Nat.sub (Nat.pow 2 3024) 1) S S) fun X => lenN X
def PU.b4 (S : List Nat) (n : Nat) : Nat := frL S fun S => frc (Nat.sub (Nat.pow 2 3024) 1) fun M => frL (dl 28 3024 M S S) fun X => lenN X
def PU.b5 (S : List Nat) (n : Nat) : Nat := frL S fun S => frc (Nat.sub (Nat.pow 2 3024) 1) fun M => frL (dl 28 3024 M S S) fun X => frL (dl 28 3024 M S X) fun X => lenN X
def PU.b6 (S : List Nat) (n : Nat) : Nat := frL S fun S => frL (mp (fun V => cf 0 GG.Jm V) S) fun X => lenN X
def PU.b7 (S : List Nat) (n : Nat) : Nat := frL S fun S => frL (mp (fun V => cf 0 GG.Jm V) S) fun X => frL (mp (fun V => cf 0 GG.Jm V) X) fun X => frL (mp (fun V => cf 0 GG.Jm V) X) fun X => frL (mp (fun V => cf 0 GG.Jm V) X) fun X => lenN X
def PU.mgX (P : SP) (m : List Nat) : List Nat := zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) m
def PU.nxX (P : SP) (Jm : Nat) (V : List Nat) : List Nat := mp (fun V => Nat.sub (ev0 112 Jm (io 7 0 |> mp (fun i => Nat.mul 2 i)) V) (ev0 112 Jm (io 6 0 |> mp (fun i => Nat.succ (Nat.mul 2 i))) V)) V
def PU.rwX (R : RW) : List Nat := R.P :: R.M :: R.sh :: R.jb :: []
end
def upk (n k : Nat) : Array Expr := ((List.range k).map fun i => mkRawNatLit ((n >>> (160000*i)) &&& (2^160000 - 1))).toArray
def fP (k : Nat) (e : Expr) : CoreM Expr := do return mkL (mkConst ``Nat) (upk (match (← fN (mkApp (mkConst ``pk) e)) with | .lit (.natVal n) => n | _ => 0) k)
def fld (s : Name) (e : Expr) : Expr := mkApp (mkConst s) e
def boolT (e : Expr) : Bool := e.isConstOf ``Bool.true

def prof : CoreM Unit := do
  let S := mkL tN (← fL fN (mkConst ``PU.S00))
  for t in [``PU.b0, ``PU.b1, ``PU.b2, ``PU.b3, ``PU.b4, ``PU.b5, ``PU.b6, ``PU.b7] do
    let c0 ← cpu; let v := natv (← fN (mkApp2 (mkConst t) S (mkRawNatLit 1))); lg s!"{t} {((← cpu)-c0)} us, {v}"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM prof
