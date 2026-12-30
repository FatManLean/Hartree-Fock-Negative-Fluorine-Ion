import Lean
import OPX
import KF
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/runp.log" .append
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
def PU.asY (O : OD) (P : SP) (D : CD) (Rl : List RW) : Nat := datF O D.C (2 * P.L + 1) (b0S P.m) (nbS P.m) fun xs ph gl => rowL P.BI Rl D.bl ph fun As =>
  frL (lstK (qS P.m) fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS P.m a)))) (giS P.m a gl).N) (Int.ofNat P.C2))) fun Gb => frL (lstK (qS P.m) fun a => tn (ia (if alS P.m a = 0 then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) fun G0 =>
  frL (lstK (qS P.m) fun a => tn (ia (if alS P.m a = 1 then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) fun G1 => pk (app As (app Gb (app G0 G1)))
def PU.t1 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => R.B
def PU.t2 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => ex0F MCd R fun l => (nlm l 0).B
def PU.t3 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs => (nlm xs 0).B
def PU.t4 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs => frL (mp (fun i => ebn O.BS (nlm xs i)) O.FB.ix) fun Es => lenN Es
def PU.t5 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs => FLF 176 60 44 O.BS O.FB xs R.N fun a => 5
def PU.t6 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs => FLF 176 60 44 O.BS O.FA xs R.N fun a => 6
def PU.t7 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs => FLF 176 60 44 O.BS O.FC xs R.N fun a => 7
def PU.t8 (O : OD) (C : CI) : Nat := frM (RM C.p C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs => FLF 176 60 44 O.BS O.FD xs R.N fun a => 8
def PU.asY (O : OD) (P : SP) (D : CD) (Rl : List RW) : Nat := frc (2 * P.L + 1) fun nK => frc P.m fun m => frc (b0S m) fun b0 => frc (nbS m) fun nb => frc (qS m) fun q => frc P.C2 fun C2 => frc P.cg fun cg => frc P.BI fun BI => datF O D.C nK b0 nb fun xs ph gl => rowL BI Rl D.bl ph fun As =>
  frL (lstK q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS m a)))) (giS m a gl).N) (Int.ofNat C2))) fun Gb => frL (lstK q fun a => tn (ia (if alS m a = 0 then (giS m a gl).N else 0) (Int.ofNat cg))) fun G0 =>
  frL (lstK q fun a => tn (ia (if alS m a = 1 then (giS m a gl).N else 0) (Int.ofNat cg))) fun G1 => pk (app As (app Gb (app G0 G1)))
def PU.s1 (O : OD) (C : CI) : Nat := RLA PP false PP.N 0 fun Rl => datF O C 23 0 14 fun xs ph gl => rowL PP.BI Rl [78845, 237259] ph fun As => lenN As
def PU.s2 (O : OD) (C : CI) : Nat := frc PP.BI fun BI => RLA PP false PP.N 0 fun Rl => datF O C 23 0 0 fun xs ph gl => rowL BI Rl [] ph fun As => lenN As
def PU.s3 (O : OD) (C : CI) : Nat := asY O PP ⟨C, [], [], 0, 0, 0⟩ []
def PU.s4 (O : OD) (C : CI) : Nat := RLA PP false PP.N 0 fun Rl => asY O PP ⟨C, [], [], 0, 0, 0⟩ Rl
def PU.mgX (P : SP) (m : List Nat) : List Nat := zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) m
def PU.nxX (P : SP) (Jm : Nat) (V : List Nat) : List Nat := mp (fun V => Nat.sub (ev0 112 Jm (io 7 0 |> mp (fun i => Nat.mul 2 i)) V) (ev0 112 Jm (io 6 0 |> mp (fun i => Nat.succ (Nat.mul 2 i))) V)) V
def PU.rwX (R : RW) : List Nat := R.P :: R.M :: R.sh :: R.jb :: []
end
def upk (n k : Nat) : Array Expr := ((List.range k).map fun i => mkRawNatLit ((n >>> (160000*i)) &&& (2^160000 - 1))).toArray
def fP (k : Nat) (e : Expr) : CoreM Expr := do return mkL (mkConst ``Nat) (upk (match (← fN (mkApp (mkConst ``pk) e)) with | .lit (.natVal n) => n | _ => 0) k)
def fld (s : Name) (e : Expr) : Expr := mkApp (mkConst s) e
def boolT (e : Expr) : Bool := e.isConstOf ``Bool.true

def prof : CoreM Unit := do
  let cs ← wh (mkConst ``PU.cells); let D := cs.appFn!.appArg!; let C := fld ``PU.CD.C D
  for t in [``PU.s1, ``PU.s2, ``PU.s3, ``PU.s4] do
    let c0 ← cpu; let v := natv (← fN (mkApp2 (mkConst t) (mkConst ``PU.OP1) C)); lg s!"{t} {((← cpu)-c0)/1000} ms, log2 {v.log2}"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM prof
