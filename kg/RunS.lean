import Lean
import OPN
import NF
set_option linter.unusedVariables false
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/runs.log" .append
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
def PU.sg (n : Nat) (O : ON) (P : SP) (G : GC) (X : KN) (D : CN) (S : List Nat) : Nat :=
  datN O D.C X.MK X.nK X.b0 X.nb fun ph gl o1 => if n = 0 then 1 else
  ((fun k' : List RW → List (List Nat) → Nat => Bool.rec (motive := fun _ => Nat) (k' X.RF X.EF) (k' X.RT X.ET) D.C.inn) fun Rl RE =>
  rowL P.BI Rl D.bl ph fun As => if n = 1 then 1 else
  frL (lstK X.q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul 3024 (alS P.m a)))) (giS P.m a gl).N) (Int.ofNat P.C2))) fun Gb =>
  frLL (lstK P.N fun i => if i < P.q0 then lstK X.q (fun a => tn (ia (if alS P.m a = i then (giS P.m a gl).N else 0) (Int.ofNat P.cg))) else []) fun Gq =>
  frL (zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) D.mg) fun mg => if n = 2 then 1 else
  gnF G D.C.h X.Kl As Gb Gq mg S P.C2 P.cg fun V => if n = 3 then 1 else
  if n = 4 then b2 (budF P.m P.N P.n P.q0 X.nK X.nC X.HN X.oH (dp P.n V) RE Rl D.bl D.er ph gl) else if n = 5 then b2 (ucvF X.K D.C.h P.N P.n P.C2 P.cg X.q X.Kl V Gb Gq As D.er) else  pk (nxF G.Jm V))
def PU.sx (O : ON) (P : SP) (G : GC) (X : KN) (D : CN) (S : List Nat) : Nat := frM (RM D.C.p D.C.h) fun R => ex0F MCd R fun l => exSF MCd O.st l fun xs => lenN xs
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
  let O1 ← wh (mkApp3 (mkConst ``PU.mkON [1]) (mkConst ``PU.ON) (mkConst ``PU.OP1) (mkLambda `x .default (mkConst ``PU.ON) (mkBVar 0)))
  let cs ← wh (mkConst ``PU.cells); let S := mkL tN (← fL fN (mkConst ``PU.S00)); let D ← wh cs.appFn!.appArg!
  let c1 ← cpu; let _ ← fN (mkAppN (mkConst ``PU.sx) #[O1, P, G, X, D, S]); lg s!"exponentials {((← cpu)-c1)/1000}"
  for n in [0,0,1,2,3,4,5,6] do
    let c1 ← cpu
    let v := natv (← fN (mkAppN (mkConst ``PU.sg) #[mkRawNatLit n, O1, P, G, X, D, S]))
    lg s!"up to stage {n}: {((← cpu)-c1)/1000} ms ({v.log2})"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM run
