import Lean
import OP
open Lean Meta Elab PU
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
def tI := mkConst ``Int
def tLN := mkApp (mkConst ``List [0]) tN
def natv : Expr → Nat | .lit (.natVal n) => n | _ => 0
def upk (n k : Nat) : Array Expr := ((List.range k).map fun i => mkRawNatLit ((n >>> (120000*i)) % 2^120000)).toArray
def hx16 (n : Nat) : String := Id.run do
  let mut a := #[]; let mut n := n
  for _ in [0:16] do a := a.push (Nat.digitChar (n % 16)); n := n / 16
  return String.ofList a.toList.reverse
partial def hxs (n b : Nat) : Array String := if b ≤ 64 then #[hx16 n] else let h := b / 2; hxs (n >>> h) h ++ hxs (n % 2^h) h
def hxp (n : Nat) : String := String.join (hxs n (2^23)).toList
def run (i1 : Nat) (every : Nat) (dmp : List Nat := []) : CoreM Unit := do
  let N0 := natv (← fN (mkConst ``PU.KN))
  let q0 := natv (← fN (mkConst ``PU.qq))
  let mut cs ← wh (mkConst ``PU.cells)
  let mut S ← fL fN (mkConst ``PU.S00)
  let mut i := 0
  let mut td := 0; let mut tg := 0; let mut tt := 0; let mut bad := 0
  while cs.getAppFn.isConstOf ``List.cons do
    let cp ← wh cs.appFn!.appArg!; cs ← wh cs.appArg!
    if i ≥ i1 then break
    let c0 ← cpu
    let D := natv (← fN (mkApp (mkConst ``PU.datN) cp))
    let c1 ← cpu
    let d := upk D (N0 + 3*q0)
    let As := mkL tN (d.extract 0 N0); let Gb := mkL tN (d.extract N0 (N0+q0)); let G0 := mkL tN (d.extract (N0+q0) (N0+2*q0)); let G1 := mkL tN (d.extract (N0+2*q0) (N0+3*q0))
    let c1' ← cpu
    let V := natv (← fN (mkAppN (mkConst ``PU.genN) #[cp, As, Gb, G0, G1, mkL tN S]))
    let c2 ← cpu
    let Vl := mkL tN (upk V N0)
    let c2' ← cpu
    if dmp.contains i then IO.FS.writeFile s!"dump{i}.txt" s!"{hxp D}\n{hxp V}\n"
    let ok ← wh (mkAppN (mkConst ``PU.tstN) #[cp, As, Gb, G0, G1, Vl])
    let c3 ← cpu
    S := upk (natv (← fN (mkApp (mkConst ``PU.nxtN) Vl))) N0
    td := td + (c1-c0); tg := tg + (c2-c1'); tt := tt + (c3-c2')
    let b := ok.isConstOf ``Bool.true
    if !b then bad := bad + 1
    if i % every == 0 || !b then
      let sc (j : Nat) : Int := (((natv S[j]!) / 2^(3024*j)) % 2^112 : Nat) - (2^40 : Int)
      IO.println s!"cell {i} h {natv (← fN (mkApp (mkConst ``PU.CP.h) cp))} {if b then "ok" else "FAIL"} data {(c1-c0)/1000} gen {(c2-c1')/1000} test {(c3-c2')/1000} ms | S diag {(List.range 5).map fun j => (Float.ofInt (sc j)) / 17179869184.0} f {(Float.ofInt (sc 13)) / 17179869184.0} acc {(Float.ofInt (sc 20)) / 17179869184.0}"
    i := i + 1
  IO.println s!"cells {i} bad {bad} data {td/1000} gen {tg/1000} test {tt/1000} ms"
set_option maxRecDepth 1000000

run_cmd Command.liftCoreM (run 400 1000 [])
run_cmd Command.liftCoreM do
  for n in [3, 13] do
    let c0 ← cpu
    let v := natv (← fN (mkApp2 (mkConst ``PU.datS) (mkRawNatLit n) (mkConst ``PU.cells)))
    IO.println s!"data for {n} cells in one call: {(← cpu)-c0} us ({v % 1000})"
