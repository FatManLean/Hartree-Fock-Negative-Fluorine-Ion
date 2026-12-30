import Lean
import OPX
import GF
open Lean Meta Elab PU PK
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/claude/kg/rung.log" .append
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
def PU.asY (O : OD) (P : SP) (D : CD) (Rl : List RW) : Nat := frc (2 * P.L + 1) fun nK => frc P.m fun m => frc (b0S m) fun b0 => frc (nbS m) fun nb => frc (qS m) fun q => frc P.C2 fun C2 => frc P.cg fun cg => frc P.BI fun BI => datF O D.C nK b0 nb fun xs ph gl => rowL BI Rl D.bl ph fun As =>
  frL (lstK q fun a => tn (ia (im (Int.ofNat (Nat.pow 2 (Nat.mul (Nat.mul 112 27) (alS m a)))) (giS m a gl).N) (Int.ofNat C2))) fun Gb => frL (lstK q fun a => tn (ia (if alS m a = 0 then (giS m a gl).N else 0) (Int.ofNat cg))) fun G0 =>
  frL (lstK q fun a => tn (ia (if alS m a = 1 then (giS m a gl).N else 0) (Int.ofNat cg))) fun G1 => pk (app As (app Gb (app G0 G1)))
def PU.gnY (c : GC) (h : Nat) (Kl As Gb : List Nat) (Gq : List (List Nat)) (mg : List Nat) (S : List Nat) (C2 cG : Nat) : Nat := gnF c h Kl As Gb Gq mg S C2 cG pk
def PU.okX (O : OD) (P : SP) (D : CD) : Nat := frc (2 * P.L + 1) fun nK => frc P.m fun m => frc (b0S m) fun b0 => frc (nbS m) fun nb => datF O D.C nK b0 nb fun xs ph gl => frL (app (mp (fun m : MD => m.B) ph) (app (mp (fun m : MD => m.d) ph) (app (mp (fun m : MD => m.B) gl) (app (mp (fun m : MD => m.d) gl) (app (mp (fun m : MD => m.B) xs) (mp (fun m : MD => m.d) xs)))))) pk
def PU.mgX (P : SP) (m : List Nat) : List Nat := zp (fun i x => Nat.mul x (Nat.pow 2 (Nat.mul 3024 i))) (io P.N 0) m
def PU.nxX (P : SP) (Jm : Nat) (V : List Nat) : List Nat := mp (fun V => Nat.sub (ev0 112 Jm (io 7 0 |> mp (fun i => Nat.mul 2 i)) V) (ev0 112 Jm (io 6 0 |> mp (fun i => Nat.succ (Nat.mul 2 i))) V)) V
def PU.rlX (P : SP) (v : Bool) (i : Nat) : RW := RLF P v i fun R => R
def PU.rwX (R : RW) : List Nat := R.P :: R.M :: R.sh :: R.jb :: []
end
def upk (n k : Nat) : Array Expr := ((List.range k).map fun i => mkRawNatLit ((n >>> (160000*i)) &&& (2^160000 - 1))).toArray
def fP (k : Nat) (e : Expr) : CoreM Expr := do return mkL (mkConst ``Nat) (upk (match (← fN (mkApp (mkConst ``pk) e)) with | .lit (.natVal n) => n | _ => 0) k)
def fld (s : Name) (e : Expr) : Expr := mkApp (mkConst s) e
def boolT (e : Expr) : Bool := e.isConstOf ``Bool.true
def run (i1 every : Nat) : CoreM Unit := do
  let P := mkConst ``PU.PP; let G ← wh (mkConst ``PU.GG)
  let nHi := natv (← fN (mkConst ``PU.nHi)); let q0 := natv (← fN (fld ``PU.SP.q0 P)); let N := natv (← fN (fld ``PU.SP.N P)); let q := N - natv (← fN (fld ``PU.SP.n P))
  let mut cs ← wh (mkConst ``PU.cells); let mut ms ← wh (mkConst ``PU.mgsL)
  let mut S ← fL fN (mkConst ``PU.S00); let mut i := 0
  let Kl := mkL tN (← fL fN (mkApp3 (mkConst ``PU.lstK) tN (fld ``PU.SP.n P) (mkApp2 (mkConst ``PU.KlS) (fld ``PU.SP.m P) (fld ``PU.SP.L P))))
  let Jm := fld ``PU.GC.Jm G
  let mkRl (v : Name) : CoreM Expr := do
    let mut a := #[]
    for i in [0:N] do
      let e ← wh (mkApp3 (mkConst ``PU.rlX) P (mkConst v) (mkRawNatLit i))
      let l ← fL fN (mkApp (mkConst ``PU.rwX) e)
      let cp ← fL fN (fld ``PU.RW.cp e); let cn ← fL fN (fld ``PU.RW.cn e)
      a := a.push (mkAppN (mkConst ``PU.RW.mk) #[l[0]!, l[1]!, mkL tN cp, mkL tN cn, l[2]!, l[3]!])
    return mkL (mkConst ``PU.RW) a
  let z0 ← cpu
  let RlT ← mkRl ``Bool.true; let RlF ← mkRl ``Bool.false
  lg s!"row constants {((← cpu)-z0)/1000}"
  let mut ta := 0; let mut tg := 0; let mut tt := 0; let mut bad := 0
  while cs.getAppFn.isConstOf ``List.cons do
    if i ≥ i1 then break
    let D := cs.appFn!.appArg!; let mg := ms.appFn!.appArg!; cs ← wh cs.appArg!; ms ← wh ms.appArg!
    let O := mkConst (if i < nHi then ``PU.OP1 else ``PU.OP0)
    let c0 ← cpu
    lg "start"
    let inn := boolT (← wh (fld ``PU.CI.inn (fld ``PU.CD.C D)))
    lg s!"inn {inn} N {N} q {q}"
    let d0 ← fN (mkApp4 (mkConst ``PU.asY) O P D (if inn then RlT else RlF))
    lg s!"packed {((← cpu)-c0)/1000}"
    let d := upk (natv d0) (N + 3*q)
    let As := mkL tN (d.extract 0 N); let Gb := mkL tN (d.extract N (N+q)); let g0 := mkL tN (d.extract (N+q) (N+2*q)); let g1 := mkL tN (d.extract (N+2*q) (N+3*q))
    let c1 ← cpu; lg s!"data {(c1-c0)/1000}"
    let Gq := ((List.range N).map fun r => if r < q0 then (if r == 0 then g0 else g1) else mkL tN #[]).toArray
    let mg ← fP N (mkApp2 (mkConst ``PU.mgX) P mg)
    let c2 ← cpu; lg s!"coupl {(c2-c1)/1000}"
    let V := mkL tN (upk (natv (← fN (mkAppN (mkConst ``PU.gnY) #[G, fld ``PU.CI.h (fld ``PU.CD.C D), Kl, As, Gb, mkL tLN Gq, mg, mkL tN S, fld ``PU.SP.C2 P, fld ``PU.SP.cg P]))) N)
    let mut vl := V; let mut s := ""
    for _ in [0:3] do
      let v := natv vl.appFn!.appArg!; s := s ++ s!"[{v.log2}] " ++ toString ((List.range 6).map fun o => ((((v >>> (112*o)) &&& (2^112-1)) : Nat) : Int) - 2^40) ++ "\n"; vl := vl.appArg!
    lg s
    lg s!"S0 {(natv S[0]!) &&& (2^112-1)} As0 {((natv As.appFn!.appArg!) &&& (2^112-1)).log2}"
    let c3 ← cpu; lg s!"gen {(c3-c2)/1000}"
    let ok ← wh (mkAppN (mkConst ``PU.cellB) #[O, P, fld ``PU.CD.C D, fld ``PU.CD.bl D, fld ``PU.CD.BT D, fld ``PU.CD.bm D, fld ``PU.CD.DA D, fld ``PU.CD.er D, V])
    if i == 0 then
      let b := upk (natv (← fN (mkApp3 (mkConst ``PU.okX) O P D))) 400
      lg s!"bounds {(b.toList.map fun e => (natv e).log2)}"
    let c4 ← cpu; lg s!"check {(c4-c3)/1000}"
    S := upk (natv (← fN (mkApp (mkConst ``pk) (mkApp3 (mkConst ``PU.nxX) P Jm V)))) N
    ta := ta + (c1-c0); tg := tg + (c3-c2); tt := tt + (c4-c3)
    if !boolT ok then bad := bad + 1
    if i % every == 0 || (!boolT ok && bad < 6) then
      let sc (j k : Nat) : Int := (((natv S[j]!) / 2^(3024*k)) % 2^112 : Nat) - (2^40 : Int)
      IO.println s!"cell {i} h {natv (← fN (fld ``PU.CI.h (fld ``PU.CD.C D)))} {if boolT ok then "ok" else "FAIL"} rows {(c1-c0)/1000} couplings {(c2-c1)/1000} gen {(c3-c2)/1000} check {(c4-c3)/1000} ms | S {(List.range 4).map fun j => (Float.ofInt (sc j j)) / 17179869184.0} S01 {(Float.ofInt (sc 0 1)) / 17179869184.0} / {(Float.ofInt (sc 1 0)) / 17179869184.0}"
    i := i + 1
  IO.println s!"cells {i} bad {bad} | rows {ta/1000} gen {tg/1000} check {tt/1000} ms"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM (run 1 1)
