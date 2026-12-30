r=open('/home/claude/kg/RunT.lean').read()
a=r.index("def prof");i=r.index("def PU.t0")
r=r[:i]+'''def PU.v0 (O : OD) (P : SP) (D : CD) (G : GC) (S mg : List Nat) (j : Nat) : Nat := RLA P true 1 0 fun Rl => mkUK P.N P.n P.AB fun K => PU.st1 O P D Rl K G S mg fun As _ Gb Gq xs ph gl => nlt (app (mp (fun m : MD => m.B) gl) (app (mp (fun m : MD => m.d) gl) (app (mp (fun m : MD => m.d) ph) (app (mp (fun m : MD => m.B) ph) [D.DA, D.er.headD 0, P.DG, P.KG, D.BT, P.B0])))) j
end
'''+r[r.index("def upk"):a]+'''def prof : CoreM Unit := do
  let P := mkConst ``PU.PP; let G ← wh (mkConst ``PU.GG)
  let cs ← wh (mkConst ``PU.cells); let D := cs.appFn!.appArg!
  let mut l := #[]
  for j in [0:94] do
    l := l.push (natv (← fN (mkAppN (mkConst ``PU.v0) #[mkConst ``PU.OP1, P, D, G, mkConst ``PU.S00, mkConst ``PU.S00, mkRawNatLit j])))
  lg s!"gl.B {l[0:9]} {(l[0:9].toArray.map Nat.log2)}\\ngl.d {l[9:18]}\\n {l[18:]}"
set_option maxRecDepth 1000000
run_cmd Command.liftCoreM prof
'''
open('/home/claude/kg/RunU.lean','w').write(r.replace('runt.log','runu.log'))
