"""diagnosis of the budget: python3 RunD.py MODULE cell1,cell2 LOG"""
import sys,subprocess
M,cs,lg=sys.argv[1:4]
subprocess.run(['python3','RunN.py',M],check=True);s=open('RunN.lean').read().replace('runn.log',lg)
nf=open('NF.lean').read();i=nf.index("def budF");j=nf.index("/-- a cell of the certificate -/");b=nf[i:j].replace("def budF","def PU.budV").replace(": Bool :=\n",": List Nat :=\n",1)
b=b.replace("andl (zp (fun (f : Nat → Bool) x => f x) (zp (fun (f : RW → Nat → Bool) x => f x)","(zp (fun (f : Nat → Nat) x => f x) (zp (fun (f : RW → Nat → Nat) x => f x)").replace("=> Nat.ble (Nat.add\n","=> Nat.div (Nat.mul 1000 (Nat.add\n").replace("(Nat.blt i q0))) e)","(Nat.blt i q0)))) e)")
a=s.index("/-- diagnosis");c=s.index("end\n",a);d=s[a:c]
d2=d.replace("PU.stD","PU.stB").replace(": Nat :=\n",": List Nat :=\n",1).replace("List (List Nat) → Nat =>","List (List Nat) → List Nat =>").replace("fun _ => Nat) (k' X.RF","fun _ => List Nat) (k' X.RF")
k=d2.index("  frc (bits [budF");d2=d2[:k]+"  app (PU.budV P.m P.N P.n P.nc P.q0 X.nK X.nC (qaS P.m) X.HN X.oH (dp P.n V) RE Rl D.bl D.er ph gl) (app (mp (fun m : MD => m.d) ph) (app (mp (fun m : MD => m.d) gl) (app (mp (fun m : MD => m.B) ph) (app (mp (fun m : MD => b2 m.ok) ph) [D.BT, P.B0])))))\n"
s=s[:c]+b+d2+s[c:]
s=s.replace('    S := mkL tN (v.extract 1','    if [%s].contains i then\n      let r := (← fL fN (mkAppN (mkConst ``PU.stB) #[if i < nHi then O1 else O0, P, G, X, D, S]))\n      lg s!"cell {i} budget {r.map natv}"\n    S := mkL tN (v.extract 1'%cs)
open('RunD.lean','w').write(s)
