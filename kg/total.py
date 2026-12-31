import re,sys,os,json
os.environ['OPERATOR']='s';sys.path.insert(0,'/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel')
import opdata
Y,Q,W=opdata.weights();D={}
for fn in sys.argv[1:]:
    for l in open(fn):
        m=re.match(r'y (\S+) m (\d) .*cost R C M (\S+) (\S+) (\S+)',l)
        if m: D[min(range(len(Y)),key=lambda k:abs(Y[k]-float(m[1]))),int(m[2])]=[float(m[k]) for k in (3,4,5)]
miss=[(Y[i],m) for i in range(len(Y)) for m in range(4) if (i,m) not in D and Y[i]<=max(Y[i_] for i_,_ in D)]
if miss: print('NOT COMPLETE, missing',miss)
T=[sum(v[k]*Q[i] for (i,m),v in D.items()) for k in range(3)];R,C,M=T
print('sectors',len(D),'up to y =',max(Y[i] for i,_ in D),'totals R %.6f C %.6f M %.6f'%tuple(T),'; largest over all orientations %.6f'%max(R,M) if R>=C else 'R<C','; limit .02391')
for lo,hi in ((0,4.3),(4.3,1e9)): print(lo,hi,[round(sum(v[k]*Q[i] for (i,m),v in D.items() if lo<=Y[i]<hi),7) for k in range(3)])
