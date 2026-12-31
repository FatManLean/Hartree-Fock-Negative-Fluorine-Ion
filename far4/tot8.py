import re,os,sys
os.environ['OPERATOR']='s';sys.path.insert(0,'/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel')
import opdata
Y,Q,W=opdata.weights();D={}
for l in open('m0.log').readlines()+open('m1.log').readlines():
    m=re.match(r'y (\S+) m (\d) .*cost8 (.*)  \d+s',l)
    if m: D[min(range(len(Y)),key=lambda k:abs(Y[k]-float(m[1]))),int(m[2])]=[float(x) for x in m[3].split()]
nm=['zup','plus','xu_yd','hedge','mix','plus_zd','xu_iyd','zu_xd2'];bd=[(0,0),(1,0),(0,1),(4/9,8/9),(24400/82369,80628/82369),(4/9,8/9),(0,1),(0,16/25)]
ys=sorted({i for i,_ in D});print(len(D),'sectors, y',[round(Y[i],3) for i in ys],'complete',all((i,m) in D for i in ys for m in range(4)))
T=[sum(v[k]*Q[i] for (i,m),v in D.items()) for k in range(8)];R,C,M=T[:3]
for n,(b,d),t in zip(nm,bd,T): print('%-8s total %.9f  formula %.9f  difference %.1e'%(n,t,R+(C-R)*b+(M-R)*d,t-(R+(C-R)*b+(M-R)*d)))
