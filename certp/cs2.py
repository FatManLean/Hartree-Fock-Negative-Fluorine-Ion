"""cells and channel numbers per distance with options; model time of the new kernel scheme"""
import os,sys,re,subprocess
os.environ.setdefault('RK','0');os.environ.setdefault('LA','3')
import nodec
O=['dq=4e-6','dq2=8e-6','jc=1e-7','jp=1e-7','jr=1e-7','ds=5e-5','dw=5e-5']+sys.argv[4:]
R=subprocess.run;out={}
def f(a,**k): o=R(a,**k);out['o']=o.stdout;return o
nodec.subprocess.run=f
p=12
def tm(m,nc):
    ne=7 if m==0 else 4 if m==1 else 0;ka=9 if m==0 else 3 if m==1 else 0;nq=14 if m==0 else 8 if m==1 else 5 if m==2 else 0
    n=nc+ne;N=n+ka;lm=lambda a,b:.0015e-3*a*b*1.9   # ms, limb products (88 bit slots)
    t=N*n*(.005+lm(13,27*N))+N*.12+N*N/2*.006       # test
    t+=N*ka*.012
    g=sum(n*n*(.005+lm(o+1,27*(N+nq)*(o+1)/13))+n*(ka*.012+.05) for o in range(p))  # generator
    s=N*n*(.005+lm(13,27*nq))+nq*n*(.005+lm(13,27*nq)) if nq else 0
    return t,g,s
for y in [float(x) for x in sys.argv[1].split(',')]:
    for m in [int(x) for x in sys.argv[2].split(',')]:
        r=nodec.node(y,m,float(sys.argv[3]),O);c=[int(l.split()[9]) for l in out['o'].split('\n') if l[:2]=='t ' and '->' in l]
        near=re.search(r'eig D (\S+) P (\S+).*trK (\S+) extra (\S+)',out['o']);T=[sum(x)/1000 for x in zip(*[tm(m,L-m+1) for L in c])] if c else [0,0,0]
        print('y %g m %d %s cells %d nc avg %.1f | test %.1f gen %.1f src %.1f = %.1f s |'%(y,m,r[:3],len(c),sum(L-m+1 for L in c)/max(1,len(c)),*T,sum(T)),near.groups() if near else '',flush=True)
