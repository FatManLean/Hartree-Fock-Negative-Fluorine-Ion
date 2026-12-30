"""model kernel cost per distance, summed over all sectors"""
import os,sys,re
os.environ.setdefault('RK','0');os.environ.setdefault('LA','3')
import nodec,fs2,subprocess
from concurrent.futures import ThreadPoolExecutor
O=['dq=4e-6','dq2=8e-6','jc=1e-7','jp=1e-7','jr=1e-7','ds=5e-5','dw=5e-5']+sys.argv[3:]
R=subprocess.run;last={}
def f(a,**k):
    o=R(a,**k);z=re.search(r'adaptive cost ([\d.]+)',o.stdout);last[(float(a[1]),int(a[4]))]=float(z[1]) if z else -1;return o
nodec.subprocess.run=f
for y in [float(x) for x in sys.argv[1].split(',')]:
    L=fs2.LL(y);t=0;s=''
    for m in range(0,L):
        r=nodec.node(y,m,float(sys.argv[2]),O);c=last[(float('%.10g'%y),m)];n=re.search(r'cells *(\d+)',r);t+=max(c,0);s+=' %s%s/%.1f'%('' if r[:3]=='ok ' else '!',n[1] if n else '?',c)
    print('y %g L %d total %.1f s :%s'%(y,L,t,s),flush=True)
