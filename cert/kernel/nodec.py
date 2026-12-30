"""one distance, no distance variable: python3 node.py Y1,Y2,.. m delta [opts]"""
import os
BUMP=os.environ['BP'].split() if os.environ.get('BP') else []
import subprocess,sys,fs2,eps,re,os
from concurrent.futures import ThreadPoolExecutor
def node(y,m,dl,o=[],L=None):
    L=L or fs2.LL(y);fn=eps.tabname(y)
    if not os.path.exists(fn): eps.table(y,fn)
    f=[6.025,12.409,.889,1.116,17,8,1e6,1e6] if y>=20 else fs2.fld(max(y,5.3)) if y>=fs2.FY else None
    a=['./certc','%.10g'%y,'1e-7',str(L),str(m),'q1=1.4','rmin=1e-3','sub=8','v=2','pe=0','q=0','ac=1','eps='+fn,'del=%g'%dl,'ds=1.5e-4','dw=2e-4','dc=3e-5','dh2=5e-5','dh=1e-5','dq=3e-3','dq2=3e-3','jp=2e-6','jr=2e-6','jc=1e-4','p=12','uc=.0002',*BUMP]+(['fld='+','.join('%.5g'%x for x in f)] if f else [])+o
    r=subprocess.run(a,capture_output=True,text=True).stdout.split('\n');g=[l for l in r if l[:2]=='y '];nr=[l for l in r if l[:4]=='near'];e=[l for l in r if l[:4] in('no c','gap ','far ')]
    return ('ok ' if g and ' bad 0 ' in g[0] and nr and 'NEARBAD' not in nr[0] else 'BAD')+' y %-7g L%d m%d '%(y,L,m)+(g[0][g[0].index('cells'):][:16] if g else '')+(nr[0][5:] if nr else '')+' '.join(e)[:80]
if __name__=='__main__':
    Y=[float(x) for x in sys.argv[1].split(',')];m=int(sys.argv[2])
    with ThreadPoolExecutor(2) as e:
        for r in e.map(lambda y:node(y,m,float(sys.argv[3]),sys.argv[4:]),Y): print(r,flush=True)
