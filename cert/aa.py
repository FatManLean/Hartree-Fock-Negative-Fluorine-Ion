import subprocess,sys,fs2,re,collections
from concurrent.futures import ThreadPoolExecutor
def go(y,d,L,m,o,F=5):
    f=[6.025,12.409,.889,1.116,17,8,1e6,1e6] if y>=20 else fs2.fld(max(y,5.3)) if y>=fs2.FY else None
    a=['./certa','%.8g'%y,'%g'%d,str(L),str(m),'q1=1.4','rmin=1e-3','sub=8','v=2','ds=%g'%(1.5e-4*F),'dw=%g'%(2e-4*F),'dc=%g'%(3e-5*F),'dh2=%g'%(5e-5*F),'dh=%g'%(1e-5*F),'dq=1e-2','dq2=1e-2','jp=2e-5','jr=2e-5','jc=3e-4','bump=.009,4,12','bump=.004,.25,1']+(['fld='+','.join('%.5g'%x for x in f)] if f else [])+o
    r=subprocess.run(a,capture_output=True,text=True).stdout.split('\n');dg=collections.Counter(m[1]+'/'+m[2] for l in r for m in [re.search(r' p (\d+) q (\d+) cost',l)] if m)
    return ' | '.join(l[:150] for l in r if l[:2]=='y ' or l[:4] in('near','adap','no c','gap ','far '))+' '+str(dict(dg.most_common(6)))
if __name__=='__main__':
    J=[x.split(':') for x in sys.argv[1].split(',')]
    with ThreadPoolExecutor(2) as e:
        for x,r in zip(J,e.map(lambda x:go(float(x[0]),.05,int(x[1]),int(x[2]),sys.argv[2:]+x[3:]),J)): print(x,r,flush=True)
