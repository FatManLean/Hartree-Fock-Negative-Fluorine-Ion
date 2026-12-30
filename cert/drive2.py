"""full scan: every distance cell from Y0 to Y1, every sector m=0..L.  Writes one line per finished cell to drive.log; resumes."""
import subprocess,sys,os,json,threading,queue,numpy as np,fs2
Y0Z,Y1Z=.001,60.
LOG='/home/claude/cert/drive2.log';LK=threading.Lock()
B=['q1=1.4','rmin=1e-3','sub=8','v=0','ds=1.5e-4','dw=2e-4','dc=3e-5','dh2=5e-5','dh=1e-5']
FB=[6.025,12.409,.889,1.116,17,8,1e6,1e6]
ALT=[[],['q0=1.12','qf=1.06'],['ds=5e-4','dw=4e-4','dc=6e-5','dh2=1e-4','dh=2e-5'],['q0=1.12','qf=1.06','ds=5e-4','dw=4e-4','dc=6e-5','dh2=1e-4','dh=2e-5'],['q0=1.1','qf=1.05','q=11','p=11']]
def run(y,d,L,m,o):
    f=FB if y>=20 or y<0 else fs2.fld(max(y,5.3)) if y>=fs2.FY else None
    blk=[] if y>0 else ['src=1','zero=%g'%Y0Z,'rmin=2.5e-3'] if y==0 else ['src=0','inf=%g'%Y1Z,'qf=1.06']
    a=['./certy','%.10g'%(y if y>0 else 1),'%.10g'%d,str(L),str(m)]+B+blk+['bump=.009,4,12','bump=.004,.25,1']+(['q0=1.15'] if .035<y<.11 else [])+(['fld='+','.join('%.5g'%x for x in f)] if f else [])+o
    r=subprocess.run(a,capture_output=True,text=True).stdout.split('\n');s=[l for l in r if l.startswith('y ')];n=[l for l in r if l.startswith('near')]
    if not s or not n: return False,' '.join(r)[:90]
    bad=int(s[0].split(' bad ')[1].split()[0]);return bad==0 and 'NEARBAD' not in n[0],'bad %d%s'%(bad,' NEAR' if 'NEARBAD' in n[0] else '')
def cell(y,d,dep=0):
    L=7 if y==0 else 17 if y<0 else fs2.LL(y);out=[]
    for m in range(L+1):
        ok=False;h=[]
        for i,o in enumerate(ALT[:(3 if m==0 and dep==0 else 5)]):
            ok,msg=run(y,d,L,m,o);h.append(msg)
            if ok: break
        if not ok and dep<2 and y>0: # split the distance cell
            a,b=y*(1-d),y*(1+d);c=(a*b)**.5;r=[]
            for u,v in((a,c),(c,b)): r+=cell((u+v)/2,(v-u)/(u+v),dep+1)
            return r
        out.append(i if ok else 'FAIL '+h[-1])
    return [(y,d,L,out)]
def main(Y0,Y1,d=.025):
    done={json.loads(l)['k'] for l in open(LOG)} if os.path.exists(LOG) else set();rt=(1+d)/(1-d);n=int(np.ceil(np.log(Y1/Y0)/np.log(rt)));print('cells',n);q=queue.Queue()
    ks=list(range(n));ks=[-1,-2]+ks[::8]+[k for k in ks if k%8]          # coarse sweep first
    for k in ks:
        if k not in done: q.put(k)
    def w():
        while True:
            try: k=q.get_nowait()
            except queue.Empty: return
            lo=Y0*rt**k;y=lo*(1+rt)/2 if k>=0 else (0 if k==-1 else -1);r=cell(y,d)
            with LK: open(LOG,'a').write(json.dumps(dict(k=k,y=round(y,5),ok=not any(isinstance(z,str) for c in r for z in c[3]),r=r))+'\n')
    T=[threading.Thread(target=w) for _ in range(2)];[t.start() for t in T];[t.join() for t in T]
if __name__=='__main__': main(Y0Z,Y1Z)
