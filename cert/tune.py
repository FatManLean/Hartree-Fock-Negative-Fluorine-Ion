import subprocess,sys,re,numpy as np,pickle,fscan,time
def st(y,f,dw,L=14):
    r=subprocess.run(['./cert',str(y),'.0001',str(L),'0','v=0','chk=0','src=0','q=1','pe=1','q1=1.4','rmin=.003','bump=.009,4,12','bump=.004,.25,1','dw=%g'%dw,'fld='+','.join('%.5g'%x for x in f)],capture_output=True,text=True).stdout
    m=re.search(r'end: *([-0-9.e+nan]+)',r);
    if not m or 'nan' in m[1]: return -1.
    v=float(m[1]);return v if v>0.005 else -1.
def val(y,f,hi=None):
    lo=-.02 if hi is None else hi
    if st(y,f,lo)<0: return -9
    a=lo;b=lo+.02
    for _ in range(7):
        c=(a+b)/2
        if st(y,f,c)>0: a=c
        else: b=c
    return a
def tune(y,f,T=240):
    f=np.array(f,float);t0=time.time();lo=-.02;best=val(y,f);print(y,'start %.4f'%best,flush=True)
    s=np.array([.12,.15,.04,.1,.1,.2,.1,.2]);rng=np.random.default_rng(int(y*100))
    while time.time()-t0<T and s.max()>.01:
        imp=False
        for i in rng.permutation(8):
            for g in (1,-1):
                h=f.copy();h[i]*=1+g*s[i];h[2]=min(h[2],.975)
                if best>-9 and st(y,h,best+2e-5)<0: continue
                v=val(y,h,best if best>-9 else None) if best>-9 else val(y,h)
                if v>best: best,f,imp=v,h,True;break
        if not imp: s*=.6
    print(y,'best %.4f'%best,','.join('%.4g'%x for x in f),'%.0fs'%(time.time()-t0),flush=True);return best,f
if __name__=='__main__':
    T=float(sys.argv[2]);out={}
    for y in [float(a) for a in sys.argv[1].split(',')]: out[y]=tune(y,fscan.fld(max(y,5.3)),T)
