import pickle,subprocess,sys,numpy as np
from concurrent.futures import ThreadPoolExecutor
F=pickle.load(open('/home/claude/hfion/wide/datn.pkl','rb'))['FLD'];K=np.array(sorted(F));P=np.array([F[k] for k in K])
def fld(y): return [float(np.interp(np.log(y),np.log(K),P[:,i])) for i in range(8)]
FY=4.3
def LL(y): return 7 if y<.05 else 8 if y<.1 else 11 if y<.64 else 13 if y<1.5 else 16 if y<2 else 14 if y<4.3 else 17
def go(y,opts,L=None):
    d=[o[2:] for o in opts if o.startswith('d=')];d=d[0] if d else '.025';LO=[o[2:] for o in opts if o.startswith('L=')];L=L or (int(LO[0]) if LO else None);m=[o[2:] for o in opts if o.startswith('m=')];m=m[0] if m else '0'
    L=L or LL(y)
    f=fld(max(y,5.3)) if y>=FY else None;a=['./cert',str(y),d,str(L),m,'q1=1.4','rmin=3e-3','sub=8','bump=.009,4,12','bump=.004,.25,1']+(['fld='+','.join('%.5g'%x for x in f)] if f else [])+['q0=1.15' if .035<y<.11 else 'v=1']+[o for o in opts if o[:2] not in('d=','L=','m=')]
    r=subprocess.run(a,capture_output=True,text=True).stdout.strip().split('\n');b=[l for l in r if 'BAD' in l and l[0]=='['];return ([l for l in r if l[:2]=='y ']+['y %g '%y])[0][:55]+' '+' '.join(l for l in r if l[:4]=='near' or 'fail' in l or 'blow' in l or 'far zone' in l)+(' || '+b[0][:110] if b else '')
if __name__=='__main__':
    Y=[float(x) for x in sys.argv[1].split(',')]
    with ThreadPoolExecutor(2) as e:
        for o in e.map(lambda y:go(y,sys.argv[2:]),Y): print(o,flush=True)
