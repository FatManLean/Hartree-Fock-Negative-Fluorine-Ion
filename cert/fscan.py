import pickle,subprocess,sys,numpy as np
from concurrent.futures import ThreadPoolExecutor
F=pickle.load(open('/home/claude/hfion/wide/datn.pkl','rb'))['FLD'];K=np.array(sorted(F));P=np.array([F[k] for k in K])
def fld(y): return [float(np.interp(np.log(y),np.log(K),P[:,i])) for i in range(8)]
def LL(y): return 7 if y<.05 else 8 if y<.1 else 11 if y<.64 else 13 if y<1.5 else 16 if y<2 else 14 if y<6.9 else 17 if y<17 else 14
def go(y,opts,L=None):
    L=L or LL(y)
    f=fld(max(y,5.3)) if y>=4.6 else None;a=['./cert',str(y),'.025',str(L),'0','q1=1.4','rmin=3e-4','sub=8','bump=.009,4,12','bump=.004,.25,1']+(['fld='+','.join('%.5g'%x for x in f)] if f else [])+opts
    r=subprocess.run(a,capture_output=True,text=True).stdout.strip().split('\n');b=[l for l in r if 'BAD' in l];return r[-1][:130]+(' || '+b[0][:110] if b else '')
if __name__=='__main__':
    Y=[float(x) for x in sys.argv[1].split(',')]
    with ThreadPoolExecutor(2) as e:
        for o in e.map(lambda y:go(y,sys.argv[2:]),Y): print(o,flush=True)
