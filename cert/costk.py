"""true cost of the certificate for the hole z-up from the K matrices of cert.cpp.  python3 costk.py Ys|all [opts]"""
import sys,os,subprocess,pickle,numpy as np
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,'/home/claude/cert');import fs2
Q=[(0,'P0',-1),(0,'P1',-1),(0,'H0',1),(0,'H1',1),(0,'K0',1),(0,'K1',1),(1,'P2',-1),(1,'H2',1),(1,'Y2',1),(2,'J0',1),(2,'J1',1),(2,'K0f',1),(2,'K1f',1),(3,'Y2f',1)]
WF='/home/claude/cert/W.pkl'
def weights():
    os.chdir('/home/claude/hfion/wide')
    sys.path.insert(0,'/home/claude/hfion/wide');os.environ['SM']='1'
    from cost import CT,SRC,YS,leggauss
    D=pickle.load(open('datn.pkl','rb'));T=CT(D);v=np.zeros((3,2));v[2,0]=1;S=SRC(T,v);fun,_=pickle.load(open('/home/claude/cert/fun.pkl','rb'));z,w=leggauss(8);dirs=[((np.sqrt(1-a*a),0.,a),2*np.pi*b) for a,b in zip(z,w)]
    rf=np.exp(np.linspace(np.log(.02),np.log(12),160));ev=lambda T,r:sum(a*r**n*np.exp(-z_*r) for a,n,z_ in T);F={k:ev(fun[k],rf) for k in fun};z_=D['z'];Om=D['Om'];E=np.exp(-np.outer(rf,z_));R={}
    for y in YS:
        ey=np.exp(-z_*y);w1=1-(ey@Om@E.T);w2=1+(E@Om@ey);src=S.sources(y,dirs);R[y]={}
        for m in (0,1,2,3):
            ls=[l for l in range(m,5)];out=src(m)(rf,ls);bs=[b for b in range(14) if Q[b][0]>=m];W=np.zeros((len(bs),len(bs)));er=0.
            for a,wd in zip(out,S.w):
                c=np.zeros(len(bs))
                for l in ls:
                    ix=[k for k,b in enumerate(bs) if Q[b][0]==l]
                    if not ix: er=max(er,np.abs(a[l-m]).max());continue
                    B=np.array([F[Q[bs[k]][1]]*(w1 if Q[bs[k]][2]<0 else w2) for k in ix]).T;sc=np.linalg.norm(B,axis=0);x=np.linalg.lstsq(B/sc,a[l-m],rcond=1e-11)[0]/sc;c[ix]=x;er=max(er,np.abs(B@x-a[l-m]).max()/max(1e-12,np.abs(np.array(a)).max()))
                W+=wd*np.outer(c,c)
            R[y][m]=W
            if er>1e-6: print('fit error',y,m,er,flush=True)
    pickle.dump(R,open(WF,'wb'));return R
def K(y,m,opts,d='.0125',L=None):
    f=fs2.fld(max(y,5.3)) if y>=fs2.FY else None;L=L or fs2.LL(y);o='/tmp/K_%g_%d'%(y,m)
    a=['./cert',str(y),d,str(L),str(m),'q1=1.4','rmin=1e-3','sub=8','chk=0','bump=.009,4,12','bump=.004,.25,1','out='+o]+(['fld='+','.join('%.5g'%x for x in f)] if f else [])+opts
    r=subprocess.run(a,capture_output=True,text=True,cwd='/home/claude/cert').stdout
    if 'NEARBAD' in r or 'fail' in r or 'blow' in r: return None,None
    t=open(o).read().split('\n');nq=int(t[0].split()[0]);K0=np.array([[float(x) for x in l.split()] for l in t[1+nq:1+2*nq]]);N=np.array([[float(x) for x in l.split()] for l in open(o+'.near').read().strip().split('\n')]);return K0,N
if __name__=='__main__':
    R=pickle.load(open(WF,'rb')) if os.path.exists(WF) else weights();r=pickle.load(open('/home/claude/hfion/wide/cmpc.pkl','rb'));YS=sorted(R);Y=[y for y in YS if y<6] if sys.argv[1]=='all' else [min(YS,key=lambda a:abs(a-float(x))) for x in sys.argv[1].split(',')]
    def one(y):
        o=[]
        for m in (0,1,2,3):
            K0,N=K(y,m,sys.argv[2:])
            if K0 is None: o.append((np.inf,np.inf));continue
            W=R[y][m];o.append((y*y*(K0*W).sum(),y*y*(N*W).sum()))
        return y,o
    tot=0;tn=0;fe=0
    with ThreadPoolExecutor(2) as e:
        for y,o in e.map(one,Y):
            i=YS.index(y);a=sum(x[0] for x in o);b=sum(x[1] for x in o);w=r['YL'][i];tot+=a*w;tn+=b*w;fe+=r['cz'][i]*w;print('y %.3f cost %.6f near %.6f FE %.6f  per m'%(y,a,b,r['cz'][i]),' '.join('%.6f'%x[0] for x in o),flush=True)
    print('total %.5f + near %.5f   FE %.5f'%(tot,tn,fe))
