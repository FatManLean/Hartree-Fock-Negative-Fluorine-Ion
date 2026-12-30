"""true cost of the certificate for the hole z-up from the K matrices of cert.cpp.  python3 costk.py Ys|all [opts]"""
import sys,os,subprocess,pickle,numpy as np
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0,'/home/claude/cert');import fs2
Q=[(0,'P0',-1),(0,'P1',-1),(0,'H0',1),(0,'H1',1),(0,'K0',1),(0,'K1',1),(1,'P2',-1),(1,'H2',1),(1,'Y2',1),(2,'J0',1),(2,'J1',1),(2,'K0f',1),(2,'K1f',1),(3,'Y2f',1)]
WF=sys.argv[3]
def weights(v,dirs_):
    os.chdir('/home/claude/hfion/wide')
    sys.path.insert(0,'/home/claude/hfion/wide');os.environ['SM']='1'
    from cost import CT,SRC,YS,leggauss
    D=pickle.load(open(sys.argv[1],'rb'));T=CT(D);S=SRC(T,v);fun,_=pickle.load(open(sys.argv[2],'rb'));z,w=leggauss(8);dirs=dirs_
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
if __name__=='__main__':
    from numpy.polynomial.legendre import leggauss as lg
    z,w=lg(5);nf=7;dd=[((np.sqrt(1-a*a)*np.cos(f),np.sqrt(1-a*a)*np.sin(f),a),2*np.pi*b/nf) for a,b in zip(z,w) for f in 2*np.pi*(np.arange(nf)+.3)/nf]
    V={'zup':[[0,0],[0,0],[1,0]],'plus':[[1,0],[1j,0],[0,0]],'xu_yd':[[1,0],[0,1],[0,0]],'xu_iyd':[[1,0],[0,1j],[0,0]],'plus_zd':[[1,0],[1j,0],[0,1]],'zu_xd2':[[0,2],[0,0],[1,0]],'hedge':[[0,1],[0,-1j],[1,0]],'mix':[[1,.3],[.2j,1j],[.5,-.7]]}
    base=WF
    for k,v in V.items():
        WF=base+'_'+k+'.pkl';weights(np.array(v,complex),dd);print(k,'done',__import__('time').strftime('%H:%M:%S'),flush=True)
