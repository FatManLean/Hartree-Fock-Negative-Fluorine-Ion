import sys
from gen import *
import cz,rx
from rx import CT
rx.CRU=2;rx.SPH=1;D=pickle.load(open('datm.pkl','rb'));F=Funs(D);T=CT(D);y=float(sys.argv[1]);L=13;d=.05
for tc,h in ((.7,.099),(.87,.05),(.93,.03),(.97,.01),(.99,.003),(1.01,.003),(1.03,.01),(1.07,.03),(1.13,.05),(1.4,.099),(2.,.099)):
    c,R,M,E,(G,rh)=cellmats(F,y,d,tc,h,L,0);r=tc*y;M0,A,K,B,dm,G0=cz.build(T,y,L,0,np.array([r]));base=M[0,0].diagonal()+rh;true=M0[0].diagonal()[:14]*r*r;pen=base-true
    print('t %.3f'%tc,'Gr2 %.1f/%.1f'%(2*G[0,0]-np.abs(G).sum(),G0[0]*r*r),'pen/r2 cell',np.round(rh[[0,1,3,6,10,13]]/r**2,4),'cz',np.round(pen[[0,1,3,6,10,13]]/r**2,4))
