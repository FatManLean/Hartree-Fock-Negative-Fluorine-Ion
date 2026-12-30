import g2,numpy as np,pickle
from g2 import *
np.set_printoptions(precision=4,linewidth=180,suppress=True)
D=pickle.load(open('datm.pkl','rb'));F=Funs(D);yc,L=.9,13;s=Sec(F,yc,L,0,.05,NE,dict(dw=1e-3,dh=2e-5,dchi=1e-4,ds=1e-3))
ed=grid(yc,.3,14.,.002,60.,1.22,1.35,1.5,NE);xe=nodes(2);x=nodes(2);S=np.zeros((3,s.N,s.N));i0=np.searchsorted(ed*yc,14.)
for a in range(s.nc): S[:,a,a]=.27*yc*ed[i0]
for a in range(s.ne): S[:,s.nc+a,s.nc+a]=s.kf[a]+.98
S[:,s.n:,s.n:]=s.B
n=s.n
for i in range(i0-1,-1,-1):
    c=s.cell(ed[i],ed[i+1]);_,S=s.integ(c,S,xe,x,8,False)
    if ed[i]*yc<.4: r=ed[i]*yc;print('r %.4f'%r,'P00 %.4f 4.5r %.4f'%(S[1,0,0],4.5*r),'P chi',np.diag(S[1])[14:21],'P11 %.3f'%S[1,1,1],'R',np.diag(S[1])[21:])
r0=ed[0]*yc*(1+.05*xe[1]);l_=np.array(s.ls,float);kf=np.array(s.kf,float);Pi=np.diag(np.r_[-l_/2+6e-4+4.5/(l_+1)*r0,-kf+6e-4]);w,v=np.linalg.eigh(S[1,:n,:n]-Pi);print('dP eig',w);print(v[:,0]);print('P block',S[1][np.ix_([0,1,14,15,16,17,18,19,20],[0,1,14,15,16,17,18,19,20])])
