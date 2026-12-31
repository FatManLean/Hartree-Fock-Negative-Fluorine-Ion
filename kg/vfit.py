"""V(r) = sum c_j r^k exp(-z r), c_j >= 0, above 1.1*(exchange+rest)/8 over +-3 percent"""
import sys;sys.argv=['x'];sys.path.insert(0,'/home/claude/kg')
import loss,numpy as np,json
from scipy.optimize import linprog
r,lr=loss.r,loss.lr;print('tail',[(round(float(x),1),float(np.interp(x,r,(loss.eps.ex+loss.rest)/8)),float(np.interp(x,r,loss.rest/8))) for x in (8,12,16,20,25,30)]);m=int(.03/(lr[1]-lr[0]));e=(loss.eps.ex+loss.rest)/8*1.1+.01*np.exp(-r/2);e=np.array([e[max(0,i-m):i+m+1].max() for i in range(len(e))])
Z=[.25,.5,.75,1,1.5,2,3,4,6,8,12,16,24,32];B=np.array([r**k*np.exp(-z*r) for z in Z for k in (0,1,2)]).T;nm=[(k,z) for z in Z for k in (0,1,2)];w=1/(e+.3);ix=np.where(r<25)[0][::3]
A=B[ix];n=A.shape[1];nw=B.max(0);B=B/nw;A=A/nw;Ab=np.r_[np.c_[-A,np.zeros(len(A))],np.c_[A*w[ix][:,None],-np.ones(len(A))]];s=linprog(np.r_[np.zeros(n)+1e-6,1],A_ub=Ab,b_ub=np.r_[-e[ix],(e*w)[ix]],bounds=[(0,None)]*(n+1),method='highs')
print(s.status,s.message);T=[(round(float(v/q)*1.003+5e-4,3),k,float(z)) for v,q,(k,z) in zip(s.x,nw,nm) if v>1e-6];E=sum(a*r**k*np.exp(-z*r) for a,k,z in T);print('excess',s.x[-1],'min slack',(E-e).min(),T)
R=[.001,.01,.03,.1,.2,.3,.5,.8,1.2,1.8,2.5,4,6,8,10,15];print(' '.join('%6.2f'%v for v in np.interp(R,r,e)));print(' '.join('%6.2f'%v for v in np.interp(R,r,E)))
json.dump(T,open('/home/claude/kg/V.json','w'))
