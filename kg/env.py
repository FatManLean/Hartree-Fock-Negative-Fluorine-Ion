"""envelopes in r of the interpolation loss for classes of distances: sums of exponentials"""
import os,sys,json;os.environ['OPERATOR']='s';os.environ['RK']='0';os.environ['LA']='1000'
sys.path.insert(0,'/home/claude/hartree-fock-negative-fluorine-ion/cert/kernel')
import eps,numpy as np
from scipy.optimize import linprog
r=eps.r;ys=np.exp(np.linspace(np.log(.012),np.log(20),900))
z=eps.z;tau=eps.tau
def et(y):   # analytic second derivative of s^2 tau(rs,ys) at s=1, no clipping of y
    on=(r>.0119)&(r<20.2);Er=np.exp(-np.outer(r,z));ey=np.exp(-z*y);ar=np.outer(r,z);ay=z*y
    # f(s)=s^2 e^{-(a+b)s}: f''=2-4(a+b)+(a+b)^2
    T0=Er@tau@ey;T1=(Er*ar)@tau@ey+Er@tau@(ey*ay);T2=(Er*ar**2)@tau@ey+2*(Er*ar)@tau@(ey*ay)+Er@tau@(ey*ay**2)
    return (2*T0-4*T1+T2)*on
S=np.array([np.maximum(0,eps.eW+et(y))+eps.ex for y in ys])/8
m=int(.03/(eps.lr[1]-eps.lr[0]));mx=lambda e:np.array([e[max(0,i-m):i+m+1].max() for i in range(len(e))])
CL=[(0,.25),(.25,1.2),(1.2,2.5),(2.5,5),(5,99)] if len(sys.argv)<2 else json.loads(sys.argv[1])
Z=[0,.25,.5,.75,1,1.5,2,3,4,6,8,12,16,24,32,48,64]
B=np.array([r**k*np.exp(-z*r) for z in Z for k in (0,1,2) if z>0 or k==0]).T;nm=[(k,z) for z in Z for k in (0,1,2) if z>0 or k==0]
out=[]
for a,b in CL:
    e=mx(S[(ys>=a*.97)&(ys<=b*1.03)].max(0))*1.03+.03;w=1/(e+.3)
    # minimise max of (E-e)*w subject to E>=e, small coefficients
    idx=slice(None,None,5);A=B[idx];ei=e[idx];wi=w[idx];n=B.shape[1];c=np.r_[np.zeros(2*n)+1e-5,1]
    Ab=np.r_[np.c_[-A,A,np.zeros(len(A))],np.c_[A*wi[:,None],-A*wi[:,None],-np.ones(len(A))]];bb=np.r_[-ei,ei*wi]
    s=linprog(c,A_ub=Ab,b_ub=bb,bounds=[(0,2000)]*(2*n)+[(0,None)],method='highs');x=s.x[:n]-s.x[n:2*n];E=B@x
    print('class',a,b,'worst relative excess %.3f'%s.x[-1],'terms',int((abs(x)>1e-7).sum()),'min slack %.3f'%(E-e).min(),'coef',np.abs(x).max())
    R=[.001,.01,.03,.1,.2,.3,.5,.8,1.2,1.8,2.5,4,6,8,10,12,15,20];print('  sup',' '.join('%6.2f'%v for v in np.interp(R,r,e)));print('  E  ',' '.join('%6.2f'%v for v in np.interp(R,r,E)))
    out.append(dict(a=a,b=b,T=[(float(v),k,float(z)) for v,(k,z) in zip(x,nm) if abs(v)>1e-7]))
json.dump(out,open('/home/claude/kg/env.json','w'))
