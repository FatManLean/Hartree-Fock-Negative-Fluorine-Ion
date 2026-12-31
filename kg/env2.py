"""envelopes in r of ALL interpolation losses (W, multiplier, exchange, rank terms) for classes of distances: sums of exponentials"""
exec(open('/home/claude/kg/env.py').read().split("m=int(.03/")[0])
F=eps.fun;D=eps.D;ev=eps.ev;lr=eps.lr
I=lambda f:np.trapezoid(f*r,lr)
def dd(P): return .75*P+3*D(P)+(D(D(P))-D(P))
def cross(ps,gs,b):
    P=[ev(F[k],r) for k in ps+gs];k=len(ps);P2=[dd(p) for p in P];cr=0
    for i in range(k):
        A=sum(b[i,j]*P2[j] for j in range(k))+P2[k+i]
        for f,g in ((P[i],A),(P[k+i],P2[i])):
            # best weight between the two factors: |f|I(|g|)+|g|I(|f|)
            cr=cr+abs(f)*I(abs(g))+abs(g)*I(abs(f))
    return cr
b0=np.array([[F['b0'][0],F['b0'][1]],[F['b0'][1],F['b0'][2]]]);b1=np.array([[F['b1'][0]]])
rk=np.maximum(8*eps.rk0+cross(('P0','P1'),('g0','g1'),b0),8*eps.rk1+cross(('P2',),('g2',),b1))/8
S=S+rk[None]
m=int(.03/(eps.lr[1]-eps.lr[0]));mx=lambda e:np.array([e[max(0,i-m):i+m+1].max() for i in range(len(e))])
CL=json.loads(sys.argv[1]);Z=[0,.25,.5,.75,1,1.5,2,3,4,6,8,12,16,24,32,48,64]
B=np.array([r**k*np.exp(-z*r) for z in Z for k in (0,1,2) if z>0 or k==0]).T;nm=[(k,z) for z in Z for k in (0,1,2) if z>0 or k==0];out=[]
for a,b in CL:
    e=mx(S[(ys>=a*.97)&(ys<=b*1.03)].max(0))*1.03+.03;w=1/(e+.3);idx=slice(None,None,5);A=B[idx];ei=e[idx];wi=w[idx];n=B.shape[1];c=np.r_[np.zeros(2*n)+1e-5,1]
    Ab=np.r_[np.c_[-A,A,np.zeros(len(A))],np.c_[A*wi[:,None],-A*wi[:,None],-np.ones(len(A))]];bb=np.r_[-ei,ei*wi];s=linprog(c,A_ub=Ab,b_ub=bb,bounds=[(0,2000)]*(2*n)+[(0,None)],method='highs');x=s.x[:n]-s.x[n:2*n];E=B@x
    print('class',a,b,'worst relative excess %.3f'%s.x[-1],'terms',int((abs(x)>1e-7).sum()),'min slack %.3f'%(E-e).min(),'coef',np.abs(x).max())
    R=[.001,.01,.03,.1,.2,.3,.5,.8,1.2,1.8,2.5,4,6,8,10,12,15,20];print('  sup',' '.join('%6.2f'%v for v in np.interp(R,r,e)));print('  E  ',' '.join('%6.2f'%v for v in np.interp(R,r,E)))
    out.append(dict(a=a,b=b,T=[(float(v),k,float(z)) for v,(k,z) in zip(x,nm) if abs(v)>1e-7]))
json.dump(out,open('/home/claude/kg/env2.json','w'))
