import pickle,numpy as np
fun,b=pickle.load(open('fun.pkl','rb'))
def col(T):
    d={}
    for a,n,z in T: d[(n,z)]=d.get((n,z),0)+a
    return [(a,n,z) for (n,z),a in sorted(d.items())]
phi=lambda T:col([(1.5*a+n*a,n,z) for a,n,z in T]+[(-a*z,n+1,z) for a,n,z in T])
x=np.exp(np.linspace(np.log(1e-3),np.log(40),60001));ev=lambda T:sum(a*x**n*np.exp(-z*x) for a,n,z in T);lx=np.log(x);ip=lambda A,B:np.trapezoid(ev(A)*ev(B)*x,lx)
def loss(B,ps,gs):
    F=[phi(fun[q]) for q in ps+gs];k=len(ps);G=np.array([[ip(p,q) for q in F] for p in F]);Q=np.zeros((2*k,2*k));Q[:k,:k]=B;Q[:k,k:]=np.eye(k);Q[k:,:k]=np.eye(k)
    w,U=np.linalg.eigh(G);S=U@np.diag(np.sqrt(w))@U.T;e,V=np.linalg.eigh(S@Q@S);Si=np.linalg.inv(S);o=[]
    for lam,v in zip(e,V.T):
        if lam>1e-6: c=Si@v;o.append((lam/4,col([(c[i]*a,n,z) for i in range(2*k) for a,n,z in F[i]])))
    return o
l0=loss(b[0],('P0','P1'),('g0','g1'));l1=loss(b[1],('P2',),('g2',));print('b',b[0].tolist(),b[1].tolist(),'loss weights',[float(t[0]) for t in l0+l1]);assert len(l0)==2 and len(l1)==1
s=open('data.txt').read()
with open('data_r.txt','w') as o:
    o.write(s)
    for i,(lam,T) in enumerate(l0+l1):
        o.write('L%d %d\n'%(i,len(T)))
        for a,n,z in T: o.write('%.17g %d %.17g\n'%(a*np.sqrt(lam),n,z))
