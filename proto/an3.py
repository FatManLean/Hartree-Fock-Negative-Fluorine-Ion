import sys,re,numpy as np
sys.set_int_max_str_digits(0)
exec(open('an.py').read().split("print('max S0'")[0].replace("int(sys.argv[1])","I_").replace("i=I_","i=I_")) if False else None
def load(i):
    D,V=open('dump%d.txt'%i).read().strip().split('\n');D=int(D,16);V=int(V,16);N,n,q,W,DX=28,19,9,104,27;K=102400
    dg=lambda v,j,a,b:((v>>(W*(DX*j+a)))&((1<<W)-1))-b
    row=lambda M,r:(M>>(K*r))&((1<<K)-1)
    S=np.array([[[dg(row(V,r),j,a,1<<40)/2**34 for a in range(13)] for j in range(N)] for r in range(N)])
    A=np.array([[[dg(row(D,r),j,a,1<<102)/2**70 for a in range(24)] for j in range(N)] for r in range(N)])
    G=np.array([[[dg(row(D,N+a),j,k,1<<44)/2**36 for k in range(24)] for j in range(2)] for a in range(q)])
    return S,A,G
def resid(S,A,G,h,N=28,n=19,q=9,P=12):
    Kv=np.array([2.]*12+[1.]*7);X=np.zeros((N,N,27));e=np.array([1]*n+[0]*q);X[:,:,:24]+=A
    for a in range(P+1):
        X[:,:,a]+=(e[:,None]+e[None,:]-1)*S[:,:,a]+a*S[:,:,a]
        if a: X[:,:,a-1]+=h*a*S[:,:,a]
    for a in range(P+1):
        for b in range(P+1): X[:,:,a+b]-=S[:,:n,a]@(Kv[:,None]*S[:n,:,b])
    for a in range(P+1):
        for b in range(20):
            if a+b<27: T=S[:,n:,a]@np.c_[G[:,:,b],np.zeros((q,N-2))];X[:,:,a+b]+=T+T.T
    return X
if __name__=='__main__':
    np.set_printoptions(linewidth=200,precision=2)
    for a in sys.argv[1:]:
        i,h=map(int,a.split(':'));S,A,G=load(i);X=resid(S,A,G,h)
        d=np.array([X[r,r,0] for r in range(28)]);off=np.abs(X).sum((1,2))-np.abs(d)
        bad=[r for r in range(28) if off[r]>d[r]]
        print('cell',i,'h',h,'rows failing (float)',[(r,float('%.3g'%d[r]),float('%.3g'%off[r])) for r in bad]);print('  coefficient sizes by order',np.abs(X-0).max((0,1))[[0,1,2,8,10,11,12,13,14,16,18,20]])
        if bad:
            r=max(bad,key=lambda r:off[r]/abs(d[r]));print('  worst row',r,'by order',np.array([np.abs(X[r,:,k]).sum()-(abs(d[r]) if k==0 else 0) for k in range(27)])[[0,1,2,3,10,11,12,13,14,15,16,18,20]],'| A,S,K top coeffs',float('%.2g'%np.abs(A[r,:,12:]).sum()))
        print('  S top coefs',np.abs(S).max((0,1))[[0,1,2,4,6,8,10,11,12]])
