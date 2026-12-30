import sys,re,numpy as np
sys.set_int_max_str_digits(0)
i=int(sys.argv[1]);D,V=open('dump%d.txt'%i).read().strip().split('\n')
D=int(D,16);V=int(V,16);N,n,q,W,DX=28,19,9,104,27;K=78848
dg=lambda v,j,a,b:((v>>(W*(DX*j+a)))&((1<<W)-1))-b
row=lambda M,r:(M>>(K*r))&((1<<K)-1)
Sm=np.array([[[dg(row(V,r),j,a,1<<40)/2**34 for a in range(13)] for j in range(N)] for r in range(N)])
print('max S0',np.abs(Sm[:,:,0]).max(),np.unravel_index(np.abs(Sm[:,:,0]).argmax(),(N,N)));print('norm by order',[float('%.3g'%np.abs(Sm[:,:,a]).max()) for a in range(13)])
A=np.array([[[dg(row(D,r),j,a,1<<102)/2**70 for a in range(24)] for j in range(N)] for r in range(N)])
G=np.array([[[dg(row(D,N+a),j,k,1<<44)/2**36 for k in range(24)] for j in range(2)] for a in range(q)])
Kv=np.array([2.]*12+[1.]*7);h=int(sys.argv[2]);P=12
X=np.zeros((N,N,27));e=np.array([1]*n+[0]*q)
X[:,:,:24]+=A
for a in range(P+1):
    X[:,:,a]+=(e[:,None]+e[None,:]-1)*Sm[:,:,a]+a*Sm[:,:,a]
    if a: X[:,:,a-1]+=h*a*Sm[:,:,a]
for a in range(P+1):
    for b in range(P+1): X[:,:,a+b]-=Sm[:,:n,a]@(Kv[:,None]*Sm[:n,:,b])
for a in range(P+1):
    for b in range(20):
        if a+b<27:
            T=Sm[:,n:,a]@np.c_[G[:,:,b],np.zeros((q,N-2))];X[:,:,a+b]+=T+T.T
np.set_printoptions(linewidth=220,precision=2)
d=np.array([X[r,r,0] for r in range(N)]);off=np.abs(X).sum(2);print('diag0',d);print('tot-row states',off[:,:n].sum(1)-np.abs(d)*(np.arange(N)<n));print('acc part',off[:,n:].sum(1)-np.abs(d)*(np.arange(N)>=n))
print('order norms',np.abs(X).max((0,1)))
