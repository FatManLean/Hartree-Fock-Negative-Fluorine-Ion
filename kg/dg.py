import sys;sys.argv=['x','.3','0','.02','x'];sys.path.insert(0,'/home/claude/kg')
import kx,numpy as np,math
c=kx.Chain(.3,0,11,.02,src='ext');c.steps();N=c.N;q=c.N-c.n
emin=min(min(x[5][3]) for x in c.cells);print('N',N,'er min',emin,'log2 units',math.log2(emin*2**78),'max',max(max(x[5][3]) for x in c.cells))
print('DG allowed (half): log2',math.log2(emin*2**78/2/(N*13*2*q*2.**40)),'=',emin*2**78/2/(N*13*2*q*2.**40)/2**44)
# digits of the couplings beyond 15
O=kx.Operator(c.O,.3,0);F=O.fam
best={}
for t,h,near,qq,Sg,z in c.cells:
    r=t*.3
    for fam in 'AB':
        for g,T in enumerate(F[fam]):
            # polynomial digits of sum a r^n e^{-z r} in x=(rho/r-1)*h
            K=24;tot=np.zeros(K)
            for a,n,zz in T:
                p=np.array([math.comb(n,k)/h**k if k<=n else 0. for k in range(K)]);e=np.array([(-zz*r/h)**k/math.factorial(k) for k in range(K)])*math.exp(-zz*r)
                tot+=a*r**n*np.convolve(p,e)[:K]
            best.setdefault((fam,g),[]).append((abs(tot[15:]).max(),abs(tot[13:]).max(),r,h))
for k,v in best.items():
    m=max(v);print(k,'largest digit >=15: 2^%.1f at r=%.3g h=%d'%(math.log2(m[0]+1e-300),m[2],m[3]), '  >=13: 2^%.1f'%math.log2(max(x[1] for x in v)+1e-300))
