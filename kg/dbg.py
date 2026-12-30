import sys;sys.argv=['x','.3','0','.02','x'];sys.path.insert(0,'/home/claude/kg')
import kx,numpy as np
c=kx.Chain(.3,0,11,.02,src='ext');c.steps();t,h,near,q,Sg,(b,pc,mg,er,th)=c.cells[0];A,G,b2,pc2=c.data(t,h,near)
n,N,a=c.n,c.N,c.q;U=3024;B=1<<40;J=lambda k:sum(1<<(U*j) for j in range(k));m112=(1<<112)-1
R=lambda x,s:int(round(x*2.**s))
Vr=[sum((R(Sg[i,j,0],34)+B)<<(U*j) for j in range(N)) for i in range(N)]
As=[sum((R(A[i,j,k],78)+(1<<110))<<(U*j+112*k) for j in range(N) for k in range(24)) for i in range(N)]
Kl=[2048]*c.nc+[1024]*c.ne;kap=sum(Kl);cg=1<<52;o=0;Jm=m112*J(N);E=1;HH=sum(1<<(112*i+111) for i in range(27*N))
cG=sum(1<<(112*i+52) for i in range(15));g=[sum(R(G[k,c.al[k],i],44)<<(112*i) for i in range(15)) for k in range(a)]
Gn=[sum(cG<<(U*j) for j in range(2))-(g[k]<<(U*c.al[k])) for k in range(a)]
M=(1<<U)-1;cf=lambda X:(X>>(112*o))&Jm;col=lambda V,i:(V>>(U*i))&M
Bk=[k*v for k,v in zip(Kl,Vr)];Va=Vr[n:n+a];be=cf(sum(Bk)*E);ze=cf(sum(Va)*E);g1=cf(sum(Gn)*E);rec=(1<<64)//h
for i in (0,1,2):
    V=Vr[i];X=sum(col(V,k)*w for k,w in enumerate(Bk+Gn));low=i<n
    W=X+HH+(0 if low else V)-(As[i]+o*V+V%(1<<(U*n)));p=cf(W)+((1<<116)-(1<<110)+(1<<107)//rec+B*B*kap+B*o)*J(N)+B*J(n)+a*cg*B*J(2);q_=(0 if low else B*J(N))+B*col(be,i)*J(N)+cg*col(ze,i)*J(2)+B*be+B*g1
    if i<2: Gq=[cG-(g[k] if c.al[k]==i else 0) for k in range(a)];p+=cf(sum(x*y for x,y in zip(Gq,Va)))+a*cg*B*J(N);q_+=B*col(g1,i)*J(N)+cg*ze
    d=[((((p>>(U*j))-(0))&((1<<200)-1))-((q_>>(U*j))&((1<<200)-1))-(1<<116)) for j in range(3)]
    print(i,[x*2.**-78 for x in d],'should be',[-(A[i,j,0]+(1)*Sg[i,j,0]-(Sg[i,:n,0]*c.K)@Sg[:n,j,0]) for j in range(3)])
