"""all radial functions of the certificate as sums of c r^n exp(-z r); writes data.txt for cert.cpp"""
import sys,os,pickle,numpy as np
sys.path.insert(0,'/home/claude/hfion/wide');os.chdir('/home/claude/hfion/wide');os.environ['SM']='1'
from math import factorial as F_
from mdl import Funs
import rx
D=pickle.load(open(sys.argv[1] if len(sys.argv)>1 else 'datn.pkl','rb'));f=Funs(D);col=f.col
q=lambda A,B:sum(a*b*F_(n+m)/(z+w)**(n+m+1) for a,n,z in A for b,m,w in B)
mulT=lambda A,B:col([(a*b,n+m,z+w) for a,n,z in A for b,m,w in B]);sc=lambda s,A:[(s*a,n,z) for a,n,z in A];sh=lambda A,k:[(a,n+k,z) for a,n,z in A];add=lambda *A:col([t for a in A for t in a])
def Y(k,T):
    """r^(k+1) * Y_k[f] , Y_k[f]=r^(-k-1) int_0^r f s^k + r^k int_r^oo f s^(-k-1): returns EP with constant term z=0"""
    o=[]
    for a,n,z in T:
        N=n+k;o.append((a*F_(N)/z**(N+1),0,0.))
        for j in range(N+1): o.append((-a*F_(N)/F_(j)/z**(N+1-j),j,z))
        M=n-k-1;assert M>=0
        for j in range(M+1): o.append((a*F_(M)/F_(j)/z**(M+1-j),j+2*k+1,z))
    return col(o)
P=f.p;d2=lambda T:col([(a*n*(n-1),n-2,z) for a,n,z in T if n>1]+[(-2*a*n*z,n-1,z) for a,n,z in T if n>0]+[(a*z*z,n,z) for a,n,z in T])
rho=add(sc(2,f.sq[0]),sc(2,f.sq[1]),sc(6,f.sq[2]));eta=[]
for c,(n,z) in zip(D['et'],D['ez']): n=int(n);eta.append((c*(2*z)**(n+1)/F_(n),n,2*z))
J=sh(Y(0,rho),-1);Ve=sh(Y(0,eta),-1);p2=f.sq[2];U=add(sh(Y(0,p2),-1),sc(.4,sh(Y(2,p2),-3)))
W0=add([(-9.,-1,0.)],J,sc(-1,U),sc(-1,Ve),[(f.mu,0,0.)])
def Kp(l,i):
    o=[]
    for a in range(3):
        la=1 if a==2 else 0
        for k in range(abs(l-la),l+la+1,2): o+=sc((2*la+1)*rx.C3f(l,k,la),mulT(P[a],sh(Y(k,mulT(P[a],P[i])),-k-1)))
    return col(o)
def Fp(i):
    l=1 if i==2 else 0;return add(sc(-.5,d2(P[i])),sc(l*(l+1)/2,sh(P[i],-2)),sc(-9.,sh(P[i],-1)),mulT(J,P[i]),sc(-1,mulT(Ve,P[i])),sc(-1,Kp(l,i)))
def Q(l,T):
    for a in ((0,1) if l==0 else (2,)): T=add(T,sc(-q(P[a],T),P[a]))
    return T
Y0p=sh(Y(0,p2),-1);H=[Q(0,add(Fp(0),sc(-1,mulT(Y0p,P[0])))),Q(0,add(Fp(1),sc(-1,mulT(Y0p,P[1])))),Q(1,add(Fp(2),sc(-1,mulT(sh(Y(0,p2),-1),P[2]))))]
K1=[mulT(P[2],sh(Y(1,mulT(P[2],P[i])),-2)) for i in (0,1)];J2=[mulT(sh(Y(2,p2),-3),P[i]) for i in (0,1)];pY2=mulT(sh(Y(2,p2),-3),P[2])
g3=mulT(U,P[2]);g3=add(g3,sc(-f.g3c,P[2]))
fun=dict(W0=W0,P0=P[0],P1=P[1],P2=P[2],g0=f.g[0],g1=f.g[1],g2=g3,H0=H[0],H1=H[1],H2=H[2],K0=Q(0,K1[0]),K1=Q(0,K1[1]),K0f=K1[0],K1f=K1[1],J0=J2[0],J1=J2[1],Y2=Q(1,pY2),Y2f=pY2,h01=add(f.sq[0],f.sq[1]),pp=p2)
ev=lambda T,r:sum(a*r**n*np.exp(-z*r) for a,n,z in T)
if __name__=='__main__':
    T=rx.CT(D);r=np.array([.05,.3,1.,3.,8.]);print('W0',ev(W0,r),T.pot(r)/r);print('g2',ev(g3,r));print({k:len(v) for k,v in fun.items()});print({k:min(n for _,n,_ in v) for k,v in fun.items()})
    print('ortho',[[round(q(P[a],H[i]),12) for a in ((0,1) if i<2 else (2,))] for i in range(3)])
    with open('/home/claude/certp/data.txt','w') as o:
        for k,v in fun.items():
            o.write('%s %d\n'%(k,len(v)))
            for a,n,z in v: o.write('%.17g %d %.17g\n'%(a,n,z))
        o.write('b0 %.17g %.17g %.17g\nb1 %.17g\n'%(f.b[0][0,0],f.b[0][0,1],f.b[0][1,1],f.b[1][0,0]))
        z=D['z'];o.write('z %d\n'%len(z)+' '.join('%.17g'%a for a in z)+'\n')
        for n in ('tau','Om'): o.write(n+'\n'+'\n'.join(' '.join('%.17g'%a for a in r_) for r_ in D[n])+'\n')
    pickle.dump((fun,f.b),open('/home/claude/certp/fun.pkl','wb'))
