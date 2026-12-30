"""export one cell as Lean numerals and check it with exact integers in python (same algorithm as the kernel)"""
import sys,pickle,io,contextlib,numpy as np,gen
s=32;W=108
def run(y,L,m,p,q,d,idx,res):
    D=pickle.load(open('datm.pkl','rb'));F=gen.Funs(D);gen.DBG=[]
    N=(.15,.1,.065,.043,.028,.018,.012,.0075,.0045,.0027,.0015,.0007)
    MM=[];old=gen.defect
    def df(P,Q,R,M,rF,kv,r_,h): MM.append((M,rF,kv,r_,h));return old(P,Q,R,M,rF,kv,r_,h)
    gen.defect=df
    with contextlib.redirect_stdout(io.StringIO()): out,bad=gen.run(F,y,L,m,p,q,d=d,sub=8,near=N,res=res,q0=11/9)
    tc,h,_,_,_,C=gen.DBG[idx];M,rF,kv,r_,h=MM[idx];return tc,h,C,M,rF,kv,r_,out[idx]
if __name__=='__main__':
    tc,h,C,M,rF,kv,r_,o=run(2.6,13,0,10,9,.025,int(sys.argv[1]),dict(dw=5e-4,dh=2e-5,dchi=1e-4,ds=1e-3,dh2=2e-4,ds2=1e-3));print(o)
    N_=C.shape[2];n=len(kv);ns=N_-n;p,q=C.shape[0]-1,C.shape[1]-1;Dx,De=2*p+2,2*q+2;big=lambda v,sh:int(np.rint(np.float64(v)*2.0**20))*2**(sh-20) if 0 else int(np.longdouble(v)*np.longdouble(2)**sh)
    lf=lambda i,j:[sum(big(C[a,b,i,j],s)<<(W*b) for b in range(q+1)) for a in range(p+1)]
    pk=lambda A,sh:sum(big(A[a,b],sh)<<(W*(b+De*a)) for a in range(A.shape[0]) for b in range(A.shape[1]))
    H=round(1/h)            # 1/h in units 2^-12
    def blob(name,L):
        with open('/home/claude/ks/%s.bin'%name,'wb') as f:
            for z in L: z=int(z);b=abs(z).to_bytes((abs(z).bit_length()+7)//8 or 1,'little');f.write(bytes([z<0])+len(b).to_bytes(4,'little')+b)
    blob('L',[c for i in range(N_) for j in range(N_) for c in lf(min(i,j),max(i,j))]);blob('M',[pk(M[:,:,i,j],2*s) for i in range(n) for j in range(n)]);blob('F',[pk(rF[:,:,a,j],s) for a in range(ns) for j in range(n)]);blob('c',[pk(r_,s),H]);import cm;r2F=np.zeros((rF.shape[0]+1,rF.shape[1]+1)+rF.shape[2:]);r2F[:-1,:-1]+=r_[0,0]*rF;r2F[1:,:-1]+=r_[1,0]*rF;r2F[:-1,1:]+=r_[0,1]*rF;r2F[1:,1:]+=r_[1,1]*rF;blob('F2',[pk(r2F[:,:,a,j],s) for a in range(ns) for j in range(n)]);blob('k',kv);full_=lambda I,J:[c for i in I for j in J for c in lf(min(i,j),max(i,j))];blob('P',full_(range(n),range(n)));blob('Q',full_(range(n,N_),range(n)));blob('R',full_(range(n,N_),range(n,N_)))
    BIAS=2**42;lb=lambda i,j:[sum((big(C[a,b,i,j],s)+BIAS)<<(W*b) for b in range(q+1)) for a in range(p+1)]
    fb=lambda I,J:[c for i in I for j in J for c in lb(min(i,j),max(i,j))];blob('Pb',fb(range(n),range(n)));blob('Qb',fb(range(n,N_),range(n)));blob('Rb',fb(range(n,N_),range(n,N_)))
    # KON: everything for PK.cellck
    b_=42;q1,p1=q+1,p+1;rep_=lambda m,k:sum(m<<(W*i) for i in range(k));fl=lambda i,j:[sum((big(C[a,b,i,j],s)+2**b_)<<(W*b) for b in range(q1)) for a in range(p1)]
    blob('U',[c for i in range(N_) for j in range(i,N_) for c in fl(i,j)]);Yb=W*De*Dx
    Mm=[[pk(M[:,:,i,j],2*s) for j in range(n)] for i in range(n)];F1m=[[pk(rF[:,:,a,j],s) for j in range(n)] for a in range(ns)];F2m=[[pk(r2F[:,:,a,j],s) for j in range(n)] for a in range(ns)];rw=lambda r:sum(z<<(Yb*j) for j,z in enumerate(r))
    blob('Mr',[rw(r) for r in Mm]);blob('F1r',[rw(r) for r in F1m]);blob('F2r',[rw(r) for r in F2m]);blob('F1t',[F1m[a][i] for i in range(n) for a in range(ns)]);blob('F2t',[F2m[a][i] for i in range(n) for a in range(ns)])
    size=De*Dx*n;blob('kon',[1<<(W*De),1<<Yb,1<<W,(1<<W)-1,1<<(W-1),(1<<(W-1))*((1<<(W*size))-1)//((1<<W)-1),H+(1<<(W*De)),1<<s,1<<(2*s),-sum(rep_(2**b_,q1)<<(W*De*a) for a in range(p1)),-sum((a+1)*rep_(2**b_,q1)<<(W*De*a) for a in range(p)),pk(r_,s)])
    print('dims',n,ns,'slots',Dx,De,'1/h',1/h)
