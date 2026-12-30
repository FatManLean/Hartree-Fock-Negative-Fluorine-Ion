import sys,os,numpy as np
sys.path[:0]=['/home/claude/proto'];sys.set_int_max_str_digits(0)
src=open('p2.py').read();src=src[:src.index("# ---------------------------------------------------------------- Lean text")]
sys.argv=['p2.py','.3','.02','/tmp/o.lean'];os.environ['GF']='8';exec(src)
def load(i,K=120000):
    D,V=open('dump%d.txt'%i).read().strip().split('\n');D=int(D,16);V=int(V,16);dg=lambda v,j,a,b_:((v>>(W*(DX*j+a)))&((1<<W)-1))-b_;row=lambda M,r:(M>>(K*r))&((1<<K)-1)
    S_=np.array([[[dg(row(V,r),j,a,1<<b)/2**S for a in range(13)] for j in range(N)] for r in range(N)]);A=np.array([[[dg(row(D,r),j,a,1<<(W-2))/2**SA2 for a in range(24)] for j in range(N)] for r in range(N)])
    G=np.array([[[dg(row(D,N+a),j,k,1<<(SG+8))/2**SG for k in range(24)] for j in range(2)] for a in range(q)]);return S_,A,G
np.set_printoptions(linewidth=200,precision=3)
for i in map(int,os.environ['CI'].split(',')):
    t,h,inn,BL,pc,mg,er=cells[i];Sk,A,G=load(i);A2,G2=C.data(t,h,inn,BL,pc);d=np.abs(A-A2);print('cell',i,'r',round(t*y,4),'h',h,'A diff',d.max(),np.unravel_index(d.argmax(),d.shape),'by order',d.max((0,1))[[0,1,2,3,5,8,11,13,14,16,20,23]],'G diff',np.abs(G-G2).max(),np.unravel_index(np.abs(G-G2).argmax(),G.shape))
    w=np.argwhere(d.max(2)>1e-6);print(' ',[(int(a),int(b_),float('%.2g'%d[a,b_].max())) for a,b_ in w][:20])
S0f=Sm
for i in range(20):
    t,h,inn,BL,pc,mg,er=cells[i];A2,G2=C.data(t,h,inn,BL,pc);Sf,G_=C.gen(S0f,A2,G2,h,mg)
    if i in map(int,os.environ['CI'].split(',')):
        Sk,A,G=load(i);print('GEN cell',i,'S diff by order',np.abs(Sk-Sf).max((0,1)));print('   S float by order',np.abs(Sf).max((0,1)));w=np.argwhere(np.abs(Sk-Sf)[:,:,:].max(2)>1e-5);print('   where',w[:12].tolist())
        for o_ in range(13):
            d=np.abs(Sk-Sf)[:,:,o_]
            if d.max()>1e-6: print('   first bad order',o_,'at',np.unravel_index(d.argmax(),d.shape),Sk[:,:,o_].flat[d.argmax()],Sf[:,:,o_].flat[d.argmax()]);break
    S0f=C.nxt(Sf)
