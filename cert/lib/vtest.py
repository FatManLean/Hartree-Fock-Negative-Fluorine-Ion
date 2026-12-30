import sys;from cost import *
dat='datn.pkl';z,w=leggauss(7);nf=8;dirs=[((np.sqrt(1-a*a)*np.cos(f),np.sqrt(1-a*a)*np.sin(f),a),2*np.pi*b/nf) for a,b in zip(z,w) for f in (np.arange(nf)+.3)*2*np.pi/nf]
r=pickle.load(open('cmpc.pkl','rb'))
def V(k):
    v=np.zeros((3,2),complex)
    if k==0: v[2,0]=1
    if k==1: v[0,0]=1;v[1,0]=1j
    if k==2: v[0,0]=1;v[1,1]=1
    if k==3: v[2,0]=1;v[0,1]=1;v[1,1]=1j          # J=1/2-like  z up + (x+iy) down
    if k==4: v[0,0]=1;v[1,0]=1j;v[2,1]=1
    return v
D=pickle.load(open(dat,'rb'));T=CT(D);S=[SRC(T,V(k)) for k in range(5)]
def one(i):
    y=YS[i];out=[]
    for s in S:
        src=s.sources(y,dirs);tot=0
        for m in (0,1,2,3):
            r_=ric(T,y,LYF(y),m,.002,D["FLD"].get(y),src=src(m),nst=2000 if y<14 else 7000)
            c=float(np.array(s.w)@r_[1]) if len(s.w) and r_[0] else 0.;tot+=c
        out.append(tot*y*y)
    return out
T_=np.zeros(5)
for i in [int(a) for a in sys.argv[1].split(',')]:
    o=np.array(one(i));T_+=o*r['YL'][i];print('y %.3f'%YS[i],np.round(o,6),'FE',round(r['cz'][i],6),flush=True)
print('sum',T_)
