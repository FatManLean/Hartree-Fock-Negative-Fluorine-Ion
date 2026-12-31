"""Do the eight stored orientation weights obey  W = A + B X + C d  (three reference orientations determine all others)?"""
import pickle,numpy as np
names={'zup':[[0,0],[0,0],[1,0]],'plus':[[1,0],[1j,0],[0,0]],'xu_yd':[[1,0],[0,1],[0,0]],'xu_iyd':[[1,0],[0,1j],[0,0]],'plus_zd':[[1,0],[1j,0],[0,1]],'zu_xd2':[[0,2],[0,0],[1,0]],'hedge':[[0,1],[0,-1j],[1,0]],'mix':[[1,.3],[.2j,1j],[.5,-.7]]}
D={k:pickle.load(open('/home/claude/ops/s/Wv_%s.pkl'%k,'rb')) for k in names}
def inv(V):
    V=np.array(V,complex);V/=np.linalg.norm(V);return np.linalg.norm(V.T@V)**2,np.linalg.det(V.conj().T@V).real
I={k:inv(v) for k,v in names.items()};ys=sorted(D['zup'])
R,C,M=D['zup'],D['plus'],D['xu_yd']
print(I)
for k in names:
    X,d=I[k];mx=0;sc=0
    for y in ys:
        for m in range(4):
            a=np.array(C[y][m]);b=np.array(R[y][m])-a;c=4*np.array(M[y][m])-2*(np.array(R[y][m])+a)
            e=np.abs(np.array(D[k][y][m])-(a+b*X+c*d)).max();mx=max(mx,e/max(1e-30,np.abs(np.array(R[y][m])).max()));
    print('%-8s X %.4f d %.4f largest relative deviation %.2e'%(k,X,d,mx))
