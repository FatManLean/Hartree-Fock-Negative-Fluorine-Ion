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
np.set_printoptions(linewidth=220,precision=5,suppress=False)
print('A00',A[0,0,:8]);print('A11',A[1,1,:8]);print('A01',A[0,1,:6]);print('A0f',A[0,12:15,:4]);print('S order0..2 row0',Sm[0,:5,:3]);
for a in range(9): print('G',a,G[a,0,:5],G[a,1,:5])
