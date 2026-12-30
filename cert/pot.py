import re,sys,numpy as np
from mpmath import mp,mpf,exp
mp.dps=40
L=open('data.txt').read().split('\n');z=None;tau=[]
i=0
T=open('data.txt').read().split()
def find(n): return T.index(n)
k=find('z');n=int(T[k+1]);z=[mpf(x) for x in T[k+2:k+2+n]];k=find('tau');t=[[mpf(T[k+1+a*n+b]) for b in range(n)] for a in range(n)]
for A,a,b in((.009,4,12),(.004,.25,1)):
    for i in range(n):
        w=-A if z[i]==a else A if z[i]==b else 0
        t[i][0]+=w;t[0][i]-=w
print('z',[float(x) for x in z])
def tau(r,y): return sum(exp(-z[i]*r)*t[i][j]*exp(-z[j]*y) for i in range(n) for j in range(n))
R=[.01,.05,.2,.5,1,2,3,4,6,8,10,12,14,17,20,25,32]
print('r      ',*['%8.2f'%r for r in R])
for y in [0,.001,.002,.003,.004,.006,.008,.01,.012,.016,.02,.03,.05,.08]: print('y %.3f'%y,*['%8.3f'%float(tau(mpf(r),mpf(y))) for r in R])
