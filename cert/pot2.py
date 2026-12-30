exec(open('pot.py').read().split("R=[.01")[0])
import numpy as np
D={};i=0
while i<len(T):
    try: float(T[i]);i+=1;continue
    except ValueError: pass
    nm=T[i]
    if nm in('b0','b1','z','tau','Om'): break
    c=int(T[i+1]);D[nm]=[(mpf(T[i+2+3*k]),int(T[i+3+3*k]),mpf(T[i+4+3*k])) for k in range(c)];i+=2+3*c
W=lambda r:sum(a*mpf(r)**n*exp(-z_*r) for a,n,z_ in D['W0'])
cl=lambda x:min(32,max(.012,x))
R=[1,2,3,4,5,6,7,8,10,12,14,17,20,24,28,32,40,60,1000]
print('r     ',*['%7.1f'%r for r in R]);print('W0    ',*['%7.3f'%float(W(r)) for r in R])
for y in (12,16,20,24,28,32): print('y %4d'%y,*['%7.3f'%float(W(r)+tau(mpf(cl(r)),mpf(cl(y)))) for r in R])
