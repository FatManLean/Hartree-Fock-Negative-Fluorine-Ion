"""my own test of |int |u|^2/|x-y e| - int |u|^2/|x|| <= y int |grad u|^2 : random gaussian mixtures (complex, off centre), exact formulas for gaussians"""
import numpy as np
from math import erf,pi,sqrt,exp
rng=np.random.default_rng(1);worst=0
def boys0(x): return 1-x/3 if x<1e-10 else .5*sqrt(pi/x)*erf(sqrt(x))
for trial in range(3000):
    n=rng.integers(1,5);a=10**rng.uniform(-1,3,n);R=rng.normal(size=(n,3))*10**rng.uniform(-2.5,0);c=rng.normal(size=n)+1j*rng.normal(size=n);y=10**rng.uniform(-3,0)
    T=0;C0=0;C1=0
    for i in range(n):
        for j in range(n):
            p=a[i]+a[j];m=a[i]*a[j]/p;d2=((R[i]-R[j])**2).sum();P=(a[i]*R[i]+a[j]*R[j])/p;S=(pi/p)**1.5*exp(-m*d2);w=(c[i].conjugate()*c[j]).real
            T+=w*S*m*(6-4*m*d2);f=lambda Q:2*pi/p*exp(-m*d2)*boys0(p*((P-Q)**2).sum());C0+=w*f(np.zeros(3));C1+=w*f(np.array([0,0,y]))
    if T>1e-9: worst=max(worst,abs(C1-C0)/(y*T))
print('largest ratio |C(y)-C(0)|/(y T) in 3000 tests: %.4f (must stay below 1)'%worst)
