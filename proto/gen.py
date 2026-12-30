"""prototype: one distance, one sector m=0, constant L: writes Lean text with constants and cells"""
import sys,os,math,numpy as np
from fractions import Fraction as Q
sys.set_int_max_str_digits(0)
def load(fn='/home/claude/certp/data_q0300.txt'):
    T=open(fn).read().split();k=0;F={}
    while k<len(T):
        nm=T[k];k+=1
        if nm=='b0': F[nm]=[float(x) for x in T[k:k+3]];k+=3
        elif nm=='b1': F[nm]=[float(T[k])];k+=1
        elif nm in('tau','Om'): F[nm]=np.array(T[k:k+324],float).reshape(18,18);k+=324
        elif nm=='z': c=int(T[k]);k+=1;F[nm]=[float(x) for x in T[k:k+c]];k+=c
        else: c=int(T[k]);k+=1;F[nm]=[(float(T[k+3*i]),int(T[k+3*i+1]),float(T[k+3*i+2])) for i in range(c)];k+=3*c
    return F
F=load();ev=lambda T,r:sum(a*r**n*np.exp(-z*r) for a,n,z in T)
WD,SD,SA,DD,QE=176,60,44,24,14
Y1=1<<(WD*DD)
# exponent chain in units 1/32 ; base 1/128
def group(funs,shift,nm):
    """funs: list of (terms, factor); returns z list and rows KS (n high..low) of packed ints"""
    zs=sorted(set(z for T,_ in funs for _,_,z in T));nmax=max(n+shift for T,_ in funs for _,n,_ in T);assert min(n+shift for T,_ in funs for _,n,_ in T)>=0
    KS=[]
    for n in range(nmax,-1,-1):
        row=[]
        for z in zs:
            v=0
            for f,(T,c) in enumerate(funs):
                a=sum(a_ for a_,n_,z_ in T if n_+shift==n and z_==z)*c;v+=int(round(Q(a)*(1<<SA)))*Y1**f
            row.append(v)
        KS.append(row)
    return zs,KS
def chain(targets):
    have=[4];steps=[]
    ks=sorted(set(int(round(z*128)) for z in targets if z>0));top=max(ks)
    k=4
    while 2*k<=top: steps.append((2*k,k,k));have.append(2*k);k*=2
    for t in ks:
        if t in have: continue
        best=None
        for a in have:
            if t-a in have: best=(a,t-a);break
        if best is None:
            for a in sorted(have,reverse=True):
                if a<t:
                    d=t-a
                    for b in have:
                        if d-b in have: best=(a,d,b,d-b);break
                    if best: break
            a,d,b,c=best;steps.append((d,b,c));have.append(d);best=(a,d)
        steps.append((t,best[0],best[1]));have.append(t)
    return steps
def lit(x): return '(Int.ofNat %d)'%x if x>=0 else '(Int.negSucc %d)'%(-x-1)
def ll(l): return '['+', '.join(l)+']'
