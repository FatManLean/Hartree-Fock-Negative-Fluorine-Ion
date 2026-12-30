"""margin at distances between the optimiser's own; outer field taken from the neighbours (scaled), best of two"""
import pickle,numpy as np,sys,rx,cz
from cz import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open(sys.argv[1],'rb'));T=CT(D);L_=lambda y:6 if y<.1 else 8 if y<.6 else 13 if y<5.5 else 14
sc=lambda p,q:tuple(np.array(p)*np.array([q,q,1,1,q,q,q,q]))
def tm(f,lo=-.02,hi=.03,it=7):
    if not f(lo): return -9
    for _ in range(it): t=(lo+hi)/2;lo,hi=(t,hi) if f(t) else (lo,t)
    return lo
for y in [float(a) for a in sys.argv[2].split(',')]:
    c=[('none',None)] if y<5.4 else []
    if y>4.3:
        k=sorted(D['FLD']);a=[v for v in k if v<=y][-1:];b=[v for v in k if v>=y][:1];c+=[('%g'%v,sc(D['FLD'][v],y/v)) for v in dict.fromkeys(a+b)]
    o=[(n,tm(lambda t:ric(T,y,L_(y),0,p,dw=t)[0])) for n,p in c];print('y %.3f'%y,'best %.4f'%max(q for _,q in o),' '.join('%s:%.4f'%q for q in o),flush=True)
