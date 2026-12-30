import pickle,numpy as np,sys,rx
from cz import *
rx.CRU=2;rx.SPH=1;D=pickle.load(open(sys.argv[1],'rb'));T=CT(D);L_=lambda y:6 if y<.1 else 8 if y<.6 else 13
def tm(f,lo=-.03,hi=.03,it=7):
    if not f(lo): return -9
    for _ in range(it): t=(lo+hi)/2;lo,hi=(t,hi) if f(t) else (lo,t)
    return lo
for y in [float(a) for a in sys.argv[2].split(',')]: print('y %.3f %.4f'%(y,tm(lambda t:ric(T,y,L_(y),0,None,dw=t)[0])),flush=True)
