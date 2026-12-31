import os;os.environ['OPENBLAS_NUM_THREADS']='1'
import sys,d,numpy as np
from d import c
from scipy.optimize import minimize
c.W=lambda r,y:d.W(np.asarray(r),y)
def opt(Y):
    f=lambda x:-min(t[0] for t in d.far(Y,max(x[0],0),max(x[1],x[0]+.5),max(x[2],.3)))
    r=min((minimize(f,x,method='Nelder-Mead',options=dict(maxfev=50,xatol=.05,fatol=3e-4)) for x in ((.5,Y-.5,1.),(2.,Y-.8,1.))),key=lambda q:q.fun);return round(float(-r.fun),4),[float(t) for t in r.x.round(2)]
def run(a):
    C,tg,w=a;d.C=C;d.TG=tg;d.SC=(C-w,C);o=opt(C)
    n=[(y,round(float(c.lowest(y,0,min(3+int(2*y),14))[0][0]),4)) for y in [1.3,2,3,3.5,4,4.5,5,5.5,6,6.5,7,7.5] if y<C-.2]
    return a,o,min(t[1] for t in n),n
if __name__=='__main__':
    from multiprocessing import Pool
    L=[(C,tg,w) for C in (5.,6.,7.,8.) for tg in (.1,.12,.135) for w in (1.5,3.)]
    with Pool(2) as p:
        for a,o,m,n in p.imap(run,L): print('C %g TG %g w %g | far y>=C: %.4f %s | near min %.4f  %s'%(*a,o[0],o[1],m,' '.join('%g:%.4f'%t for t in n)),flush=True)
