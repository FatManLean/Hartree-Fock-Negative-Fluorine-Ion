import sys,d,numpy as np
from d import c
c.W=lambda r,y:d.W(np.asarray(r),y)
from scipy.optimize import minimize
def opt(Y,x0=None):
    f=lambda x:-min(t[0] for t in d.far(Y,max(x[0],0),max(x[1],x[0]+.5),max(x[2],.3)))
    r=min((minimize(f,x,method='Nelder-Mead',options=dict(maxfev=60,xatol=.05,fatol=2e-4)) for x in ((.5,min(7,Y-1),1.),(2.,Y-1,1.))),key=lambda q:q.fun);return round(-r.fun,4),r.x.round(2)
for tg,sc in ((.17,(6.,8.)),(.14,(6.5,8.)),(.11,(7.,8.))):
    d.TG=tg;d.SC=sc;print('TG',tg,'far:',[(Y,)+opt(Y) for Y in (8,10,12,16)],flush=True)
    print('   near:',[(y,round(c.lowest(y,0,L)[0][0],4)) for y,L in ((.3,3),(1.3,5),(2,6),(3,8),(4,9),(5,10),(6,11),(7,12))],flush=True)
    print('   true far:',[(y,round(c.lowest(y,0,10)[0][0],4)) for y in (8.01,10,14)],flush=True)
