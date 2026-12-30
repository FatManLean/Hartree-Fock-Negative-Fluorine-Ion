"""tune the outer field at given distances (Nelder-Mead on the margin)"""
import sys
sys.argv=[sys.argv[0],sys.argv[1],'',]+sys.argv[2:]
exec(open('t66.py').read().split("for y in [float")[0])
from scipy.optimize import minimize
for s in sys.argv[3].split(','):
    y,v=map(float,s.split(':'));p0=np.array(sc(D['FLD'][v],y/v));f=lambda q:-tm(lambda t:ric(T,y,L_(y),0,tuple(p0*np.exp(q)) if abs(q).max()<1.5 and (p0*np.exp(q))[2]<.999 else None,dw=t)[0],-.03,.03,11) if (p0*np.exp(q))[2]<.999 and abs(q).max()<1.5 else 1.
    b=f(np.zeros(8));sim=np.vstack([np.zeros(8),np.diag([.15,.15,-.05,.15,.15,.15,.1,.1])]);r=minimize(f,np.zeros(8),method='Nelder-Mead',options=dict(maxfev=int(sys.argv[4]),initial_simplex=sim,fatol=2e-5,xatol=1e-3));print('y %g start %.4f tuned %.4f'%(y,-b,-r.fun),[round(float(a),3) for a in p0*np.exp(r.x)],flush=True)
