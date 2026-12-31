"""how much kinetic energy can be spared at each distance: lowest value of Q_y with kinetic factor (1-k)/2, operator with the change C=8 TG=.12 w=3"""
import os,sys;os.environ['OPENBLAS_NUM_THREADS']='1'
sys.path[:0]=['/home/claude/far3','/home/claude/astra_q'];import d
from d import c
d.C,d.TG,d.SC=8.,.12,(5.,8.)
src=open('/home/claude/astra_q/check.py').read().split("if __name__")[0].replace("+=.5*(Db*w)@Db.T+(Ub*(w*(l*(l+1)/(2*r*r)","+=KF*.5*(Db*w)@Db.T+(Ub*(w*(KF*l*(l+1)/(2*r*r)")
g={'__file__':'/home/claude/astra_q/check.py'};exec(src,g);assert 'KF*l*' in src
import numpy as np
g['W']=lambda r,y:d.W(np.asarray(r),y)
def low(y,k,m=0,L=None):
    g['KF']=1-k;return float(g['lowest'](y,m,L or min(3+int(2*y),12))[0][0])
if __name__=='__main__':
    for y in [float(v) for v in sys.argv[1:]]:
        print('y %g '%y,' '.join('k=%g: %.4f'%(k,low(y,k)) for k in (0,.002,.005,.01,.02,.03)),' | m=1',' '.join('k=%g: %.4f'%(k,low(y,k,1)) for k in (0,.01,.02)),flush=True)
