"""half width D of a block |y'-y| <= D at the node y, with HR.move: kinetic (1-D)/2, potential lowered by the largest change of the multiplier in the block; needs lowest value >= .002 (m=0,1)"""
import sys;sys.argv=['x'];from lip import *
def mk(y,D):
    ys=np.linspace(max(y-D,0),y+D,9);W0=d.W
    def f(r,yy): r=np.asarray(r);return np.min([W0(r,t) for t in ys],0)
    return f
def ok(y,D):
    g['W']=mk(y,D);return min(low(y,D,0,6),low(y,D,1,6))
lo=0.;n=0
while lo<.5:
    a,b=0.,.02 if lo<.2 else .01
    for _ in range(9):
        D=(a+b)/2
        if ok(lo+D,D)>=.002: a=D
        else: b=D
    if a==0: print('no block at',lo);break
    n+=1;print('block %d: %.5f to %.5f  value %.4f'%(n,lo,lo+2*a,ok(lo+a,a)),flush=True);lo+=2*a
