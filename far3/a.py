import sys;sys.path.insert(0,'/home/claude/astra_q');import check as c,numpy as np
S0=float(sys.argv[1]) if len(sys.argv)>1 else .05
W_=c.W
sm=lambda x,a,b:(lambda t:t*t*(3-2*t))(np.clip((np.asarray(x,float)-a)/(b-a),0,1))
s=lambda r:S0*(1-sm(r,3.5,6.5)); th=lambda y:sm(y,6.5,9.)
def W(r,y): return W_(r,y)+s(r)*th(y)-s(y)*th(r)
c.W=W
if __name__=='__main__':
    r=np.array([.5,1,1.3,2,3,4,5,6,8,10,12,16,20,40.])
    print('r      ',r);print('W r,20 ',W_(r,20.).round(4))
    for y in (.3,1.3,3,5): print('W r,%g'%y,W_(r,y).round(4))
    for y,L in ((.3,3),(.72,4),(1.3,5),(2.,7),(3.,9),(4.,10),(5.,12),(6.,13)):
        c.W=W_;a=c.lowest(y,0,L);c.W=W;b=c.lowest(y,0,L);print('y %g  old %.4f (r %.1f)   changed %.4f (r %.1f)'%(y,a[0][0],a[1],b[0][0],b[1]),flush=True)
    for y in (8,10,12,20): b=c.lowest(y,0,10);print('y %g changed %.4f (r %.1f)'%(y,b[0][0],b[1]),flush=True)
