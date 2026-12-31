import sys;sys.path.insert(0,'/home/claude/astra_q');import check as c,numpy as np
z=c.F['z'];tau=c.F['tau']
def T(r,y,cut): 
    cl=lambda r:np.minimum(np.maximum(np.atleast_1d(r),.012),cut)
    return (np.exp(-np.outer(cl(r),z))@tau@np.exp(-np.outer(cl(y),z)).T)
W0=lambda r:c.ev('W0',r)
y=np.array([.1,.3,.6,1,1.3,1.7,2,2.5,3,3.5,4,4.5,5,5.5,6,6.5,7,7.5,8])
print('W0 at 8,10,12,20',W0(np.array([8,10,12,20.])).round(4))
for cut in (8,9,10,20):
    print('cut',cut);print('  y         ',y);print('  outer value',(W0(np.array([50.]))[0]+T(cut,y,cut)[0]).round(3));print('  W(r,far)   ',(W0(y)+T(y,cut,cut)[:,0]).round(3))
