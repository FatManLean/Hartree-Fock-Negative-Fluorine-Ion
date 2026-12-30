"""certified cost with sources for the hole z-up: python3 cost3.py opdir delta_rule"""
import sys,os;OPD=sys.argv[1];os.environ['OPD']=OPD;mode=sys.argv[2] if len(sys.argv)>2 else 'plan';sys.argv=['x']
from chain2 import *
import pickle
from concurrent.futures import ProcessPoolExecutor
R=pickle.load(open(OPD+'/W.pkl','rb'));r_=pickle.load(open('/home/claude/hfion/wide/cmpc.pkl','rb'));YS=sorted(R)
def dl(y,m):
    if mode=="0": return 1e-4
    if y<.02: return .02
    if m: return .06 if y<9 else .04 if y<12 else .02
    return .06 if y<.07 else .04 if y<.1 else .02 if y<.143 else .01 if y<.21 else .02 if y<2.5 else .04 if y<12 else .02
def LQ(y): return 11 if y<.6 else 14
def one(y):
    o=[]
    for m in (0,1,2,3):
        c=Chain(y,m,LQ(y),dl(y,m),src=True);ok=c.steps()
        if not ok: o.append((False,np.nan,str(c.fail)));continue
        K=c.cost();W=R[y][m];o.append((c.end[0],y*y*float((K*W).sum())))
    return y,o
if __name__=='__main__':
    tot=fe=0
    for y,o in map(one,[y for y in YS if y<4.3]):
        i=YS.index(y);a=sum(x[1] for x in o);w=r_['YL'][i];tot+=a*w;fe+=r_['cz'][i]*w;print('y %.3f eig %.4f cost %.6f  FE(old operator) %.6f weight %.4g  per m %s'%(y,o[0][0],a,r_['cz'][i],w,' '.join('%.6f'%x[1] for x in o)),flush=True)
    print('total for y<4.3: %.5f   FE old %.5f ; all FE old %.5f'%(tot,fe,sum(r_['cz'][i]*r_['YL'][i] for i in range(len(YS)))))
