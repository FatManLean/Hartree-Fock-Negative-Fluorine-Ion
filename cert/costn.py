"""true cost with single-distance certificates (interpolation loss included), hole z-up"""
import sys,pickle,numpy as np,node,re
from concurrent.futures import ThreadPoolExecutor
R=pickle.load(open('W.pkl','rb'));r=pickle.load(open('/home/claude/hfion/wide/cmpc.pkl','rb'));YS=sorted(R);dl=float(sys.argv[1]);O=sys.argv[2:]
def one(y):
    o=[]
    for m in (0,1,2):
        W=R[y][m];sc=y*np.sqrt(np.maximum(np.diag(W),1e-14))*(1 if y<2.4 else 4);W=W*y*y/np.outer(sc,sc);f='/tmp/KN_%g_%d'%(y,m);s=node.node(y,m,dl,O+['out='+f,'uc=.001','cs='+','.join('%.6g'%x for x in sc)]);t=open(f).read().split('\n');nq=int(t[0].split()[0]);K0=np.array([[float(x) for x in l.split()] for l in t[1+nq:1+2*nq]]);N=np.array([[float(x) for x in l.split()] for l in open(f+'.near').read().strip().split('\n')]);o.append((s[:3]=='ok ',(K0*W).sum(),(N*W).sum()))
    return y,o
tot=tn=fe=0
with ThreadPoolExecutor(2) as e:
    for y,o in e.map(one,[y for y in YS if y<6 and (not __import__('os').environ.get('YY') or str(y) in __import__('os').environ['YY'].split(','))]):
        i=YS.index(y);a=sum(x[1] for x in o);b=sum(x[2] for x in o);w=r['YL'][i];tot+=a*w;tn+=b*w;fe+=r['cz'][i]*w;print('y %.3f %s cost %.6f near %.6f FE %.6f'%(y,'ok' if all(x[0] for x in o) else 'BAD m'+''.join(str(m) for m,x in enumerate(o) if not x[0]),a,b,r['cz'][i]),flush=True)
print('total %.5f + near %.5f = %.5f   FE %.5f   limit .0251'%(tot,tn,tot+tn,fe))
