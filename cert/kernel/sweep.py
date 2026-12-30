import sys;sys.argv=['x'];from chain2 import *
from concurrent.futures import ProcessPoolExecutor
def one(a):
    y,m,L,dl=a
    try: c=Chain(y,m,L,dl);ok=c.steps();return a,ok and c.end[0]>.012,len(c.cells),c.N,float(c.end[0]) if ok else None
    except Exception as e: return a,False,0,0,str(e)[:40]
if __name__=='__main__':
    m=0
    for y in (.5,1.,1.7,2.5,4.,7.,10.,14.):
        o=[]
        for dl in (.02,.03,.04,.06,.08):
            best=None
            for L in (4,5,7,9,12):
                r=one((y,m,L,dl))
                if r[1]: best=r;break
            o.append('%.2f: '%dl+('L%d N%d %dc %.3f'%(best[0][2],best[3],best[2],best[4]) if best else '-'))
            if not best: break
        print('y %-6g '%y+' | '.join(o),flush=True)
