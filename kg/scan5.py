import sys;ar=sys.argv[1:];sys.argv=['x']
from ch5 import *
import time
for y in [float(a) for a in ar]:
    for D in (.08,.06,.045,.034,.026,.02,.016,.0125,.01,.008,.0065,.005,.004):
        best=None
        for L in ((7,9,11) if y<.12 else (9,11,14) if y<.7 else (11,14) if y<2.8 else (14,17)):
            t=time.time();c=C5(y,0,L,D,KP=3. if L<15 else 30.);
            try: ok=c.steps(R=21.,rb=1.3e-4)
            except Exception as ex: ok=False;c.fail=repr(ex)[:50]
            if ok and c.end[0]>.02: best=(L,D,len(c.cells),float(c.end[0]),float(c.Kb[0,0]));break
        if best: print('y %.4f'%y,'L %d D %.4f cells %d end %.4f K00 %.4f'%best,flush=True);break
    else: print('y %.4f NONE'%y,flush=True)
