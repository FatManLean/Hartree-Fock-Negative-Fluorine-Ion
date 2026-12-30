"""scan distances for all m with the test allowances: scan.py Ys ms delta"""
import sys,os
os.environ.setdefault('RK','0');os.environ.setdefault('LA','3')
import nodec,re,time
from concurrent.futures import ThreadPoolExecutor
Y=[float(x) for x in sys.argv[1].split(',')];M=[int(x) for x in sys.argv[2].split(',')];dl=float(sys.argv[3]);W=int(os.environ.get('NW','1'))
O=['dq=4e-6','dq2=8e-6','jc=1e-7','jp=1e-7','jr=1e-7','ds=5e-5','dw=5e-5']+sys.argv[4:]
with ThreadPoolExecutor(W) as e:
    for y in Y:
        t=time.time();r=list(e.map(lambda m:nodec.node(y,m,dl,O),M));print('y %-7g '%y+' '.join('%s'%('ok' if s[:3]=='ok ' else 'BAD') +':'+(re.search(r'cells *(\d+)',s)[1] if re.search(r'cells *(\d+)',s) else '?') for s in r)+' %.0fs'%(time.time()-t)+(' | '+[s for s in r if s[:3]!='ok '][0][:150] if any(s[:3]!='ok ' for s in r) else ''),flush=True)
