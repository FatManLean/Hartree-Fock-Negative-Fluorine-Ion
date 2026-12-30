"""scan with the planned node spacing: plan.py m Y..  (R option)"""
import os,sys
os.environ.setdefault('RK','0');os.environ.setdefault('LA','3')
import nodec,re
O=['dq=4e-6','dq2=8e-6','jc=1e-7','jp=1e-7','jr=1e-7','ds=5e-5','dw=5e-5']+[x for x in sys.argv[3:]]
def dl(y,m):
    if m: return .06 if y<9 else .04 if y<12 else .02
    return .06 if y<.07 else .04 if y<.1 else .02 if y<.143 else .01 if y<.21 else .02 if y<2.5 else .04 if y<12 else .02
if __name__=='__main__':
    for y in [float(x) for x in sys.argv[2].split(',')]:
        s=[nodec.node(y,int(m),dl(y,int(m)),O) for m in sys.argv[1].split(',')]
        print('y %-7g'%y,' '.join(('ok' if r[:3]=='ok ' else 'BAD')+':'+(re.search(r'cells *(\d+)',r)[1] if 'cells' in r else '?') for r in s),'' if all(r[:3]=='ok ' for r in s) else [r for r in s if r[:3]!='ok '][0][25:140],flush=True)
