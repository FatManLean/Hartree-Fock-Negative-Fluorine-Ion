"""cost for every orientation of the hole: K matrices once, then all weight files"""
import sys,os;OPD=sys.argv[1];os.environ['OPD']=OPD;sys.argv=['x','/tmp','plan']
exec(open('cost3.py').read().split("def LQ(y)")[0].replace("OPD=sys.argv[1];os.environ['OPD']=OPD;","OPD=%r;"%OPD).replace("sys.argv=['x']\n","sys.argv=['x']\n").replace("R=pickle.load(open(OPD+'/W.pkl','rb'))","R=pickle.load(open(OPD+'/W.pkl','rb'))"))
import glob
ws={f.split('Wv_')[1][:-4]:pickle.load(open(f,'rb')) for f in glob.glob(OPD+'/Wv_*.pkl')};tot={k:0. for k in ws};t0=0.
for y in [y for y in YS if y<4.3]:
    i=YS.index(y);w=r_['YL'][i]
    for m in (0,1,2,3):
        c=Chain(y,m,9 if y<.6 else 12,dl(y,m),src=True);ok=c.steps()
        if not ok: print('FAIL',y,m,c.fail);continue
        K=c.cost();t0+=w*y*y*float((K*R[y][m]).sum())
        for k in ws: tot[k]+=w*y*y*float((K*ws[k][y][m]).real.sum())
print('old z-up file %.5f'%t0,{k:round(v,5) for k,v in tot.items()})
