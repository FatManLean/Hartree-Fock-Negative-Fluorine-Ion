import gen,io,contextlib,numpy as np,pickle,sys
gen.DBG=[];D=pickle.load(open('datm.pkl','rb'));F=gen.Funs(D);NEG=(.15,.1,.065,.043,.028,.018,.012,.0075,.0045,.0027,.0015,.0007)
d,p,q,sub=float(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
with contextlib.redirect_stdout(io.StringIO()): gen.run(F,2.6,13,0,p,q,d=d,sub=sub,near=NEG,res=dict(dw=5e-4,dh=2e-5,dchi=1e-4,ds=1e-3))
np.set_printoptions(precision=1,linewidth=200)
for i in (-8,):
    tc,h,D,G,H,C=gen.DBG[i];print('t',tc,'r',tc*2.6)
    for n,X in (('D',D),('G',G),('H',H)): A=np.abs(X).max((2,3));print(n);print(A[:p+4,:q+3])
