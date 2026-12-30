import sys,os,subprocess,numpy as np,pickle
sys.path.insert(0,'/home/claude/hfion/wide');sys.path.insert(0,'/home/claude/cert');y=float(sys.argv[1]);import fscan
f=fscan.fld(y);L=14
r=subprocess.run(['./cert',str(y),'.0001',str(L),'0','q1=1.4','rmin=.3','v=0','chk=0','src=0','q=2','pe=3','dw=0','fld='+','.join('%.5g'%x for x in f)]+sys.argv[2:],capture_output=True,text=True,env=dict(os.environ,DM='1')).stdout.split('\n')
os.chdir('/home/claude/hfion/wide');os.environ['SM']='1';import rx,cz;rx.CRU=2;rx.SPH=1;D=pickle.load(open('datn.pkl','rb'));T=rx.CT(D)
for l in r:
    if l.startswith('M '):
        w=l.replace(':',' ').replace('|',' ').split();rc=float(w[1]);m=[float(x) for x in w[6:10]]+[float(x) for x in w[10:12]]
        try: M,A,K,B,dims,G=cz.build(T,y,L,0,rc,f)
        except Exception as e: print(rc,e);continue
        N=M[0]*rc**2;p=[N[i,i] for i in range(4)]+[N[0,1],N[0,2]];aa,al,dal=rx.field(f,np.array([rc]))
        print('%8.4f al %.3f/%.3f a %.3f/%.3f th %s G %.3f diff'%(rc,float(w[2]),al[0],float(w[3]),aa[0],w[5],G[0]*rc*rc),' '.join('%+.4f'%(a-b) for a,b in zip(m,p)),' M00 %.3f'%p[0])
