import pickle,numpy as np
R=pickle.load(open('/home/claude/cert/W.pkl','rb'));YS=np.array(sorted(R))
def sc(y,m):
    W=np.array([np.diag(R[a][m]) for a in YS]);W=np.maximum(W,1e-14);return y*np.sqrt(np.exp([np.interp(np.log(y),np.log(YS),np.log(W[:,j])) for j in range(W.shape[1])]))
def arg(y,m): return 'cs='+','.join('%.6g'%x for x in sc(y,m))
