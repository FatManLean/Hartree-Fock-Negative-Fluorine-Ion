import sys;sys.argv=['x','.3','0','.02','x'];sys.path.insert(0,'/home/claude/kg')
import kx,numpy as np,math
c=kx.Chain(.3,0,11,.02,src='ext');c.steps();N=c.N;n=c.n
print(' r      h  er waves min   er acc min..max   mg waves min | S acc diag max, wave-acc max, waves max | G size per field')
for k in range(0,len(c.cells),6):
    t,h,near,q,Sg,(b,pc,mg,er,th)=c.cells[k];A,G,*_=c.data(t,h,near)
    S0=abs(Sg[:,:,0]);print('%.4f %3d  %.1e  %.1e..%.1e  %.1e | %.3g %.3g %.3g |'%(t*.3,h,min(er[:n]),min(er[n:]),max(er[n:]),min(mg[:n]),S0[n:,n:].max(),S0[:n,n:].max(),S0[:n,:n].max()),' '.join('%.1e'%abs(G[a]).sum() for a in range(len(G))))
print('per field: max |S| over cells (all columns)',[ '%.2g'%max(abs(x[4][n+a,:,0]).max() for x in c.cells) for a in range(N-n)])
print('per field: er min..max',[ '%.1e..%.1e'%(min(x[5][3][n+a] for x in c.cells),max(x[5][3][n+a] for x in c.cells)) for a in range(N-n)])
print('digit sums: max sum_d |S_d|',[ '%.2g'%max(abs(x[4][n+a]).sum(1).max() for x in c.cells) for a in range(N-n)])
