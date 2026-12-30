import sys;sys.argv=['x','.3','0','.02','x'];sys.path.insert(0,'/home/claude/kg')
import kx,math;from fk import FK
O=kx.op()
for y in (.3,2.,8.):
    for reg in (0,-1):
        o=kx.Operator(O,y,reg);[o.family(k) for k in 'ABCD']
        for k in 'ABCD':
            L,J,BA=o.info[k];print('y',y,reg,k,'L',L,'J',J,'BA 2^%.1f'%math.log2(BA),end=' | ')
            for R in ((12.2,8,5,3,2,1,.5) if reg==0 else (.012,)):
                b,e=FK(L,J,BA,1,(1<<60)+(1<<12),1<<10,int(R*2**60));print('r<%g b 2^%.1f e 2^%.1f'%(R,math.log2(b),math.log2(e)),end='; ')
            print()
