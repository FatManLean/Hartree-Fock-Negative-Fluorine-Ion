import sys;ar=sys.argv[1:]
exec(open('/home/claude/kg/cost_o.py').read().split("for y in ys:")[0].replace("ms=[int(a) for a in sys.argv[1:]]","ms=[]"))
for a in ar:
    y,m=a.split(',');y=float(y);m=int(m);t=time.time()
    for L,d,kp in tries(y,m):
        c=Ch(y,m,L,d,KP=kp);ok=c.steps()
        if ok and c.end[0]>0: break
        print('failed',L,d,kp,c.fail if not ok else c.end[0])
    s='y %.5f m %d L %d d %g KP %g N %d cells %d end %.4f cost R C M %.8f %.8f %.8f  %.0fs'%(y,m,L,d,kp,c.N,len(c.cells),c.end[0],*[y*y*float((c.Kb*np.array(D[k][y][m])).sum()) for k in D],time.time()-t) if ok else 'NONE %s'%a
    print(s,flush=True)
