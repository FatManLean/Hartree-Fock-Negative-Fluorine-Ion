import sys;ar=sys.argv[1:]
exec(open('/home/claude/kg/cost_o.py').read().split("for y in ys:")[0].replace("ms=[int(a) for a in sys.argv[1:]]","ms=[]"))
for y in [y for y in sorted(D['zup']) if 4.3<y<11]:
    for m in range(4):
        ok=False
        for L,d,kp,ms_,R in [(14,.02,3.,1.,12.),(18,.02,30.,1.,14.),(22,.02,100.,1.,14.),(28,.02,100.,1.,16.),(28,.02,100.,2.,16.),(34,.02,100.,2.,16.)]:
            t=time.time()
            if R<y*1.2: continue
            try: c=Ch(y,m,L,d,KP=kp,ms=ms_);ok=c.steps(R=R)
            except Exception as ex: ok=False;c.fail=repr(ex)
            if ok and c.end[0]>0: break
            print('failed',y,m,L,d,kp,ms_,R,c.fail if not ok else ('end',c.end[0]),flush=True);ok=False
        s='y %.5f m %d L %d d %g KP %g ms %g R %g N %d cells %d end %.4f cost R C M %.8f %.8f %.8f  %.0fs'%(y,m,L,d,kp,ms_,R,c.N,len(c.cells),c.end[0],*[y*y*float((c.Kb*np.array(D[k][y][m])).sum()) for k in D],time.time()-t) if ok else 'y %.3f m %d NONE'%(y,m)
        print(s,flush=True)
