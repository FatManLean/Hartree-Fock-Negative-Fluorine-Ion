import subprocess,sys
from concurrent.futures import ThreadPoolExecutor
Y=[.003,.005,.008,.012,.018,.025,.035,.045,.06,.08,.1,.13,.167,.2,.25,.3,.36,.42,.5,.56,.64,.72,.8,.9,1.0,1.12,1.25,1.4,1.57,1.75,1.95,2.15,2.35,2.6,2.85,3.1,3.4,3.7,4.05,4.4,4.8]
L=lambda y:6 if y<.1 else 8 if y<.6 else 13 if y<5.5 else 14
def f(y):
    r=subprocess.run(['./cert',str(y),'.025',str(L(y)),'0','v=1','q1=1.4','rmin=3e-4']+sys.argv[1:],capture_output=True,text=True).stdout.strip().split('\n');b=[l for l in r if 'BAD' in l];return r[-1][:150]+(' || '+b[0][:120] if b else '')
with ThreadPoolExecutor(2) as e:
    for o in e.map(f,Y): print(o,flush=True)
