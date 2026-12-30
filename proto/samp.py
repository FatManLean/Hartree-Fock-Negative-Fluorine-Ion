import subprocess,sys,re,collections,time
pid=sys.argv[1];n=int(sys.argv[2]);C=collections.Counter();D=collections.Counter()
for _ in range(n):
    o=subprocess.run(['gdb','-p',pid,'-batch','-ex','thread apply all bt 40'],capture_output=True,text=True).stdout
    for th in o.split('\nThread ')[0:]:
        fr=[re.sub(r'\(.*','',re.sub(r'^#\d+\s+(0x[0-9a-f]+ in )?','',l)) for l in th.split('\n') if l.startswith('#')]
        if any('type_checker' in f for f in fr):
            C[' < '.join(f.strip()[-38:] for f in fr[:5])]+=1
            for f in set(fr): D[f.strip()[-60:]]+=1
            break
for k,v in C.most_common(18): print(v,k)
print('---')
for k,v in D.most_common(30): print(v,k)
