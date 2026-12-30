import re,collections
t=open('/home/claude/kg/gdbout.txt').read().split('=====')
top=collections.Counter();n=0
for s in t:
    out=[]
    for l in s.strip().split('\n'):
        f=re.sub(r'^#\d+\s+(0x[0-9a-f]+ in )?','',l).split(' (')[0]
        out.append(f.replace('std::__1::','').replace('lean::',''))
    k=[i for i,f in enumerate(out) if 'type_checker' in f]
    if not k: continue
    n+=1;a=k[0];p=out[a-1] if a else '-';
    # leaf
    b=a
    while b>0 and not re.search('Snapshot|foldlM|uv|pthread|futex|clone|start_thread',out[b-1]): b-=1
    top[(out[b][:45],p[:45],out[a][:60])]+=1
print(n)
for k,v in top.most_common(22): print(v,k)
