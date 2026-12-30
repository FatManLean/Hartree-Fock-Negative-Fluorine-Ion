import re,sys,os
D=['/home/claude/h3parts/','/home/claude/h2parts/','/home/claude/lw/']
for f in sys.argv[1:]:
    p=next((d+f+'.lean' for d in D if os.path.exists(d+f+'.lean')),None)
    if not p: print('??',f);continue
    s=open(p).read()
    for m in re.finditer(r'(?:^|\n)(theorem|structure|noncomputable def|def|abbrev|class|lemma) ([\s\S]*?)(?::= by\n|:= fun|:=\n|\nwhere|where\n|:= |\n\n)',s):
        if m[1]=='lemma': continue
        t=(m[1]+' '+m[2]).replace('\n',' ');t=re.sub(r'\s+',' ',t);print(f+':',t[:640])
