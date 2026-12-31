"""copy confirmed files (args) into the repository and add them to VERIFIED.md"""
import re,hashlib,sys,subprocess,datetime
D='/home/claude/hartree-fock-negative-fluorine-ion/wip/';p=D+'VERIFIED.md';s=open(p).read();rows=''
for n in sys.argv[1:]:
    subprocess.run(['cp','/home/claude/h3parts/%s.lean'%n,D],check=True);src=open(D+n+'.lean','rb').read();chk=open('/home/claude/lf/%s.lean'%n).read()
    assert src.decode().replace('import Mathlib\n','import HFM\n')==chk or src.decode()==chk,n+' differs from the checked file'
    lg=open('/home/claude/lf/%s.log'%n).read();assert not re.search(r'error[:(]',lg) and 'sorry' not in lg,n
    ok=[l for l in open('/home/claude/lf/run.log') if l.split()[:2]==['OK',n]];assert ok or __import__('os').path.getmtime('/home/claude/lf/%s.ok'%n)>=__import__('os').path.getmtime('/home/claude/lf/%s.lean'%n),n+' not confirmed'
    ax=sorted({a.strip() for m in re.findall(r"depends on axioms: \[(.*?)\]",lg,re.S) for a in m.split(',')});assert set(ax)<={'Classical.choice','Quot.sound','propext'},(n,ax);ax=ax or ['standard (through the files that use it)']
    rows+='| %s | %s | %s |\n'%(n,hashlib.sha256(src).hexdigest()[:16],', '.join(ax))
for n in sys.argv[1:]: s=re.sub(r'^\| %s \|.*\n'%n,'',s,flags=re.M)  # drop old rows
t=subprocess.run(['date','+%-I:%M %p'],capture_output=True,text=True).stdout.strip()
s=re.sub(r'\(finished [^)]*\)','(last file finished before %s ET)'%t,s).rstrip('\n')+'\n'+rows;open(p,'w').write(s)
c=len(re.findall(r'^\| [A-Z]_',s,re.M));r='/home/claude/hartree-fock-negative-fluorine-ion/README.md';x=open(r).read();x=re.sub(r'The \d+ files listed in',"The %d files listed in"%c,x);open(r,'w').write(x);print(c,'files')
