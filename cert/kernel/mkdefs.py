import re
P='/home/claude/h3parts/'
def grab(f,names):
    s=open(P+f+'.lean').read();o=''
    for n in names:
        m=re.search(r'\n(noncomputable )?(def|structure) %s(?![\w\'.]).*?(?=\n\n|\nlemma|\n@\[|\n/--|\nnoncomputable def |\ndef |\nstructure |\nend |\nnamespace |\nsection|\nnoncomputable section|\n--|\nvariable)'%re.escape(n),s,re.S)
        if not m: print('missing',f,n);continue
        o+=m.group(0).replace('noncomputable def','def')+'\n'
    return o
o='set_option linter.unusedVariables false\nset_option maxRecDepth 10000\nnoncomputable section\nnamespace PK\n'
o+=grab('W_A',['nz','im','sn','ia','ineg','pN','pD','mp','zp','tk','dp','pI'])+grab('W_C',['tn','ab'])+grab('W_D',['orl'])+grab('W_E',['andl','sN'])+'end PK\nnamespace PU\nopen PK\n'
o+=grab('U_B',['uc','bk']+['dl%d'%k for k in range(2,42,2)]+['dl'])
o+=grab('U_D',['UC'])
d=open(P+'U_D.lean').read();a=d.index('namespace UC');b=d.index('end UC');o+='\n'+d[a:b]+'end UC\n'
o+=grab('U_D',['io','app','bl','al','X1','PC','QC','Rw','Rs'])
o+=grab('U_E',['asN'])+grab('U_F',['tl%d'%k for k in range(2,46,2)]+['tl','pd','pl'])
o+=grab('U_G',['fa','f2','f3','f4','rl','tw','ts','fb','fc','tst','smt'])
o+=grab('T_A',['bmk','drv','bad','mkr'])+grab('T_B',['ukc'])+grab('T_C',['dot','oc','ahi','asu','ap1','adL','suL'])+grab('T_E',['dq0','drL','ucv','ucw'])
o+=grab('U_N',['mH','mG','mK','mS'])+grab('U_O',['MD','rM','rR','rnd'])+grab('U_P',['MC','madd','mz','mm','mr','mc','mrad','mw','hl'])+grab('U_Q',['mn','exl','mpl','mi'])
o+=grab('T_F',['rN','gtN'])+grab('T_G',['sI','ho'])+grab('T_H',['mR','me','mx','okm'])
o+=grab('U_S',['alt','tot'])
o+=grab('T_I',['rq','cvF'])+grab('T_J',['dtN','arow'])
o+='end PU\nend\n'
o=o.replace('ℕ','Nat').replace('ℤ','Int')
open('/home/claude/proto/p2/KD.lean','w').write(o);print(len(o))
