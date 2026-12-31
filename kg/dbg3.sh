cd /home/claude/kg
OPENBLAS_NUM_THREADS=1 python3 kn.py .02 0 .02 OPN_e.lean > OPN_e.log 2>&1; ./lo.sh OPN_e >> OPN_e.log; python3 RunD.py OPN_e 0 rund2.log; python3 - <<'P'
s=open('/home/claude/kg/RunD.lean').read();s=s.replace("    S := mkL tN (v.extract 1","    if i > 0 then return\n    S := mkL tN (v.extract 1");open('/home/claude/kg/RunD.lean','w').write(s)
P
rm -f rund2.log; ./ro.sh RunD.lean 900 30 > rund2.out 2>&1
./go2.sh c .64 0 .02; ./go2.sh c 1.3 0 .012; ./go2.sh c .02 1 .02; ./go2.sh c .64 1 .02
