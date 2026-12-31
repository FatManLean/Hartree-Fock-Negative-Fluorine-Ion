#!/bin/bash
# save every working file for H3 to GitHub, then confirm that GitHub has it
exec 9>/tmp/ckpt.lock; flock 9
C=/home/claude/ckpt; B=h3-checkpoints; URL=$(git -C /home/claude/hartree-fock-negative-fluorine-ion remote get-url origin)
if [ ! -d $C/.git ]; then mkdir -p $C; cd $C; git init -q -b $B; git remote add origin "$URL"; for k in http.proxy http.sslCAInfo credential.helper; do v=$(git -C /home/claude/hartree-fock-negative-fluorine-ion config $k) && git config $k "$v"; done
  git fetch -q --depth=1 origin $B 2>/dev/null && git reset -q --hard FETCH_HEAD; fi
cd $C; git config user.name "FatManLean"; git config user.email "368293123+FatManLean@users.noreply.github.com"
mkdir -p numerics lean; rsync -a --delete --exclude __pycache__ --exclude '*.o' --max-size=20m /home/claude/hfion/ numerics/ 2>/dev/null || (rm -rf numerics; cp -r /home/claude/hfion numerics; rm -rf numerics/__pycache__)
mkdir -p far5; cp /home/claude/far5/*.py far5/ 2>/dev/null; mkdir -p far4; cp /home/claude/far4/*.py /home/claude/far4/*.log far4/ 2>/dev/null; mkdir -p far3; cp /home/claude/far3/*.py /home/claude/far3/*.log far3/ 2>/dev/null; mkdir -p kg; cp /home/claude/kg/*.lean /home/claude/kg/*.py /home/claude/kg/*.sh kg/ 2>/dev/null; cp /home/claude/kg/V.json /home/claude/kg/scan5.log kg/ 2>/dev/null; rm -f kg/OPX.lean
for d in /home/claude/h1parts /home/claude/h2parts /home/claude/h3parts; do [ -d $d ] && { mkdir -p lean/$(basename $d); cp -r $d/. lean/$(basename $d)/; }; done
mkdir -p proto/p2 certp; cp /home/claude/proto/p2/*.py /home/claude/proto/p2/Run.lean proto/p2/ 2>/dev/null; cp /home/claude/proto/*.py /home/claude/proto/K[GR].lean /home/claude/proto/Lib0.lean proto/ 2>/dev/null; cp /home/claude/certp/*.py /home/claude/certp/*.cpp /home/claude/certp/*.txt certp/ 2>/dev/null; mkdir -p cert; cp /home/claude/cert/*.cpp /home/claude/cert/*.py /home/claude/cert/data.txt /home/claude/cert/*.log cert/ 2>/dev/null; mkdir -p ops; cp -r /home/claude/ops/. ops/ 2>/dev/null; mkdir -p tools; cp /home/claude/*.py /home/claude/*.sh /home/claude/order.full tools/ 2>/dev/null; mkdir -p lf; cp /home/claude/lf/*.sh /home/claude/lf/lb.py /home/claude/lf/run.log lf/ 2>/dev/null; cp /home/claude/run.sh /home/claude/checkpoint.sh tools/; [ -f /home/claude/STATE.md ] && cp /home/claude/STATE.md README.md
git add -A; git diff --cached --quiet && { echo "CHECKPOINT unchanged $(date -u +%H:%M)"; exit 0; }
git commit -qm "Checkpoint $(date -u '+%Y-%m-%d %H:%M UTC')"; git push -q origin HEAD:$B 2>/tmp/ckpt.log; L=$(git rev-parse HEAD); R=$(git ls-remote origin refs/heads/$B | cut -f1)
[ "$L" = "$R" ] && echo "CHECKPOINT OK $L $(date -u +%H:%M)" || { echo "CHECKPOINT FAILED"; cat /tmp/ckpt.log; exit 1; }
