#!/bin/bash
# after any stop: restart the automatic backup and the optimiser from its last saved state, then show where things are
(nohup setsid /home/claude/autosave.sh > /dev/null 2>&1 &)
cd /home/claude/hfion/wide; O=$(cat /home/claude/opt.name)            # name of the current optimiser run
if ! pgrep -f "fyo.py .*$O.pkl" > /dev/null && ! grep -q "^END" $O.txt 2>/dev/null; then
  I=$(cat /home/claude/opt.start); [ -f $O.pkl.p1 ] && I=$O.pkl.p1; [ -f $O.pkl ] && I=$O.pkl; cp $I $O.in.pkl
  (env $(cat /home/claude/opt.env) nohup setsid python3 fyo.py $O.in.pkl $O.pkl 60000 >> $O.txt 2>&1 &); echo "optimiser $O started from $I"; fi
sleep 2; date; tail -2 /home/claude/autosave.log; tail -1 $O.txt | cut -c1-100; tail -30 /home/claude/STATE.md
