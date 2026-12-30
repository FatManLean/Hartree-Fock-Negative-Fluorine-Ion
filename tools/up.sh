#!/bin/bash
# restart every background job after a machine restart
rm -f /home/claude/ml/.lake/build/lake.lock
pgrep -f mb/run.py >/dev/null || (nohup setsid python3 /home/claude/mb/run.py > /home/claude/mb/run.out 2>&1 &)
pgrep -f checkpoint_loop >/dev/null || (nohup setsid bash -c '# checkpoint_loop
while true; do sleep 1800; /home/claude/checkpoint.sh >> /home/claude/ckpt_log.txt 2>&1; done' >/dev/null 2>&1 &)
pgrep -f wide/poll.sh >/dev/null || (nohup setsid bash /home/claude/hfion/wide/poll.sh >/dev/null 2>&1 &)
