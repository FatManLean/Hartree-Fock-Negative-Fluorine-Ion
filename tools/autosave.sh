#!/bin/bash
# every 10 minutes: push all working files to the checkpoint branch and confirm; only one copy runs
exec 8>/tmp/autosave.lock; flock -n 8 || exit 0
while true; do for i in 1 2 3 4; do r=$(timeout 240 /home/claude/checkpoint.sh 8>&- 2>&1 | tail -1); case "$r" in *OK*|*unchanged*) break;; esac; sleep 30; done; echo "$(date '+%F %T') $r" >> /home/claude/autosave.log; sleep 600; done
