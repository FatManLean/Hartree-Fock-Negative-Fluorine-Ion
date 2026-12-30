#!/bin/bash
# prof.sh FILE START N: sample the running official Lean N times
cd /home/claude/kg; rm -f gdbout.txt
(LEAN_PATH=/home/claude/kg/of timeout 200 /home/claude/lo/lean-4.33.1-linux/bin/lean $1 > /dev/null 2>&1 &)
for i in $(seq 2000); do sleep .01; grep -q "$2" $4 2>/dev/null && break; done
P=$(pgrep -f "lo/lean-4.33.1-linux/bin/lean $1" | tail -1)
for i in $(seq $3); do gdb -p $P -batch -ex "thread apply all bt 60" 2>/dev/null | grep "^#" >> gdbout.txt; echo "=====" >> gdbout.txt; done
kill $P
