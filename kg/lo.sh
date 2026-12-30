#!/bin/bash
# compile NAME with the official release, outputs in of/
cd /home/claude/kg; for n in "$@"; do LEAN_PATH=/home/claude/kg/of timeout 900 /home/claude/lo/lean-4.33.1-linux/bin/lean -o of/$n.olean -i of/$n.ilean $n.lean 2>&1 | grep -v "^$" | head -20; done
