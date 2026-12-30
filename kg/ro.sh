#!/bin/bash
# run FILE with the official release
cd /home/claude/kg; LEAN_PATH=/home/claude/kg/of timeout ${2:-300} /home/claude/lo/lean-4.33.1-linux/bin/lean $1 2>&1 | grep -v "^$" | head -${3:-20}
