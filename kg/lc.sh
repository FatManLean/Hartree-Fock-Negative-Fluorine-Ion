#!/bin/bash
# lc.sh FILE: compile FILE.lean here with the local Lean
cd /home/claude/kg; LEAN_PATH=/home/claude/kg /home/claude/src/lean4/build/release/stage1/bin/lean -o $1.olean $1.lean 2>&1 | head -${2:-40}
