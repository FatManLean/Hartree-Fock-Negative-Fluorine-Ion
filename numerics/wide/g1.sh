#!/bin/bash
export OPENBLAS_NUM_THREADS=1 SM=1
echo "$@"; timeout 900 python3 gen.py "$@" 2>&1 | grep -v Warn | tail -${N:-12} | cut -c1-150
