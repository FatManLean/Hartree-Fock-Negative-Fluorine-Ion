#!/bin/bash
export OPENBLAS_NUM_THREADS=1 SM=1
echo "$@"; timeout 900 python3 g2.py "$@" 2>&1 | grep -v "^F.*True" | tail -${N:-24} | cut -c1-150
