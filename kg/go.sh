#!/bin/bash
# go.sh y m delta [L]: export a sector and run it in the official kernel
cd /home/claude/kg; N=OPN; OPENBLAS_NUM_THREADS=1 python3 kn.py $1 $2 $3 $N.lean $4 || exit 1
./lo.sh $N; [ -f of/$N.olean ] || exit 1; rm -f runn.log; ./ro.sh RunN.lean 500 12; grep flags runn.log | grep -v "\[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1\]" | head -${5:-8}; tail -1 runn.log; date
