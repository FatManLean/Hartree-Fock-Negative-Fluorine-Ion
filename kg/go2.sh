#!/bin/bash
# go2.sh TAG y m delta [L]: like go.sh, with file names of its own
cd /home/claude/kg; N=OPN_$1; OPENBLAS_NUM_THREADS=1 python3 kn.py $2 $3 $4 $N.lean $5 > $N.log 2>&1 || { tail -2 $N.log; exit 1; }
./lo.sh $N >> $N.log; python3 RunN.py $N; sed "s/runn.log/run_$1.log/" RunN.lean > RunN_$1.lean; rm -f run_$1.log; ./ro.sh RunN_$1.lean 900 12 >> $N.log
echo "$(date +%H:%M) y $2 m $3 delta $4 | $(grep ^y $N.log) | $(grep flags run_$1.log | grep -vc "\[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1\]") not passed | $(tail -1 run_$1.log)" >> sectors.log
