#!/bin/bash
cd /home/claude/lf; python3 lb.py $(cat /home/claude/order.full | tr '\n' ' ') > run.log 2>&1; date > RUNDONE
