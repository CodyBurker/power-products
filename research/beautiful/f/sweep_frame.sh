#!/bin/bash
# Agent F: frame feasibility sweep; results appended to data/frame.txt
cd "$(dirname "$0")"
for N in $(seq 8 2 160); do
  timeout 150 /home/user/power-products/.venv/bin/python frame.py $N 90 >> data/frame.txt 2>&1 || echo "$N TIMEOUT/ERR" >> data/frame.txt
  if [ $(( (N/2) % 4 )) -eq 1 ]; then timeout 150 /home/user/power-products/.venv/bin/python frame.py $N 90 --spec345 >> data/frame.txt 2>&1 || echo "$N spec345 TIMEOUT/ERR" >> data/frame.txt; fi
done
