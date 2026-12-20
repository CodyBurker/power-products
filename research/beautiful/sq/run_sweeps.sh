#!/bin/bash
# sequential sweeps, one process at a time; each with a time limit
cd "$(dirname "$0")"
PY=/home/user/power-products/.venv/bin/python
for spec in "leN2 --r1odd" "near58" "leN2" "le58" "topN --r1odd" "topN" "near58 --r1odd"; do
  set -- $spec
  tag=$1${2:+_r1odd}
  rm -f data/sweep_$tag.txt
  timeout 2400 $PY sweep.py $1 262 20000 4 $2 --out data/sweep_$tag.txt > data/fails_$tag.txt 2>&1
done
