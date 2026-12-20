#!/bin/bash
# Agent F: arithmetic repair radius (no packing) incl. the odd transition N -> 2N+2 (class 3 -> 3)
cd "$(dirname "$0")"
for pair in "56 112" "64 128" "22 46" "30 62" "38 78" "46 94" "54 110" "62 126"; do
  set -- $pair
  echo "== N=$1 -> M=$2 --nopack" >> data/gen.txt
  timeout 600 /home/user/power-products/.venv/bin/python gen.py $1 $2 40 --nopack 2>&1 | grep -E "R <=|doubled|Error" >> data/gen.txt
done
