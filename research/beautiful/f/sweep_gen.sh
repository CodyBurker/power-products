#!/bin/bash
# Agent F: one-generation repair radius in the frame; results in data/gen.txt
cd "$(dirname "$0")"
for pair in "24 48" "32 64" "40 80" "48 96" "56 112" "22 46" "30 62" "38 78" "46 94" "54 110"; do
  set -- $pair
  for opt in --nopack ""; do
    echo "== N=$1 -> M=$2 $opt" >> data/gen.txt
    timeout 900 /home/user/power-products/.venv/bin/python gen.py $1 $2 40 $opt 2>&1 | grep -E "R <=|doubled|Error" >> data/gen.txt
  done
done
