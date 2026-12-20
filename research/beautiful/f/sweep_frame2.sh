#!/bin/bash
cd "$(dirname "$0")"
for N in $(seq 92 2 160); do
  n=$((N/2)); if [ $((n % 8)) -eq 6 ]; then echo "$N n=6 mod 8 skipped (impossible by A2)" >> data/frame.txt; continue; fi
  if [ $((n % 4)) -eq 1 ]; then o=--spec345; else o=""; fi
  timeout 120 /home/user/power-products/.venv/bin/python frame.py $N 60 $o >> data/frame.txt 2>&1 || echo "$N TIMEOUT/ERR" >> data/frame.txt
done
