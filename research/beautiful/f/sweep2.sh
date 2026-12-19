#!/bin/bash
# Agent F sweep: strong local 2-adic balance (selfbal2.py), N = 0, 6 mod 8; results appended to data/selfbal2.txt
cd "$(dirname "$0")"
for N in $(seq 14 2 400); do
  r=$((N % 8)); if [ $r -ne 0 ] && [ $r -ne 6 ]; then continue; fi
  timeout 150 /home/user/power-products/.venv/bin/python selfbal2.py $N 90 --r4 >> data/selfbal2.txt || echo "$N --r4 TIMEOUT" >> data/selfbal2.txt
done
