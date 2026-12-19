#!/bin/bash
# sweep: strongest local-balance model (L>=4 columns D=0, column 1 D=0, length-3 columns sum 0)
cd "$(dirname "$0")"
for N in "$@"; do
  timeout 200 /home/user/power-products/.venv/bin/python selfbal.py $N --l4 --col1 --l3pair 90 | head -1 >> data/selfbal_strong.txt
done
