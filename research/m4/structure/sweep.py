"""Sweep a construction module over n; one line per n (untrusted aid).
Usage: python3 sweep.py MODULE N_FROM N_TO [STEP]"""
import importlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
mod = importlib.import_module(sys.argv[1])
a, b = int(sys.argv[2]), int(sys.argv[3])
step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
for n in range(a, b + 1, step):
    mod.run(n)
