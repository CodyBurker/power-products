#!/usr/bin/env python3
"""Agent N, round 2.  Splits a PATH file into the pieces a cold reviewer is shown one at a time
(REVIEW_PACKET.md).

usage: review_split.py PATH_FILE OUTDIR

writes   00_header.md              how to read, the tags, the words (no construction content)
         NN_1_question.md          the question of move NN
         NN_2_move.md              "Move" and "What it buys"
         NN_3_example.md           the n = 39 paragraph (and the close-ups it names)
         NN_4_lean_tags.md         the Lean declarations and the tags
         99_end.md                 the table of inactive mechanisms and the tally
and prints the number of moves.  The header's two paragraphs about the worked example are kept
(they name where the verified data is; the reviewer is told not to open those files).
"""
import os
import re
import sys


def main(path, outdir):
    text = open(path).read()
    os.makedirs(outdir, exist_ok=True)
    parts = re.split(r'^---\n\n(?=## )', text, flags=re.M)
    header, sections = parts[0], parts[1:]
    open(os.path.join(outdir, '00_header.md'), 'w').write(header)
    n = 0
    end = []
    for sec in sections:
        m = re.match(r'## Move (\d+) — (.*)\n', sec)
        if not m:
            end.append(sec)
            continue
        n += 1
        i = int(m[1])
        title = f"## Move {i} — {m[2]}\n\n"
        q, rest = sec[m.end():].split("*— stop: write your own attempt before reading on —*", 1)
        mv, rest = rest.split("**n = 39.**", 1)
        ex, lt = rest.split("**Lean.**", 1)
        for k, body in (('1_question', title + q.strip() + "\n"),
                        ('2_move', mv.strip() + "\n"),
                        ('3_example', "**n = 39.**" + ex.rstrip() + "\n"),
                        ('4_lean_tags', "**Lean.**" + lt.rstrip() + "\n")):
            open(os.path.join(outdir, f'{i:02d}_{k}.md'), 'w').write(body)
    open(os.path.join(outdir, '99_end.md'), 'w').write("\n---\n\n".join(end))
    print(n, "moves written to", outdir)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
