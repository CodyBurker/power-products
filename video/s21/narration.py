#!/usr/bin/env python3
"""Narration source for the S21 preview: "What \"checked by a computer\" means".

The two S21 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept verbatim in
``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so the
animation can use the measured duration of each clause; the integrity checks
at the bottom assert that the segments reconstruct the spoken rows exactly.
"""

from __future__ import annotations

# Exact spoken rows of the revised S21 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S21_L1": (
        "What exactly did Lean check? Here's the statement. For every n from "
        "three on, there's a way to use each number once and make the two "
        "products equal. Lean's kernel checks the reasoning that gets us "
        "there, including the bounds we skipped over."
    ),
    "S21_L2": (
        "The animations are my explanation. If you'd like to check a "
        "particular step, the scene notes point to the corresponding "
        "mathematics."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S21_L1a", "S21_L1", "What exactly did Lean check?", 0.28),
    ("S21_L1b", "S21_L1", "Here's the statement.", 0.36),
    ("S21_L1c1", "S21_L1", "For every n from three on,", 0.15),
    ("S21_L1c2", "S21_L1", "there's a way to use each number once", 0.14),
    ("S21_L1c3", "S21_L1", "and make the two products equal.", 0.30),
    ("S21_L1d1", "S21_L1",
     "Lean's kernel checks the reasoning that gets us there,", 0.14),
    ("S21_L1d2", "S21_L1", "including the bounds we skipped over.", 0.42),

    ("S21_L2a", "S21_L2", "The animations are my explanation.", 0.24),
    ("S21_L2b", "S21_L2", "If you'd like to check a particular step,", 0.15),
    ("S21_L2c", "S21_L2",
     "the scene notes point to the corresponding mathematics.", 1.20),
]

LEAD_IN_S = 0.60

# ---- integrity checks -------------------------------------------------------
for line, expected in LINES.items():
    pieces = [text for _, seg_line, text, _ in SEGMENTS if seg_line == line]
    got = " ".join(pieces)
    if got != expected:
        raise AssertionError(
            "Narration drift in %s:\n  expected: %s\n  got:      %s" % (line, expected, got)
        )

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
