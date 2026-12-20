#!/usr/bin/env python3
"""Narration source for the S10 preview: "Which tiles do the columns need?".

The four S10 rows of research/beautiful/EXPLAINER_SCRIPT.md (revised 22-scene
script) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits them only at
natural clause boundaries so the animation can use the measured duration of
each clause; the integrity checks at the bottom assert that the segments
reconstruct the spoken rows exactly.
"""

from __future__ import annotations

# Exact spoken rows of the revised S10 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S10_L1": (
        "Now we need to fill the columns. What's easy to make out of evenly "
        "spaced numbers? Take four neighbours. The outside pair always adds up "
        "to the same as the inside pair."
    ),
    "S10_L2": (
        "So use fours wherever we can. Three cells left? Make a triple. One "
        "lonely cell? Borrow back a four and make a five. Two lonely cells "
        "give us a six."
    ),
    "S10_L3": (
        "Let's try forty-eight powers. We need six triples, one five and one "
        "six. Everything else fits in fours or goes in the tray."
    ),
    "S10_L4": (
        "The shopping list changes as the board grows. But we can count how "
        "many tiles we'll need just by looking at the heights of the columns."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S10_L1a", "S10_L1", "Now we need to fill the columns.", 0.35),
    ("S10_L1b", "S10_L1",
     "What's easy to make out of evenly spaced numbers?", 0.35),
    ("S10_L1c", "S10_L1", "Take four neighbours.", 0.35),
    ("S10_L1d", "S10_L1",
     "The outside pair always adds up to the same as the inside pair.", 0.85),

    ("S10_L2a", "S10_L2", "So use fours wherever we can.", 0.35),
    ("S10_L2b", "S10_L2", "Three cells left? Make a triple.", 0.35),
    ("S10_L2c", "S10_L2",
     "One lonely cell? Borrow back a four and make a five.", 0.35),
    ("S10_L2d", "S10_L2", "Two lonely cells give us a six.", 0.80),

    ("S10_L3a", "S10_L3", "Let's try forty-eight powers.", 0.35),
    ("S10_L3b", "S10_L3", "We need six triples, one five and one six.", 0.40),
    ("S10_L3c", "S10_L3",
     "Everything else fits in fours or goes in the tray.", 0.90),

    ("S10_L4a", "S10_L4",
     "The shopping list changes as the board grows.", 0.35),
    ("S10_L4b", "S10_L4",
     "But we can count how many tiles we'll need", 0.20),
    ("S10_L4c", "S10_L4",
     "just by looking at the heights of the columns.", 0.90),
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
