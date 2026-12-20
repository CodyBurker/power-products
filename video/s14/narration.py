#!/usr/bin/env python3
"""Narration source for the S14 preview: "Everything exactly once".

The three S14 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept verbatim
in ``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so the
animation can use the measured duration of each clause; the integrity checks at
the bottom assert that the segments reconstruct the spoken rows exactly.
"""

from __future__ import annotations

# Exact spoken rows of the S14 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S14_L1": (
        "Now follow a single number. Where did it start, and where did it end up?"
    ),
    "S14_L2": (
        "We cut the ladders into pieces, then fitted those pieces into the "
        "columns. Every number has one job."
    ),
    "S14_L3": (
        "A picture can show that for ninety-six numbers. For every larger board "
        "covered by the rule, the written proof tracks exactly where each strip "
        "begins and ends. That's how we know there are no gaps or overlaps."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S14_L1a", "S14_L1", "Now follow a single number.", 0.20),
    ("S14_L1b", "S14_L1",
     "Where did it start, and where did it end up?", 1.25),

    ("S14_L2a", "S14_L2", "We cut the ladders into pieces,", 0.10),
    ("S14_L2b", "S14_L2",
     "then fitted those pieces into the columns.", 0.10),
    ("S14_L2c", "S14_L2", "Every number has one job.", 0.85),

    ("S14_L3a", "S14_L3",
     "A picture can show that for ninety-six numbers.", 0.22),
    ("S14_L3b", "S14_L3",
     "For every larger board covered by the rule, the written proof tracks "
     "exactly where each strip begins and ends.", 0.22),
    ("S14_L3c", "S14_L3",
     "That's how we know there are no gaps or overlaps.", 0.95),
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
