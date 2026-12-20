#!/usr/bin/env python3
"""Narration source for the S19 preview: "The whole machine".

The three S19 rows of research/beautiful/EXPLAINER_SCRIPT.md (revised
22-scene script) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits them only
at natural clause boundaries so the animation can use the measured duration of
each clause; the integrity checks at the bottom assert that the segments
reconstruct the spoken rows exactly.
"""

from __future__ import annotations

# Exact spoken rows of the revised S19 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S19_L1": (
        "Let's put it all together. Sort the numbers. Cut the ladders into "
        "tiles. Fill the columns. Cancel what we can in groups. A hundred and "
        "forty-five left. Switch one triple. Twenty-eight. Flip another. "
        "Four. Give back six after spending ten. Zero."
    ),
    "S19_L2": (
        "And here is the result: forty-eight powers, using every number from "
        "one to ninety-six exactly once, with two products of over two "
        "thousand digits that are exactly equal."
    ),
    "S19_L3": (
        "Every move followed a rule. We never had to hunt through possible "
        "equations."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S19_L1a", "S19_L1", "Let's put it all together.", 0.22),
    ("S19_L1b", "S19_L1", "Sort the numbers.", 0.20),
    ("S19_L1c", "S19_L1", "Cut the ladders into tiles.", 0.20),
    ("S19_L1d", "S19_L1", "Fill the columns.", 0.20),
    ("S19_L1e", "S19_L1", "Cancel what we can in groups.", 0.22),
    ("S19_L1f", "S19_L1", "A hundred and forty-five left.", 0.24),
    ("S19_L1g", "S19_L1", "Switch one triple.", 0.20),
    ("S19_L1h", "S19_L1", "Twenty-eight.", 0.20),
    ("S19_L1i", "S19_L1", "Flip another.", 0.18),
    ("S19_L1j", "S19_L1", "Four.", 0.20),
    ("S19_L1k", "S19_L1", "Give back six after spending ten.", 0.22),
    ("S19_L1l", "S19_L1", "Zero.", 0.55),

    ("S19_L2a", "S19_L2", "And here is the result:", 0.20),
    ("S19_L2b", "S19_L2",
     "forty-eight powers, using every number from one to ninety-six exactly once,", 0.15),
    ("S19_L2c", "S19_L2",
     "with two products of over two thousand digits that are exactly equal.", 4.00),

    ("S19_L3a", "S19_L3", "Every move followed a rule.", 0.22),
    ("S19_L3b", "S19_L3",
     "We never had to hunt through possible equations.", 0.75),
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
