#!/usr/bin/env python3
"""Narration source for the S07 preview: "Tiles can slide and flip".

The five S07 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept verbatim
in ``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so the
animation can use the measured duration of each clause; the integrity checks
at the bottom assert that the segments reconstruct the spoken rows exactly.
"""

from __future__ import annotations

# Exact spoken rows of the S07 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S07_L1": (
        "Here's a worry. Suppose we find three exponents that work together, "
        "but the only space left is halfway up a column. Will moving them spoil "
        "the balance? Let's call a group like this a tile. Its exponents add up "
        "to the same amount on either side."
    ),
    "S07_L2": (
        "Slide it up one level. The left gains seven plus eleven extra twos. "
        "The right gains eighteen. Exactly the same gain. That's why any "
        "balanced tile keeps its torque wherever we slide it."
    ),
    "S07_L3": (
        "Now flip the tile: swap its left and right. Its exponents still "
        "cancel. Its torque just changes sign."
    ),
    "S07_L4": (
        "So we can fit a tile into a column now and decide which way it faces "
        "later. We can even change its torque by rearranging the exponents "
        "inside it."
    ),
    "S07_L5": (
        "This splits our problem into three separate jobs. Cut the exponents "
        "into tiles. Stack the tiles into the columns. And choose which way "
        "each tile faces, so that all the torques cancel."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S07_L1a", "S07_L1", "Here's a worry.", 0.30),
    ("S07_L1b", "S07_L1",
     "Suppose we find three exponents that work together,", 0.16),
    ("S07_L1c", "S07_L1",
     "but the only space left is halfway up a column.", 0.30),
    ("S07_L1d", "S07_L1", "Will moving them spoil the balance?", 0.30),
    ("S07_L1e", "S07_L1", "Let's call a group like this a tile.", 0.26),
    ("S07_L1f", "S07_L1",
     "Its exponents add up to the same amount on either side.", 0.45),

    ("S07_L2a", "S07_L2", "Slide it up one level.", 0.25),
    ("S07_L2b", "S07_L2",
     "The left gains seven plus eleven extra twos.", 0.22),
    ("S07_L2c", "S07_L2", "The right gains eighteen.", 0.22),
    ("S07_L2d", "S07_L2", "Exactly the same gain.", 0.30),
    ("S07_L2e", "S07_L2",
     "That's why any balanced tile keeps its torque wherever we slide it.",
     3.00),  # scripted PAUSE 3 s

    ("S07_L3a", "S07_L3", "Now flip the tile: swap its left and right.", 0.30),
    ("S07_L3b", "S07_L3", "Its exponents still cancel.", 0.30),
    ("S07_L3c", "S07_L3", "Its torque just changes sign.", 0.45),

    ("S07_L4a", "S07_L4", "So we can fit a tile into a column now", 0.22),
    ("S07_L4b", "S07_L4", "and decide which way it faces later.", 0.35),
    ("S07_L4c", "S07_L4", "We can even change its torque", 0.18),
    ("S07_L4d", "S07_L4", "by rearranging the exponents inside it.", 0.55),

    ("S07_L5a", "S07_L5",
     "This splits our problem into three separate jobs.", 0.30),
    ("S07_L5b", "S07_L5", "Cut the exponents into tiles.", 0.30),
    ("S07_L5c", "S07_L5", "Stack the tiles into the columns.", 0.35),
    ("S07_L5d", "S07_L5", "And choose which way each tile faces,", 0.18),
    ("S07_L5e", "S07_L5", "so that all the torques cancel.", 0.55),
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
if any("  " in text for _, _, text, _ in SEGMENTS):
    raise AssertionError("double space in a narration segment")

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
