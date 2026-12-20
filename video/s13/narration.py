#!/usr/bin/env python3
"""Narration source for the S13 preview: "Coins and crumbs".

The five S13 rows of research/beautiful/EXPLAINER_SCRIPT.md (recording
revision 2026-12-20, commits 33df8eff / 368b4266) are kept verbatim in
``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so the
animation can use the measured duration of each clause; the integrity checks
at the bottom assert that the segments reconstruct every spoken row exactly.
"""

from __future__ import annotations

# Exact spoken rows of the S13 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S13_L1": (
        "After the slides, the ladders have gaps: stretches of numbers nobody "
        "has used yet. What do we do with them?"
    ),
    "S13_L2": (
        "We cut every free stretch, from the bottom, into groups of four "
        "neighbours. Four evenly spaced numbers, so they always balance. "
        "We'll call them coins."
    ),
    "S13_L3": (
        "A coin can sit in a column in an order whose torque is zero. That's "
        "what we did with fifteen, seventeen, nineteen, twenty-one at n equals "
        "eleven. But a coin on the odd ladder has other orders too, with torque "
        "six, eight or ten, or minus those. Put that in your pocket; we'll "
        "spend it at the end."
    ),
    "S13_L4": (
        "Each stretch leaves at most three numbers. Pair up neighbours into "
        "dominoes. Two dominoes with equal gaps make another balanced four. "
        "Any stragglers go into the tray."
    ),
    "S13_L5": (
        "So at n equals forty-eight there are three crumbs: ninety-four, ninety "
        "and fifty-eight. They go into the tray, bottom up, alternating sides, "
        "and the four cells above them take the tile of four. For large n there "
        "are never more than ten crumbs, while the tray grows with n."
    ),
}

# (id, line, text, silence after in seconds)
# The script's ON SCREEN L1 has "PAUSE 3 s."; it is the exact 3.000 s gap after
# the last clause of L1 (verified in qa_check.py).
SEGMENTS = [
    ("S13_L1a", "S13_L1", "After the slides, the ladders have gaps:", 0.22),
    ("S13_L1b", "S13_L1", "stretches of numbers nobody has used yet.", 0.34),
    ("S13_L1c", "S13_L1", "What do we do with them?", 3.00),

    ("S13_L2a", "S13_L2", "We cut every free stretch,", 0.14),
    ("S13_L2b", "S13_L2", "from the bottom,", 0.14),
    ("S13_L2c", "S13_L2", "into groups of four neighbours.", 0.28),
    ("S13_L2d", "S13_L2", "Four evenly spaced numbers,", 0.14),
    ("S13_L2e", "S13_L2", "so they always balance.", 0.28),
    ("S13_L2f", "S13_L2", "We'll call them coins.", 0.42),

    ("S13_L3a", "S13_L3", "A coin can sit in a column in an order whose torque is zero.", 0.24),
    ("S13_L3b", "S13_L3",
     "That's what we did with fifteen, seventeen, nineteen, twenty-one at n equals eleven.", 0.32),
    ("S13_L3c", "S13_L3", "But a coin on the odd ladder has other orders too,", 0.16),
    ("S13_L3d", "S13_L3", "with torque six, eight or ten, or minus those.", 0.30),
    ("S13_L3e", "S13_L3", "Put that in your pocket;", 0.12),
    ("S13_L3f", "S13_L3", "we'll spend it at the end.", 0.42),

    ("S13_L4a", "S13_L4", "Each stretch leaves at most three numbers.", 0.24),
    ("S13_L4b", "S13_L4", "Pair up neighbours into dominoes.", 0.22),
    ("S13_L4c", "S13_L4", "Two dominoes with equal gaps make another balanced four.", 0.30),
    ("S13_L4d", "S13_L4", "Any stragglers go into the tray.", 0.36),

    ("S13_L5a", "S13_L5", "So at n equals forty-eight there are three crumbs:", 0.18),
    ("S13_L5b", "S13_L5", "ninety-four, ninety and fifty-eight.", 0.32),
    ("S13_L5c", "S13_L5", "They go into the tray, bottom up, alternating sides,", 0.24),
    ("S13_L5d", "S13_L5", "and the four cells above them take the tile of four.", 0.34),
    ("S13_L5e", "S13_L5", "For large n there are never more than ten crumbs,", 0.20),
    ("S13_L5f", "S13_L5", "while the tray grows with n.", 0.45),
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
