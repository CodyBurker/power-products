#!/usr/bin/env python3
"""Narration source for the S09 preview: "Give or take one".

The five S09 rows of research/beautiful/EXPLAINER_SCRIPT.md (revised version,
line times 9:41-10:35) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits them
only at natural clause boundaries so the animation can use the measured duration
of each clause; the integrity checks at the bottom assert that the segments
reconstruct the spoken rows exactly.  L4 carries the script's exact PAUSE 3 s.
"""

from __future__ import annotations

# Exact spoken rows of the revised S09 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S09_L1": (
        "Remember that occasional extra base? The tray gives us a place to lose one."
    ),
    "S09_L2": (
        "At fourteen powers we need to lose one base. Take sixteen off the top of "
        "the tray and use it as an exponent. Done."
    ),
    "S09_L3": (
        "What if we're short a base? At thirty-seven powers, scan the exponents "
        "for a square. There's forty-nine. Could we use it as a base without "
        "upsetting the sevens?"
    ),
    "S09_L4": (
        "Forty-nine is seven squared. So raising it to the nineteenth power gives "
        "us seven to the thirty-eighth. Put those on opposite sides and they "
        "balance all by themselves. Seven was already a base. Forty-nine is our "
        "new one."
    ),
    "S09_L5": (
        "The neat part is where those exponents came from. Nineteen and its double "
        "were waiting on our two ladders."
    ),
}

# (id, line, text, silence after in seconds).  L4e carries the script's PAUSE 3 s.
SEGMENTS = [
    ("S09_L1a", "S09_L1", "Remember that occasional extra base?", 0.30),
    ("S09_L1b", "S09_L1", "The tray gives us a place to lose one.", 0.45),

    ("S09_L2a", "S09_L2", "At fourteen powers we need to lose one base.", 0.30),
    ("S09_L2b", "S09_L2", "Take sixteen off the top of the tray", 0.18),
    ("S09_L2c", "S09_L2", "and use it as an exponent.", 0.30),
    ("S09_L2d", "S09_L2", "Done.", 0.45),

    ("S09_L3a", "S09_L3", "What if we're short a base?", 0.28),
    ("S09_L3b", "S09_L3", "At thirty-seven powers,", 0.15),
    ("S09_L3c", "S09_L3", "scan the exponents for a square.", 0.30),
    ("S09_L3d", "S09_L3", "There's forty-nine.", 0.30),
    ("S09_L3e", "S09_L3",
     "Could we use it as a base without upsetting the sevens?", 0.45),

    ("S09_L4a", "S09_L4", "Forty-nine is seven squared.", 0.25),
    ("S09_L4b", "S09_L4",
     "So raising it to the nineteenth power gives us seven to the thirty-eighth.",
     0.30),
    ("S09_L4c", "S09_L4",
     "Put those on opposite sides and they balance all by themselves.", 0.30),
    ("S09_L4d", "S09_L4", "Seven was already a base.", 0.28),
    ("S09_L4e", "S09_L4", "Forty-nine is our new one.", 3.00),

    ("S09_L5a", "S09_L5",
     "The neat part is where those exponents came from.", 0.30),
    ("S09_L5b", "S09_L5",
     "Nineteen and its double were waiting on our two ladders.", 0.55),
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
