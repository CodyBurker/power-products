#!/usr/bin/env python3
"""Narration source for the S05 preview: "Two ladders, and a count".

The four S05 rows of research/beautiful/EXPLAINER_SCRIPT.md (revised in the
owner's 22-scene edit, commits 33df8eff / 368b4266) are kept verbatim in
``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so the
animation can use the measured duration of each clause; the integrity checks
at the bottom assert that the segments reconstruct the spoken rows exactly.
"""

from __future__ import annotations

# Exact spoken rows of the revised S05 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S05_L1": (
        "Let's put the exponents back for a moment. Which numbers did we get "
        "to choose from? To build a column three high, we need room to double "
        "twice. Five makes it. Seven doesn't. So every odd number bigger than "
        "a quarter of twenty-two becomes an exponent. And if its double fits "
        "on the board, we get that too."
    ),
    "S05_L2": (
        "Think of these as two ladders. The odd numbers go up by two. Their "
        "doubles go up by four. We'll use that difference to make our addition "
        "puzzles practically solve themselves."
    ),
    "S05_L3": (
        "Now count. For n equals eleven there are eleven bases and eleven "
        "exponents. Perfect: eleven powers."
    ),
    "S05_L4": (
        "What if we grow the board? Watch the count as we add two numbers at a "
        "time. Sometimes we're short a base. Sometimes we have one to spare. "
        "The pattern repeats every four steps, so we'll only ever need to "
        "change one number's job."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S05_L1a", "S05_L1", "Let's put the exponents back for a moment.", 0.28),
    ("S05_L1b", "S05_L1", "Which numbers did we get to choose from?", 0.28),
    ("S05_L1c", "S05_L1",
     "To build a column three high, we need room to double twice.", 0.18),
    ("S05_L1c2", "S05_L1", "Five makes it.", 0.16),
    ("S05_L1c3", "S05_L1", "Seven doesn't.", 0.30),
    ("S05_L1d1", "S05_L1",
     "So every odd number bigger than a quarter of twenty-two", 0.15),
    ("S05_L1d2", "S05_L1", "becomes an exponent.", 0.28),
    ("S05_L1e1", "S05_L1", "And if its double fits on the board,", 0.15),
    ("S05_L1e2", "S05_L1", "we get that too.", 0.42),

    ("S05_L2a", "S05_L2", "Think of these as two ladders.", 0.25),
    ("S05_L2b", "S05_L2", "The odd numbers go up by two.", 0.25),
    ("S05_L2c", "S05_L2", "Their doubles go up by four.", 0.25),
    ("S05_L2d", "S05_L2",
     "We'll use that difference to make our addition puzzles practically solve themselves.",
     0.45),

    ("S05_L3a", "S05_L3", "Now count.", 0.22),
    ("S05_L3b", "S05_L3",
     "For n equals eleven there are eleven bases and eleven exponents.", 0.25),
    ("S05_L3c", "S05_L3", "Perfect: eleven powers.", 0.50),

    ("S05_L4a", "S05_L4", "What if we grow the board?", 0.25),
    ("S05_L4b", "S05_L4",
     "Watch the count as we add two numbers at a time.", 0.25),
    ("S05_L4c", "S05_L4", "Sometimes we're short a base.", 0.25),
    ("S05_L4d", "S05_L4", "Sometimes we have one to spare.", 0.25),
    ("S05_L4e1", "S05_L4", "The pattern repeats every four steps,", 0.15),
    ("S05_L4e2", "S05_L4",
     "so we'll only ever need to change one number's job.", 0.60),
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
