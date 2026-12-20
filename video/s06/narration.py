#!/usr/bin/env python3
"""Narration source for the S06 preview: "The prime 2 is a torque".

The six S06 spoken rows of research/beautiful/EXPLAINER_SCRIPT.md (revised
22-scene script) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits them only
at natural clause boundaries so the animation can use the measured duration of
each clause; the integrity checks at the bottom assert that the segments
reconstruct every spoken row exactly.  The 3 s pause after L5 is the gap of its
final segment.
"""

from __future__ import annotations

# Exact spoken rows of the revised S06 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S06_L1": (
        "We've balanced the threes and the fives. Why haven't we balanced the "
        "twos? Look at twelve. It took two doublings to get there from three. "
        "So each copy of twelve carries two twos. Eleven copies give us "
        "twenty-two. We can read that straight off the board. Height times "
        "exponent."
    ),
    "S06_L2": (
        "Distance times weight. That sounds like a lever. Tip the column "
        "sideways, put the pivot at the odd number, and let the two sides of "
        "our equation push in opposite directions. We'll call the net turning "
        "effect torque. If the levers balance altogether, we've matched the "
        "twos."
    ),
    "S06_L3": (
        "Column three: seven at the pivot counts zero. Eighteen on the right, "
        "at arm one: minus eighteen. Eleven on the left, at arm two: plus "
        "twenty-two. Total: plus four."
    ),
    "S06_L4": (
        "Column five: nine at the pivot, zero. Twenty-two on the left at arm "
        "one: plus twenty-two. Thirteen on the right at arm two: minus "
        "twenty-six. Total: minus four."
    ),
    "S06_L5": "Plus four and minus four. They cancel.",
    "S06_L6": (
        "And column one, the powers of two? Its four upper cells hold "
        "seventeen, fifteen, twenty-one and nineteen. They balance to exactly "
        "zero. Fourteen sits at the pivot, so it adds nothing. Total torque, "
        "zero. That's why both sides have the same hundred and thirty-seven "
        "twos."
    ),
}

PAUSE_AFTER_L5_S = 3.00

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S06_L1a", "S06_L1", "We've balanced the threes and the fives.", 0.25),
    ("S06_L1b", "S06_L1", "Why haven't we balanced the twos?", 0.35),
    ("S06_L1c", "S06_L1", "Look at twelve.", 0.25),
    ("S06_L1d", "S06_L1", "It took two doublings to get there from three.", 0.25),
    ("S06_L1e", "S06_L1", "So each copy of twelve carries two twos.", 0.25),
    ("S06_L1f", "S06_L1", "Eleven copies give us twenty-two.", 0.25),
    ("S06_L1g", "S06_L1", "We can read that straight off the board.", 0.18),
    ("S06_L1h", "S06_L1", "Height times exponent.", 0.45),

    ("S06_L2a", "S06_L2", "Distance times weight.", 0.25),
    ("S06_L2b", "S06_L2", "That sounds like a lever.", 0.22),
    ("S06_L2c", "S06_L2",
     "Tip the column sideways, put the pivot at the odd number,", 0.18),
    ("S06_L2d", "S06_L2",
     "and let the two sides of our equation push in opposite directions.", 0.22),
    ("S06_L2e", "S06_L2", "We'll call the net turning effect torque.", 0.22),
    ("S06_L2f", "S06_L2",
     "If the levers balance altogether, we've matched the twos.", 0.50),

    ("S06_L3a", "S06_L3", "Column three: seven at the pivot counts zero.", 0.28),
    ("S06_L3b", "S06_L3",
     "Eighteen on the right, at arm one: minus eighteen.", 0.28),
    ("S06_L3c", "S06_L3",
     "Eleven on the left, at arm two: plus twenty-two.", 0.28),
    ("S06_L3d", "S06_L3", "Total: plus four.", 0.55),

    ("S06_L4a", "S06_L4", "Column five: nine at the pivot, zero.", 0.28),
    ("S06_L4b", "S06_L4",
     "Twenty-two on the left at arm one: plus twenty-two.", 0.28),
    ("S06_L4c", "S06_L4",
     "Thirteen on the right at arm two: minus twenty-six.", 0.28),
    ("S06_L4d", "S06_L4", "Total: minus four.", 0.55),

    ("S06_L5a", "S06_L5", "Plus four and minus four.", 0.30),
    ("S06_L5b", "S06_L5", "They cancel.", PAUSE_AFTER_L5_S),

    ("S06_L6a", "S06_L6", "And column one, the powers of two?", 0.30),
    ("S06_L6b", "S06_L6",
     "Its four upper cells hold seventeen, fifteen, twenty-one and nineteen.", 0.30),
    ("S06_L6c", "S06_L6", "They balance to exactly zero.", 0.30),
    ("S06_L6d", "S06_L6",
     "Fourteen sits at the pivot, so it adds nothing.", 0.30),
    ("S06_L6e", "S06_L6", "Total torque, zero.", 0.30),
    ("S06_L6f", "S06_L6",
     "That's why both sides have the same hundred and thirty-seven twos.", 0.55),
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
if [seg[0] for seg in SEGMENTS if seg[1] == "S06_L5"][-1] != "S06_L5b":
    raise AssertionError("S06_L5 must end with segment S06_L5b")
if SEGMENTS[[seg[0] for seg in SEGMENTS].index("S06_L5b")][3] != PAUSE_AFTER_L5_S:
    raise AssertionError("the 3 s pause must follow S06_L5b")

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
