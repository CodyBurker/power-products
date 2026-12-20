#!/usr/bin/env python3
"""Narration source for the S16 preview: "Fixed sides: plus, minus, minus, plus".

The seven S16 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept verbatim
in ``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so the
animation can use the measured duration of each clause; the integrity checks
at the bottom assert that the segments reconstruct the spoken rows exactly
(word for word, character for character).
"""

from __future__ import annotations

# Exact spoken rows of the revised S16 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S16_L1": (
        "Every number has a home. Now which side should it go on? Before trying "
        "to balance the whole board, let's see how much cancels in pairs."
    ),
    "S16_L2": (
        "The triples all have the same torque. Face them alternately: plus, "
        "minus, plus, minus. They cancel in pairs. The sixes too."
    ),
    "S16_L3": (
        "The fives are more interesting: their torques go down by two each "
        "time. Say A, A minus two, A minus four, A minus six. Pause and see "
        "if you can find signs that make these four cancel."
    ),
    "S16_L4": (
        "Give the outer two one sign and the inner two the other. It's the "
        "very same trick we used to make tiles of four. The numbers are "
        "evenly spaced, so the two sums agree."
    ),
    "S16_L5": (
        "Coins sit in their torque-zero order. Crumbs alternate. So what's "
        "left over? Only the ends of the families that didn't fill a complete "
        "block, and the crumbs. A handful of tiles."
    ),
    "S16_L6": (
        "On this board all six triples cancel. Add up the remaining pushes "
        "and we're still off by a hundred and forty-five."
    ),
    "S16_L7": (
        "However big the board gets, only a few loose ends survive. Their "
        "combined push grows at most in proportion to the size of the board."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S16_L1a", "S16_L1", "Every number has a home.", 0.28),
    ("S16_L1b", "S16_L1", "Now which side should it go on?", 0.28),
    ("S16_L1c", "S16_L1",
     "Before trying to balance the whole board, let's see how much cancels in pairs.",
     0.40),

    ("S16_L2a", "S16_L2", "The triples all have the same torque.", 0.25),
    ("S16_L2b", "S16_L2",
     "Face them alternately: plus, minus, plus, minus.", 0.25),
    ("S16_L2c", "S16_L2", "They cancel in pairs.", 0.25),
    ("S16_L2d", "S16_L2", "The sixes too.", 0.45),

    ("S16_L3a", "S16_L3",
     "The fives are more interesting: their torques go down by two each time.",
     0.30),
    ("S16_L3b", "S16_L3", "Say A, A minus two, A minus four, A minus six.", 0.35),
    ("S16_L3c", "S16_L3",
     "Pause and see if you can find signs that make these four cancel.", 6.00),

    ("S16_L4a", "S16_L4",
     "Give the outer two one sign and the inner two the other.", 0.25),
    ("S16_L4b", "S16_L4",
     "It's the very same trick we used to make tiles of four.", 0.25),
    ("S16_L4c", "S16_L4",
     "The numbers are evenly spaced, so the two sums agree.", 0.40),

    ("S16_L5a", "S16_L5", "Coins sit in their torque-zero order.", 0.25),
    ("S16_L5b", "S16_L5", "Crumbs alternate.", 0.25),
    ("S16_L5c", "S16_L5", "So what's left over?", 0.30),
    ("S16_L5d", "S16_L5",
     "Only the ends of the families that didn't fill a complete block, and the crumbs.",
     0.25),
    ("S16_L5e", "S16_L5", "A handful of tiles.", 0.45),

    ("S16_L6a", "S16_L6", "On this board all six triples cancel.", 0.25),
    ("S16_L6b", "S16_L6",
     "Add up the remaining pushes and we're still off by a hundred and forty-five.",
     0.45),

    ("S16_L7a", "S16_L7",
     "However big the board gets, only a few loose ends survive.", 0.25),
    ("S16_L7b", "S16_L7",
     "Their combined push grows at most in proportion to the size of the board.",
     0.75),
]

LEAD_IN_S = 0.60

# ---- integrity checks -------------------------------------------------------
for line, expected in LINES.items():
    pieces = [text for _, seg_line, text, _ in SEGMENTS if seg_line == line]
    if not pieces:
        raise AssertionError(f"No segments for {line}")
    got = " ".join(pieces)
    if got != expected:
        raise AssertionError(
            "Narration drift in %s:\n  expected: %s\n  got:      %s" % (line, expected, got)
        )
    # Word-consistency assertion: the ordered word list of the segments is
    # exactly the ordered word list of the script line (no dropped, added or
    # re-ordered word, no double space, no punctuation drift).
    seg_words = " ".join(pieces).split()
    line_words = expected.split()
    if seg_words != line_words:
        raise AssertionError(f"Word drift in {line}: {seg_words} != {line_words}")
    if "  " in got or got != got.strip():
        raise AssertionError(f"Whitespace drift in {line}")

# Segment ids must be unique and belong to the seven lines.
ids = [sid for sid, *_ in SEGMENTS]
if len(ids) != len(set(ids)):
    raise AssertionError("duplicate segment ids")
if set(l for _, l, _, _ in SEGMENTS) != set(LINES):
    raise AssertionError("SEGMENTS and LINES cover different lines")

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
