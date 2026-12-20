#!/usr/bin/env python3
"""Narration source for the S15 preview: "Is there room?".

The four S15 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept verbatim
in ``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so
the animation can use the measured duration of each clause; the integrity
checks at the bottom assert that the segments reconstruct the spoken rows
exactly.
"""

from __future__ import annotations

# Exact spoken rows of the revised S15 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S15_L1": (
        "There's still a way this could go wrong. What if two strips reach "
        "for the same rung? The shorter ladder is where I'd worry."
    ),
    "S15_L2": (
        "At four thousand ninety-six powers, watch the strips fill it up. "
        "At the top we have sixty-nine rungs to spare."
    ),
    "S15_L3": (
        "One picture cannot guarantee they'll always fit. The proof bounds "
        "how fast each strip grows and allows for the extra rungs we might "
        "need when we round."
    ),
    "S15_L4": (
        "From four thousand ninety-six on, even those upper bounds fit."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S15_L1a", "S15_L1", "There's still a way this could go wrong.", 0.30),
    ("S15_L1b", "S15_L1", "What if two strips reach for the same rung?", 0.30),
    ("S15_L1c", "S15_L1", "The shorter ladder is where I'd worry.", 0.40),

    ("S15_L2a", "S15_L2", "At four thousand ninety-six powers,", 0.16),
    ("S15_L2b", "S15_L2", "watch the strips fill it up.", 0.32),
    ("S15_L2c", "S15_L2", "At the top we have sixty-nine rungs to spare.", 0.45),

    ("S15_L3a", "S15_L3", "One picture cannot guarantee they'll always fit.", 0.30),
    ("S15_L3b", "S15_L3", "The proof bounds how fast each strip grows", 0.18),
    ("S15_L3c", "S15_L3",
     "and allows for the extra rungs we might need when we round.", 0.50),

    ("S15_L4a", "S15_L4", "From four thousand ninety-six on,", 0.16),
    # PAUSE 2 s in the ON SCREEN column of S15 L4.
    ("S15_L4b", "S15_L4", "even those upper bounds fit.", 2.00),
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
