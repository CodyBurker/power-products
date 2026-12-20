#!/usr/bin/env python3
"""Narration source for the S20 preview: "Every n".

The four S20 spoken rows of research/beautiful/EXPLAINER_SCRIPT.md (revised
22-scene script) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits them only
at natural clause boundaries so the animation can read the measured duration of
each clause; the integrity checks at the bottom assert that the segments
reconstruct every spoken row exactly.  The script's PAUSE 2 s after "That
closes the gap." is preserved exactly as the gap after the last L3 segment.
"""

from __future__ import annotations

# Exact spoken rows of the revised S20 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S20_L1": "So where does that leave the original puzzle?",
    "S20_L2": (
        "From four thousand ninety-six on, one argument covers infinitely many "
        "boards. It proves there's room, every number gets used once, and the "
        "final balance is exact."
    ),
    "S20_L3": (
        "Below that line, we have a separate solution for every size from three "
        "through four thousand ninety-five. Lean checks each one. That closes "
        "the gap."
    ),
    "S20_L4": (
        "And our board of eleven? The rule already works there. Four thousand "
        "ninety-six is where the guarantee kicks in. Smaller boards can work "
        "beautifully too."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S20_L1", "S20_L1", "So where does that leave the original puzzle?", 0.50),

    ("S20_L2a", "S20_L2", "From four thousand ninety-six on,", 0.16),
    ("S20_L2b", "S20_L2", "one argument covers infinitely many boards.", 0.28),
    ("S20_L2c1", "S20_L2", "It proves there's room,", 0.12),
    ("S20_L2c2", "S20_L2", "every number gets used once,", 0.12),
    ("S20_L2c3", "S20_L2", "and the final balance is exact.", 0.55),

    ("S20_L3a", "S20_L3", "Below that line,", 0.16),
    ("S20_L3b", "S20_L3",
     "we have a separate solution for every size from three through four thousand ninety-five.",
     0.32),
    ("S20_L3c", "S20_L3", "Lean checks each one.", 0.30),
    # Script: PAUSE 2 s after the two segments join.
    ("S20_L3d", "S20_L3", "That closes the gap.", 2.00),

    ("S20_L4a", "S20_L4", "And our board of eleven?", 0.22),
    ("S20_L4b", "S20_L4", "The rule already works there.", 0.28),
    ("S20_L4c", "S20_L4",
     "Four thousand ninety-six is where the guarantee kicks in.", 0.28),
    ("S20_L4d", "S20_L4", "Smaller boards can work beautifully too.", 0.60),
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
