#!/usr/bin/env python3
"""Narration source for the S08 preview: "The tray".

The four S08 rows of research/beautiful/EXPLAINER_SCRIPT.md (recording
revision 2026-12-20) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits them
only at natural clause boundaries so the animation can use the measured
duration of each clause; the integrity checks at the bottom assert that the
segments reconstruct the spoken rows exactly.
"""

from __future__ import annotations

# Exact spoken rows of the revised S08 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S08_L1": (
        "What if a number simply won't fit into a tile? Look at the column "
        "starting at one. Which odd primes would we have to balance here? "
        "None. Only the torque matters."
    ),
    "S08_L2": (
        "That makes column one a tray. Anything that doesn't fit into a tile "
        "can be set down here, one exponent per cell. We'll call those "
        "leftovers crumbs."
    ),
    "S08_L3": (
        "In our example there is exactly one crumb: fourteen, on the cell one, "
        "at the pivot. That's one to the fourteenth, the same trick as one to "
        "the fifth at the start. The other four cells of the tray take a tile "
        "of four."
    ),
    "S08_L4": (
        "With several crumbs, put the heaviest closest to the pivot and "
        "alternate sides. That keeps their combined push small."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S08_L1a", "S08_L1", "What if a number simply won't fit into a tile?", 0.30),
    ("S08_L1b", "S08_L1", "Look at the column starting at one.", 0.28),
    ("S08_L1c", "S08_L1", "Which odd primes would we have to balance here?", 0.18),
    ("S08_L1d", "S08_L1", "None.", 0.28),
    ("S08_L1e", "S08_L1", "Only the torque matters.", 0.45),

    ("S08_L2a", "S08_L2", "That makes column one a tray.", 0.30),
    ("S08_L2b", "S08_L2",
     "Anything that doesn't fit into a tile can be set down here,", 0.18),
    ("S08_L2c", "S08_L2", "one exponent per cell.", 0.30),
    ("S08_L2d", "S08_L2", "We'll call those leftovers crumbs.", 0.50),

    ("S08_L3a", "S08_L3", "In our example there is exactly one crumb:", 0.18),
    ("S08_L3b", "S08_L3", "fourteen, on the cell one, at the pivot.", 0.32),
    ("S08_L3c", "S08_L3", "That's one to the fourteenth,", 0.18),
    ("S08_L3d", "S08_L3",
     "the same trick as one to the fifth at the start.", 0.32),
    ("S08_L3e", "S08_L3",
     "The other four cells of the tray take a tile of four.", 0.55),

    ("S08_L4a", "S08_L4",
     "With several crumbs, put the heaviest closest to the pivot", 0.16),
    ("S08_L4b", "S08_L4", "and alternate sides.", 0.32),
    ("S08_L4c", "S08_L4", "That keeps their combined push small.", 0.60),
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
