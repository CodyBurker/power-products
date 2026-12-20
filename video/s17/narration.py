#!/usr/bin/env python3
"""Narration source for the S17 preview: "Notes and change".

The four S17 rows of research/beautiful/EXPLAINER_SCRIPT.md (revised 22-scene
script, commit 368b4266) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits
them only at natural clause boundaries so the animation can use the measured
duration of each clause; the integrity checks at the bottom assert that the
segments reconstruct the spoken rows exactly (including the 3 s pause after
line L3).
"""

from __future__ import annotations

# Exact spoken rows of the revised S17 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S17_L1": (
        "How finely can we adjust that push? Let's try a smaller board first. "
        "With twenty-two powers, we have thirty-four left to cancel."
    ),
    "S17_L2": (
        "Remember the banknotes. At n equals twenty-two, every triple has "
        "torque eight. Flipping one from plus to minus moves the total by "
        "sixteen. So flip as many as gets us closest to zero. Thirty-four: "
        "two notes. Thirty-four minus thirty-two leaves two."
    ),
    "S17_L3": (
        "Two is smaller than any of our coins. Are we stuck? Spend eight in "
        "one direction and six in the other. Two minus eight plus six. Zero."
    ),
    "S17_L4": (
        "This works for any even amount, given enough coins. Use tens until "
        "you're down to a single digit. Four, for instance, is ten minus six."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S17_L1a", "S17_L1", "How finely can we adjust that push?", 0.26),
    ("S17_L1b", "S17_L1", "Let's try a smaller board first.", 0.24),
    ("S17_L1c", "S17_L1",
     "With twenty-two powers, we have thirty-four left to cancel.", 0.44),

    ("S17_L2a", "S17_L2", "Remember the banknotes.", 0.24),
    ("S17_L2b", "S17_L2",
     "At n equals twenty-two, every triple has torque eight.", 0.20),
    ("S17_L2c", "S17_L2",
     "Flipping one from plus to minus moves the total by sixteen.", 0.22),
    ("S17_L2d", "S17_L2",
     "So flip as many as gets us closest to zero.", 0.24),
    ("S17_L2e", "S17_L2", "Thirty-four: two notes.", 0.18),
    ("S17_L2f", "S17_L2", "Thirty-four minus thirty-two leaves two.", 0.44),

    ("S17_L3a", "S17_L3", "Two is smaller than any of our coins.", 0.22),
    ("S17_L3b", "S17_L3", "Are we stuck?", 0.30),
    ("S17_L3c", "S17_L3",
     "Spend eight in one direction and six in the other.", 0.22),
    ("S17_L3d", "S17_L3", "Two minus eight plus six.", 0.20),
    ("S17_L3e", "S17_L3", "Zero.", 3.00),   # script: PAUSE 3 s

    ("S17_L4a", "S17_L4",
     "This works for any even amount, given enough coins.", 0.22),
    ("S17_L4b", "S17_L4",
     "Use tens until you're down to a single digit.", 0.22),
    ("S17_L4c", "S17_L4",
     "Four, for instance, is ten minus six.", 0.72),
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
