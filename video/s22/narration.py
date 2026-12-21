#!/usr/bin/env python3
"""Narration source for the S22 preview: "What feels inevitable, and what is still a list".

The four S22 rows of research/beautiful/EXPLAINER_SCRIPT.md (recording
revision 2026-12-20) are kept verbatim in ``LINES``.  ``SEGMENTS`` splits them
only at natural clause boundaries so the animation can use the measured
duration of each clause; the integrity checks at the bottom assert that the
segments reconstruct the spoken rows exactly.

The script marks a 3 s pause after L3 and a 4 s pause after L4.  Those silences
are encoded as the gap_after values of the final segment of each line and are
checked exactly by qa_check.py.
"""

from __future__ import annotations

# Exact spoken rows of the revised S22 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S22_L1": (
        "Think back to those sixty-six digits. We barely needed to look at them. "
        "We counted threes and fives, turned the twos into a lever, and found a "
        "way to move its weights without changing the balance."
    ),
    "S22_L2": (
        "There's one part I'd still love to simplify. Why should a puzzle this "
        "easy to state need thousands of individual solutions before one recipe "
        "takes over?"
    ),
    "S22_L3": "Could one idea cover both?",
    "S22_L4": "Meanwhile, there's our seven. Right where we left it.",
}

# Scripted pauses (EXPLAINER_SCRIPT.md S22 ON SCREEN column).
PAUSE_L3_S = 3.0
PAUSE_L4_S = 4.0

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S22_L1a", "S22_L1", "Think back to those sixty-six digits.", 0.22),
    ("S22_L1b", "S22_L1", "We barely needed to look at them.", 0.22),
    ("S22_L1c", "S22_L1", "We counted threes and fives,", 0.15),
    ("S22_L1d1", "S22_L1", "turned the twos into a lever,", 0.16),
    ("S22_L1d2", "S22_L1", "and found a way to move its weights", 0.15),
    ("S22_L1e", "S22_L1", "without changing the balance.", 0.35),

    ("S22_L2a", "S22_L2", "There's one part I'd still love to simplify.", 0.20),
    ("S22_L2b1", "S22_L2", "Why should a puzzle this easy to state", 0.12),
    ("S22_L2b2", "S22_L2", "need thousands of individual solutions", 0.12),
    ("S22_L2b3", "S22_L2", "before one recipe takes over?", 0.30),

    ("S22_L3a", "S22_L3", "Could one idea cover both?", PAUSE_L3_S),

    ("S22_L4a", "S22_L4", "Meanwhile, there's our seven.", 0.22),
    ("S22_L4b", "S22_L4", "Right where we left it.", PAUSE_L4_S),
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
