#!/usr/bin/env python3
"""Narration source for S01, split into speakable prosodic segments.

The wording is copied verbatim from research/beautiful/EXPLAINER_SCRIPT.md
(scene S01). Splitting at natural clause boundaries lets the animation use the
*measured* duration of each clause instead of estimated timestamps.  The
assertion at the bottom of this module guarantees no words were dropped or
reordered.
"""

from __future__ import annotations

# Exact spoken rows from EXPLAINER_SCRIPT.md, scene S01.
LINES = {
    "L1": (
        "Here is a puzzle. Take the numbers one, two, three, four, five, six. "
        "Use each of them exactly once to write three powers, a base and an "
        "exponent, like four cubed. Then split the three powers into two groups "
        "so that the two products are equal."
    ),
    "L2": "Pause the video and give it a try.",
    "L3": (
        "Here is one answer. Four cubed on the left. Two to the sixth, times "
        "one to the fifth, on the right. Four cubed is sixty-four. Two to the "
        "sixth is sixty-four. And one to the fifth is just one, which turns out "
        "to be a lovely way to get rid of a number you don't need."
    ),
    "L4": (
        "Now do it with the numbers one to eight, as four powers. Then one to "
        "ten, as five powers. In general: n powers from the numbers one to two n."
    ),
    "L5": (
        "Erich Friedman asked in December two thousand whether this can always "
        "be done, for every n from three on. This video is about a proof that "
        "the answer is yes. Every n. And it is a proof that a computer has "
        "checked, step by step, all the way down to the axioms."
    ),
}

# (id, line, text, silence after in seconds).  Gaps are tuned for a calm,
# 3Blue1Brown-like cadence; the 6 s pause after L2 is the script's PAUSE 6 s.
SEGMENTS = [
    ("L1_1", "L1", "Here is a puzzle.", 0.35),
    ("L1_2", "L1", "Take the numbers one, two, three, four, five, six.", 0.30),
    ("L1_3a", "L1", "Use each of them exactly once to write three powers,", 0.24),
    ("L1_3b", "L1", "a base and an exponent,", 0.18),
    ("L1_3c", "L1", "like four cubed.", 0.36),
    ("L1_4a", "L1", "Then split the three powers into two groups", 0.22),
    ("L1_4b", "L1", "so that the two products are equal.", 0.65),

    ("L2_1", "L2", "Pause the video and give it a try.", 6.00),

    ("L3_1", "L3", "Here is one answer.", 0.34),
    ("L3_2", "L3", "Four cubed on the left.", 0.30),
    ("L3_3a", "L3", "Two to the sixth,", 0.16),
    ("L3_3b", "L3", "times one to the fifth, on the right.", 0.50),
    ("L3_4", "L3", "Four cubed is sixty-four.", 0.38),
    ("L3_5", "L3", "Two to the sixth is sixty-four.", 0.38),
    ("L3_6", "L3", "And one to the fifth is just one,", 0.18),
    ("L3_7", "L3", "which turns out to be a lovely way to get rid of a number you don't need.", 0.82),

    ("L4_1", "L4", "Now do it with the numbers one to eight, as four powers.", 0.44),
    ("L4_2", "L4", "Then one to ten, as five powers.", 0.44),
    ("L4_3a", "L4", "In general:", 0.22),
    ("L4_3b", "L4", "n powers from the numbers one to two n.", 0.85),

    ("L5_1a", "L5", "Erich Friedman asked in December two thousand", 0.18),
    ("L5_1b", "L5", "whether this can always be done, for every n from three on.", 0.52),
    ("L5_2", "L5", "This video is about a proof that the answer is yes.", 0.42),
    ("L5_3", "L5", "Every n.", 0.52),
    ("L5_4a", "L5", "And it is a proof that a computer has checked,", 0.16),
    ("L5_4b", "L5", "step by step, all the way down to the axioms.", 2.80),
]

LEAD_IN_S = 0.60

# ---- integrity check: spoken segments reproduce the approved script exactly ----
for line, expected in LINES.items():
    pieces = [text for _, seg_line, text, _ in SEGMENTS if seg_line == line]
    got = " ".join(pieces)
    if got != expected:
        raise AssertionError(
            "Narration drift in %s:\n  expected: %s\n  got:      %s" % (line, expected, got)
        )

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
