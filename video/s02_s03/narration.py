#!/usr/bin/env python3
"""Narration source for the integrated S02–S03 preview.

The wording is copied verbatim from research/beautiful/EXPLAINER_SCRIPT.md
(scenes S02 and S03).  Splitting at natural clause boundaries lets the
animation use the *measured* duration of each clause instead of estimated
timestamps.  The assertion at the bottom of this module guarantees no words
were dropped or reordered.  The 3 s pause in S02 and the 4 s pause in S03 are
real silences in the assembled narration.
"""

from __future__ import annotations

# Exact spoken rows from EXPLAINER_SCRIPT.md, scenes S02 and S03.
LINES = {
    "S02_L1": "Here is a solution for n equals eleven, using the numbers one to twenty-two.",
    "S02_L2": "Let's check the first rule: every number appears exactly once.",
    "S02_L3": (
        "Now the second rule. Are these two products really equal? Each side is a "
        "number with sixty-six digits. You could multiply them out."
    ),
    "S02_L4": (
        "Matching sixty-six digits settles the question. But it leaves us with a "
        "much better one. How would you find an equation like this yourself?"
    ),
    "S03_L1": (
        "Let's take both sides apart. Every positive integer has a unique prime "
        "factorization. If the products agree, we should find exactly as many "
        "copies of each prime on either side."
    ),
    "S03_L2": (
        "Threes first. On the left, three to the seventh gives seven threes. "
        "Twelve contains one three, so twelve to the eleventh gives eleven more: "
        "eighteen. On the right, six to the eighteenth: eighteen threes."
    ),
    "S03_L3": (
        "Fives. On the left, ten to the twenty-second: twenty-two fives. On the "
        "right, five to the ninth and twenty to the thirteenth: nine plus thirteen, "
        "twenty-two."
    ),
    "S03_L4": (
        "And twos. Twos are everywhere, so I'll just tell you the total: one hundred "
        "thirty-seven on each side. We'll come back to the twos, because they are "
        "where the real difficulty lives."
    ),
    "S03_L5": "And that's it. No other prime appears anywhere.",
    "S03_L6": (
        "But wait. Seven is one of our numbers. So are eleven, thirteen, seventeen "
        "and nineteen. Where did seven go?"
    ),
}

# (id, line, text, silence after in seconds).  Gaps are tuned for a calm,
# 3Blue1Brown-like cadence.  S02_L3d has the script's PAUSE 3 s; S03_L6d has the
# script's PAUSE 4 s (plus a short fade-out breath at the very end).
SEGMENTS = [
    ("S02_L1a", "S02_L1", "Here is a solution for n equals eleven,", 0.25),
    ("S02_L1b", "S02_L1", "using the numbers one to twenty-two.", 1.35),

    ("S02_L2a", "S02_L2", "Let's check the first rule: every number appears exactly once.", 0.65),

    ("S02_L3a", "S02_L3", "Now the second rule.", 0.30),
    ("S02_L3b", "S02_L3", "Are these two products really equal?", 0.35),
    ("S02_L3c", "S02_L3", "Each side is a number with sixty-six digits.", 0.30),
    ("S02_L3d", "S02_L3", "You could multiply them out.", 3.00),

    ("S02_L4a", "S02_L4", "Matching sixty-six digits settles the question.", 0.30),
    ("S02_L4b", "S02_L4", "But it leaves us with a much better one.", 0.32),
    ("S02_L4c", "S02_L4", "How would you find an equation like this yourself?", 1.80),

    ("S03_L1a", "S03_L1", "Let's take both sides apart.", 0.35),
    ("S03_L1b", "S03_L1", "Every positive integer has a unique prime factorization.", 0.35),
    ("S03_L1c", "S03_L1", "If the products agree, we should find exactly as many "
                              "copies of each prime on either side.", 0.55),

    ("S03_L2a", "S03_L2", "Threes first.", 0.35),
    ("S03_L2b", "S03_L2", "On the left, three to the seventh gives seven threes.", 0.30),
    ("S03_L2c", "S03_L2", "Twelve contains one three, so twelve to the eleventh gives eleven "
                            "more: eighteen.", 0.35),
    ("S03_L2d", "S03_L2", "On the right, six to the eighteenth: eighteen threes.", 0.95),

    ("S03_L3a", "S03_L3", "Fives.", 0.45),
    ("S03_L3b", "S03_L3", "On the left, ten to the twenty-second: twenty-two fives.", 0.30),
    ("S03_L3c", "S03_L3", "On the right, five to the ninth and twenty to the thirteenth: "
                            "nine plus thirteen, twenty-two.", 0.95),

    ("S03_L4a", "S03_L4", "And twos.", 0.25),
    ("S03_L4b", "S03_L4", "Twos are everywhere, so I'll just tell you the total: one hundred "
                            "thirty-seven on each side.", 0.40),
    ("S03_L4c", "S03_L4", "We'll come back to the twos, because they are where the real "
                            "difficulty lives.", 0.60),

    ("S03_L5a", "S03_L5", "And that's it.", 0.35),
    ("S03_L5b", "S03_L5", "No other prime appears anywhere.", 0.60),

    ("S03_L6a", "S03_L6", "But wait.", 0.30),
    ("S03_L6b", "S03_L6", "Seven is one of our numbers.", 0.25),
    ("S03_L6c", "S03_L6", "So are eleven, thirteen, seventeen and nineteen.", 0.35),
    ("S03_L6d", "S03_L6", "Where did seven go?", 4.40),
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
