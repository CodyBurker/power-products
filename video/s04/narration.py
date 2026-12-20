#!/usr/bin/env python3
"""Narration source for the S04 preview: "Where did 7 go?".

The wording is copied verbatim from the revised research/beautiful/EXPLAINER_SCRIPT.md
(scene S04, 2026-12-20 recording revision).  Splitting at natural clause
boundaries lets the animation use the *measured* duration of each clause
instead of estimated timestamps.  The assertion at the bottom guarantees no
words were dropped or reordered.  The 5 s thinking pause after L4 is a real
silence in the assembled narration.
"""

from __future__ import annotations

# Exact spoken rows from EXPLAINER_SCRIPT.md, scene S04 (revised 2026-12-20).
LINES = {
    "S04_L1": (
        "Let's start with the fives we just counted. Five, ten, twenty. "
        "Each time we double, we pick up another two, but we still have "
        "exactly one five. What if we put those three numbers in a column? "
        "Try the same thing starting at three. Then at every odd number. "
        "Every number lands somewhere, because we can always divide out its "
        "twos until we reach something odd."
    ),
    "S04_L2": (
        "Bring back just the powers that gave us those fives. Remember where "
        "the nine and thirteen came from? Those were the exponents on five "
        "and twenty. Between them, they give us twenty-two fives. So if we "
        "covered up the exponent on ten, you could tell me what it had to be. "
        "Twenty-two. Now we can run that reasoning backwards. Find two "
        "numbers and their sum, and we can balance the odd part of a "
        "three-cell column."
    ),
    "S04_L3": (
        "Try that with seven. We have seven, fourteen… and we've run out of "
        "room. Twenty-eight is too big. To balance the sevens inside this "
        "column alone, we'd have to use the same exponent twice."
    ),
    "S04_L4": (
        "How many cells do we need to balance an odd factor within one column?"
    ),
    "S04_L5": (
        "One cell gives us nothing to pair it with. Two force a repeat. At "
        "three, we can use our addition trick."
    ),
    "S04_L6": (
        "Let's try keeping the tall columns as bases and using everything "
        "else as exponents. There's our missing seven. It went upstairs, "
        "onto the three. Three to the seventh gives us seven copies of "
        "three, without a single factor of seven."
    ),
    "S04_L7": (
        "We could have tried balancing sevens across columns. Twenty-one "
        "contains a seven too. But look at what we gain this way. Every base "
        "in a column carries the same odd part. Match the exponent sums, and "
        "that entire odd part cancels, however many primes are hiding inside "
        "it. All that's left to worry about is the twos."
    ),
}

# (id, line, text, silence after in seconds).  L4 carries the script's exact
# PAUSE 5 s.
SEGMENTS = [
    ("S04_L1a", "S04_L1", "Let's start with the fives we just counted.", 0.35),
    ("S04_L1b", "S04_L1", "Five, ten, twenty.", 0.35),
    ("S04_L1c", "S04_L1", "Each time we double, we pick up another two, but we still have exactly one five.", 0.35),
    ("S04_L1d", "S04_L1", "What if we put those three numbers in a column?", 0.35),
    ("S04_L1e", "S04_L1", "Try the same thing starting at three.", 0.30),
    ("S04_L1f", "S04_L1", "Then at every odd number.", 0.35),
    ("S04_L1g", "S04_L1", "Every number lands somewhere, because we can always divide out its twos until we reach something odd.", 0.55),

    ("S04_L2a", "S04_L2", "Bring back just the powers that gave us those fives.", 0.35),
    ("S04_L2b", "S04_L2", "Remember where the nine and thirteen came from?", 0.35),
    ("S04_L2c", "S04_L2", "Those were the exponents on five and twenty.", 0.35),
    ("S04_L2d", "S04_L2", "Between them, they give us twenty-two fives.", 0.35),
    ("S04_L2e", "S04_L2", "So if we covered up the exponent on ten, you could tell me what it had to be.", 0.30),
    ("S04_L2f", "S04_L2", "Twenty-two.", 0.45),
    ("S04_L2g", "S04_L2", "Now we can run that reasoning backwards.", 0.35),
    ("S04_L2h", "S04_L2", "Find two numbers and their sum, and we can balance the odd part of a three-cell column.", 0.55),

    ("S04_L3a", "S04_L3", "Try that with seven.", 0.35),
    ("S04_L3b", "S04_L3", "We have seven, fourteen… and we've run out of room.", 0.35),
    ("S04_L3c", "S04_L3", "Twenty-eight is too big.", 0.35),
    ("S04_L3d", "S04_L3", "To balance the sevens inside this column alone, we'd have to use the same exponent twice.", 0.45),

    ("S04_L4a", "S04_L4", "How many cells do we need to balance an odd factor within one column?", 5.00),

    ("S04_L5a", "S04_L5", "One cell gives us nothing to pair it with.", 0.35),
    ("S04_L5b", "S04_L5", "Two force a repeat.", 0.35),
    ("S04_L5c", "S04_L5", "At three, we can use our addition trick.", 0.55),

    ("S04_L6a", "S04_L6", "Let's try keeping the tall columns as bases and using everything else as exponents.", 0.40),
    ("S04_L6b", "S04_L6", "There's our missing seven.", 0.35),
    ("S04_L6c", "S04_L6", "It went upstairs, onto the three.", 0.35),
    ("S04_L6d", "S04_L6", "Three to the seventh gives us seven copies of three, without a single factor of seven.", 0.55),

    ("S04_L7a", "S04_L7", "We could have tried balancing sevens across columns.", 0.35),
    ("S04_L7b", "S04_L7", "Twenty-one contains a seven too.", 0.35),
    ("S04_L7c", "S04_L7", "But look at what we gain this way.", 0.35),
    ("S04_L7d", "S04_L7", "Every base in a column carries the same odd part.", 0.35),
    ("S04_L7e", "S04_L7", "Match the exponent sums, and that entire odd part cancels, however many primes are hiding inside it.", 0.35),
    ("S04_L7f", "S04_L7", "All that's left to worry about is the twos.", 0.85),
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
