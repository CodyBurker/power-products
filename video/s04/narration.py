#!/usr/bin/env python3
"""Narration source for the S04 preview: "Where did 7 go?".

The wording is copied verbatim from research/beautiful/EXPLAINER_SCRIPT.md
(scene S04).  Splitting at natural clause boundaries lets the animation use the
*measured* duration of each clause instead of estimated timestamps.  The
assertion at the bottom guarantees no words were dropped or reordered.  The
5 s thinking pause after L4 is a real silence in the assembled narration.
"""

from __future__ import annotations

# Exact spoken rows from EXPLAINER_SCRIPT.md, scene S04.
LINES = {
    "S04_L1": (
        "Let's lay out all twenty-two numbers in a way that shows their primes. "
        "Every number is an odd number times some power of two. Put the numbers "
        "with the same odd part in a column: one, two, four, eight, sixteen. "
        "Three, six, twelve. Five, ten, twenty. Seven, fourteen. Nine, eighteen. "
        "And so on, up to twenty-one, all by itself."
    ),
    "S04_L2": (
        "Look at column five. In our solution, five, ten and twenty are all bases. "
        "Each of them contains exactly one five. Five to the ninth and twenty to "
        "the thirteenth are on the right; ten to the twenty-second is on the left. "
        "So the fives balance precisely because nine plus thirteen equals twenty-two."
    ),
    "S04_L3": (
        "Now try to do the same with seven. Its column is only seven and fourteen; "
        "twenty-eight is too big. To cancel the sevens inside this column, seven "
        "and fourteen would need the same exponent, on opposite sides. But we "
        "can't use a number twice."
    ),
    "S04_L4": (
        "Think about it for a moment: how many cells does a column need before it "
        "can balance itself?"
    ),
    "S04_L5": (
        "One cell is hopeless. Two cells force a repeated exponent. Three cells are "
        "enough: a plus b equals c, two exponents on one side and their sum on the other."
    ),
    "S04_L6": (
        "So here is the plan. A column with at least three cells keeps all of its "
        "cells as bases. Every other number becomes an exponent. Seven doesn't "
        "vanish. It moves into the pool of exponents, and there it is: three to the seventh."
    ),
    "S04_L7": (
        "This is a choice, not a necessity. Sevens could cancel in other ways; "
        "twenty-one contains a seven, too. But the choice buys something enormous. "
        "If the exponents in every column cancel, then every odd prime cancels, all "
        "at once, whatever it is. Because every base in a column carries the same odd part."
    ),
}

# (id, line, text, silence after in seconds).  L4 carries the script's exact
# PAUSE 5 s.
SEGMENTS = [
    ("S04_L1a", "S04_L1", "Let's lay out all twenty-two numbers in a way that shows their primes.", 0.45),
    ("S04_L1b", "S04_L1", "Every number is an odd number times some power of two.", 0.45),
    ("S04_L1c", "S04_L1", "Put the numbers with the same odd part in a column:", 0.35),
    ("S04_L1d", "S04_L1", "one, two, four, eight, sixteen.", 0.38),
    ("S04_L1e", "S04_L1", "Three, six, twelve.", 0.38),
    ("S04_L1f", "S04_L1", "Five, ten, twenty.", 0.25),
    ("S04_L1g", "S04_L1", "Seven, fourteen.", 0.25),
    ("S04_L1h", "S04_L1", "Nine, eighteen.", 0.25),
    ("S04_L1i", "S04_L1", "And so on, up to twenty-one, all by itself.", 0.55),

    ("S04_L2a", "S04_L2", "Look at column five.", 0.35),
    ("S04_L2b", "S04_L2", "In our solution, five, ten and twenty are all bases.", 0.35),
    ("S04_L2c", "S04_L2", "Each of them contains exactly one five.", 0.35),
    ("S04_L2d", "S04_L2", "Five to the ninth and twenty to the thirteenth are on the right;", 0.25),
    ("S04_L2e", "S04_L2", "ten to the twenty-second is on the left.", 0.35),
    ("S04_L2f", "S04_L2", "So the fives balance precisely because nine plus thirteen equals twenty-two.", 0.55),

    ("S04_L3a", "S04_L3", "Now try to do the same with seven.", 0.35),
    ("S04_L3b", "S04_L3", "Its column is only seven and fourteen; twenty-eight is too big.", 0.35),
    ("S04_L3c", "S04_L3", "To cancel the sevens inside this column, seven and fourteen would need the same exponent, on opposite sides.", 0.35),
    ("S04_L3d", "S04_L3", "But we can't use a number twice.", 0.45),

    ("S04_L4a", "S04_L4", "Think about it for a moment: how many cells does a column need before it can balance itself?", 5.00),

    ("S04_L5a", "S04_L5", "One cell is hopeless.", 0.35),
    ("S04_L5b", "S04_L5", "Two cells force a repeated exponent.", 0.35),
    ("S04_L5c", "S04_L5", "Three cells are enough: a plus b equals c, two exponents on one side and their sum on the other.", 0.55),

    ("S04_L6a", "S04_L6", "So here is the plan.", 0.40),
    ("S04_L6b", "S04_L6", "A column with at least three cells keeps all of its cells as bases.", 0.40),
    ("S04_L6c", "S04_L6", "Every other number becomes an exponent.", 0.45),
    ("S04_L6d", "S04_L6", "Seven doesn't vanish.", 0.35),
    ("S04_L6e", "S04_L6", "It moves into the pool of exponents, and there it is: three to the seventh.", 0.55),

    ("S04_L7a", "S04_L7", "This is a choice, not a necessity.", 0.35),
    ("S04_L7b", "S04_L7", "Sevens could cancel in other ways; twenty-one contains a seven, too.", 0.40),
    ("S04_L7c", "S04_L7", "But the choice buys something enormous.", 0.35),
    ("S04_L7d", "S04_L7", "If the exponents in every column cancel, then every odd prime cancels, all at once, whatever it is.", 0.35),
    ("S04_L7e", "S04_L7", "Because every base in a column carries the same odd part.", 0.85),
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
