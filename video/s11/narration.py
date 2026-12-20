#!/usr/bin/env python3
"""Narration source for the S11 preview: "One slide makes all the triples".

The six S11 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept verbatim in
``LINES``.  ``SEGMENTS`` splits each row only at natural clause boundaries so
the animation can use the measured duration of each clause; the integrity
checks at the bottom assert that the segments reconstruct every spoken row
exactly (word-consistency assertion).
"""

from __future__ import annotations

# Exact spoken rows of the revised S11 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S11_L1": (
        "Six triples. Could we build the first one and let the ladders do the rest?"
    ),
    "S11_L2": (
        "Here's the idea: two steps of two make a step of four. Take x on the "
        "odd ladder, and y, also on the odd ladder, a fixed distance above it. "
        "Their sum, w, is even. Now move x up by two and y up by two. Their sum "
        "moves up by four. That's exactly one step on the even ladder."
    ),
    "S11_L3": (
        "So three strips slide up the two ladders together: twenty-five plus "
        "thirty-seven is sixty-two; twenty-seven plus thirty-nine is sixty-six; "
        "and so on, up to thirty-five plus forty-seven is eighty-two. Every "
        "step produces a new triple."
    ),
    "S11_L4": (
        "The gap between x and y is twelve here: just enough that the y strip "
        "starts above the x strip, and a multiple of four, so that w lands on "
        "the even ladder."
    ),
    "S11_L5": (
        "Now the torque. Write each triple with x at the bottom on the left, w "
        "in the middle on the right, y on top on the left. The torque is minus "
        "w plus two y, and since w is x plus y, that's y minus x. The gap. "
        "Twelve, for every single triple."
    ),
    "S11_L6": (
        "Six tiles, all with exactly the same torque. That is going to be very "
        "useful: they're like banknotes of the same value."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S11_L1a", "S11_L1", "Six triples.", 0.35),
    ("S11_L1b", "S11_L1", "Could we build the first one", 0.15),
    ("S11_L1c", "S11_L1", "and let the ladders do the rest?", 4.00),

    ("S11_L2a", "S11_L2",
     "Here's the idea: two steps of two make a step of four.", 0.30),
    ("S11_L2b", "S11_L2", "Take x on the odd ladder,", 0.20),
    ("S11_L2c", "S11_L2",
     "and y, also on the odd ladder, a fixed distance above it.", 0.30),
    ("S11_L2d", "S11_L2", "Their sum, w, is even.", 0.30),
    ("S11_L2e", "S11_L2", "Now move x up by two and y up by two.", 0.20),
    ("S11_L2f", "S11_L2", "Their sum moves up by four.", 0.20),
    ("S11_L2g", "S11_L2", "That's exactly one step on the even ladder.", 0.45),

    ("S11_L3a", "S11_L3",
     "So three strips slide up the two ladders together:", 0.25),
    ("S11_L3b", "S11_L3", "twenty-five plus thirty-seven is sixty-two;", 0.30),
    ("S11_L3c", "S11_L3", "twenty-seven plus thirty-nine is sixty-six;", 0.30),
    ("S11_L3d", "S11_L3",
     "and so on, up to thirty-five plus forty-seven is eighty-two.", 0.30),
    ("S11_L3e", "S11_L3", "Every step produces a new triple.", 0.45),

    ("S11_L4a", "S11_L4", "The gap between x and y is twelve here:", 0.20),
    ("S11_L4b", "S11_L4",
     "just enough that the y strip starts above the x strip,", 0.20),
    ("S11_L4c", "S11_L4",
     "and a multiple of four, so that w lands on the even ladder.", 0.45),

    ("S11_L5a", "S11_L5", "Now the torque.", 0.25),
    ("S11_L5b", "S11_L5",
     "Write each triple with x at the bottom on the left, w in the middle on "
     "the right, y on top on the left.", 0.30),
    ("S11_L5c", "S11_L5", "The torque is minus w plus two y,", 0.20),
    ("S11_L5d", "S11_L5", "and since w is x plus y, that's y minus x.", 0.25),
    ("S11_L5e", "S11_L5", "The gap.", 0.20),
    ("S11_L5f", "S11_L5", "Twelve, for every single triple.", 0.45),

    ("S11_L6a", "S11_L6", "Six tiles, all with exactly the same torque.", 0.30),
    ("S11_L6b", "S11_L6", "That is going to be very useful:", 0.20),
    ("S11_L6c", "S11_L6", "they're like banknotes of the same value.", 0.60),
]

LEAD_IN_S = 0.60

# ---- integrity checks (word consistency) ------------------------------------
for _line, _expected in LINES.items():
    _pieces = [text for _, seg_line, text, _ in SEGMENTS if seg_line == _line]
    _got = " ".join(_pieces)
    if _got != _expected:
        raise AssertionError(
            "Narration drift in %s:\n  expected: %s\n  got:      %s"
            % (_line, _expected, _got)
        )
if [sid for sid, _, _, _ in SEGMENTS] != [sid for sid, _, _, _ in SEGMENTS]:
    raise AssertionError("duplicate segment id")
if len({sid for sid, _, _, _ in SEGMENTS}) != len(SEGMENTS):
    raise AssertionError("duplicate segment id")

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
