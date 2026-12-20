#!/usr/bin/env python3
"""Narration source for the S12 preview: "Fives and sixes".

The six S12 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept verbatim
in ``LINES``.  ``SEGMENTS`` splits them only at natural clause boundaries so the
animation can use the measured duration of each clause; the integrity checks
at the bottom assert that the segments reconstruct the spoken rows exactly
(word for word, character for character).
"""

from __future__ import annotations

# Exact spoken rows of the revised S12 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S12_L1": (
        "Can the same trick build a five, three numbers on one side and two on "
        "the other? As everything slides, each odd number moves up by two and "
        "each even one by four. How can three moves equal two?"
    ),
    "S12_L2": (
        "Three steps of two on the left, against a step of two and a step of "
        "four on the right. Six equals six, so if it balances once, it "
        "balances all the way up."
    ),
    "S12_L3": (
        "At n equals forty-eight there is just one five: forty-nine plus "
        "fifty-one plus fifty-three equals sixty-seven plus eighty-six."
    ),
    "S12_L4": (
        "And a six: a step of four against two steps of two. Fifty-four minus "
        "fifty equals sixty-five minus sixty-three, plus sixty-one minus "
        "fifty-nine."
    ),
    "S12_L5": (
        "Like the triples, the fives and sixes come in families that slide, so "
        "their torques change in a perfectly regular way: all sixes have the "
        "same torque, and the fives' torques go down by two at each step."
    ),
    "S12_L6": (
        "We've made a few very particular choices here. We'll come back to why "
        "there's room for all these strips."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S12_L1a", "S12_L1",
     "Can the same trick build a five, three numbers on one side and two on the other?",
     0.25),
    ("S12_L1b", "S12_L1",
     "As everything slides, each odd number moves up by two and each even one by four.",
     0.25),
    ("S12_L1c", "S12_L1", "How can three moves equal two?", 5.00),

    ("S12_L2a", "S12_L2",
     "Three steps of two on the left, against a step of two and a step of four on the right.",
     0.25),
    ("S12_L2b", "S12_L2",
     "Six equals six, so if it balances once, it balances all the way up.",
     0.40),

    ("S12_L3a", "S12_L3",
     "At n equals forty-eight there is just one five:", 0.15),
    ("S12_L3b", "S12_L3",
     "forty-nine plus fifty-one plus fifty-three equals sixty-seven plus eighty-six.",
     0.45),

    ("S12_L4a", "S12_L4",
     "And a six: a step of four against two steps of two.", 0.20),
    ("S12_L4b", "S12_L4",
     "Fifty-four minus fifty equals sixty-five minus sixty-three, plus sixty-one minus fifty-nine.",
     0.45),

    ("S12_L5a", "S12_L5",
     "Like the triples, the fives and sixes come in families that slide, so their torques change in a perfectly regular way:",
     0.20),
    ("S12_L5b", "S12_L5",
     "all sixes have the same torque, and the fives' torques go down by two at each step.",
     0.45),

    ("S12_L6a", "S12_L6",
     "We've made a few very particular choices here.", 0.25),
    ("S12_L6b", "S12_L6",
     "We'll come back to why there's room for all these strips.", 1.40),
]

LEAD_IN_S = 0.60

# ---- integrity checks -------------------------------------------------------
for line, expected in LINES.items():
    pieces = [text for _, seg_line, text, _ in SEGMENTS if seg_line == line]
    if not pieces:
        raise AssertionError(f"No segments for {line}")
    got = " ".join(pieces)
    if got != expected:
        raise AssertionError(
            "Narration drift in %s:\n  expected: %s\n  got:      %s" % (line, expected, got)
        )
    # Word-consistency assertion: the ordered word list of the segments is
    # exactly the ordered word list of the script line (no dropped, added or
    # re-ordered word, no double space, no punctuation drift).
    seg_words = " ".join(pieces).split()
    line_words = expected.split()
    if seg_words != line_words:
        raise AssertionError(f"Word drift in {line}: {seg_words} != {line_words}")
    if "  " in got or got != got.strip():
        raise AssertionError(f"Whitespace drift in {line}")

# Segment ids must be unique and belong to the six lines.
ids = [sid for sid, *_ in SEGMENTS]
if len(ids) != len(set(ids)):
    raise AssertionError("duplicate segment ids")
if set(l for _, l, _, _ in SEGMENTS) != set(LINES):
    raise AssertionError("SEGMENTS and LINES cover different lines")

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
