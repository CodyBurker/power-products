#!/usr/bin/env python3
"""Narration source for the S18 preview: "An odd remainder".

The five S18 spoken rows of research/beautiful/EXPLAINER_SCRIPT.md (revised
22-scene script, section "### S18 — An odd remainder", 18:50–20:10) are kept
verbatim in ``LINES``.  ``SEGMENTS`` splits them only at natural clause
boundaries so the animation can use the measured duration of each clause; the
integrity checks at the bottom assert that the segments reconstruct every
spoken row exactly, both character-for-character and as a word sequence
(including the two scripted 3 s pauses after L1 and L4).
"""

from __future__ import annotations

# Exact spoken rows of the revised S18 table (research/beautiful/EXPLAINER_SCRIPT.md).
LINES = {
    "S18_L1": (
        "Now try the same thing with a hundred and forty-five. Every flip "
        "changes the total by twenty-four. The coins give us six, eight or "
        "ten. What do all those moves have in common?"
    ),
    "S18_L2": (
        "They're even. We could keep going forever and still be one away. "
        "But what if we moved the even exponent to the pivot? Now "
        "thirty-five pushes once, and forty-seven pushes twice in the same "
        "direction. A hundred and twenty-nine. Odd."
    ),
    "S18_L3": (
        "We're replacing a push of minus twelve with minus a hundred and "
        "twenty-nine. That takes us from a hundred and forty-five to "
        "twenty-eight."
    ),
    "S18_L4": (
        "Now we pay as before. One note: twenty-eight minus twenty-four "
        "leaves four. And four is ten minus six: one coin at minus ten, one "
        "at plus six. Zero."
    ),
    "S18_L5": (
        "Could we run out of notes? Double the size of the board and we get "
        "roughly twice as many triples, each worth roughly twice as much. "
        "That's four times the buying power against a bill that grows at "
        "most linearly. The proof checks the exact bounds, including enough "
        "small change, from four thousand ninety-six on."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S18_L1a", "S18_L1",
     "Now try the same thing with a hundred and forty-five.", 0.22),
    ("S18_L1b", "S18_L1",
     "Every flip changes the total by twenty-four.", 0.20),
    ("S18_L1c", "S18_L1",
     "The coins give us six, eight or ten.", 0.22),
    ("S18_L1d", "S18_L1",
     "What do all those moves have in common?", 3.00),   # script: PAUSE 3 s

    ("S18_L2a", "S18_L2", "They're even.", 0.22),
    ("S18_L2b", "S18_L2",
     "We could keep going forever and still be one away.", 0.22),
    ("S18_L2c", "S18_L2",
     "But what if we moved the even exponent to the pivot?", 0.22),
    ("S18_L2d", "S18_L2", "Now thirty-five pushes once,", 0.16),
    ("S18_L2e", "S18_L2",
     "and forty-seven pushes twice in the same direction.", 0.22),
    ("S18_L2f", "S18_L2", "A hundred and twenty-nine.", 0.22),
    ("S18_L2g", "S18_L2", "Odd.", 0.48),

    ("S18_L3a", "S18_L3",
     "We're replacing a push of minus twelve with minus a hundred and "
     "twenty-nine.", 0.22),
    ("S18_L3b", "S18_L3",
     "That takes us from a hundred and forty-five to twenty-eight.", 0.45),

    ("S18_L4a", "S18_L4", "Now we pay as before.", 0.22),
    ("S18_L4b", "S18_L4",
     "One note: twenty-eight minus twenty-four leaves four.", 0.22),
    ("S18_L4c", "S18_L4", "And four is ten minus six:", 0.18),
    ("S18_L4d", "S18_L4",
     "one coin at minus ten, one at plus six.", 0.22),
    ("S18_L4e", "S18_L4", "Zero.", 3.00),   # script: PAUSE 3 s

    ("S18_L5a", "S18_L5", "Could we run out of notes?", 0.22),
    ("S18_L5b", "S18_L5",
     "Double the size of the board and we get roughly twice as many "
     "triples,", 0.16),
    ("S18_L5c", "S18_L5", "each worth roughly twice as much.", 0.22),
    ("S18_L5d", "S18_L5",
     "That's four times the buying power against a bill that grows at most "
     "linearly.", 0.22),
    ("S18_L5e", "S18_L5", "The proof checks the exact bounds,", 0.16),
    ("S18_L5f", "S18_L5", "including enough small change,", 0.14),
    ("S18_L5g", "S18_L5", "from four thousand ninety-six on.", 0.70),
]

LEAD_IN_S = 0.60

# The two scripted pauses must survive edits.
PAUSE_3S_AFTER = {"S18_L1d", "S18_L4e"}
for _sid, _line, _text, _gap in SEGMENTS:
    if _sid in PAUSE_3S_AFTER:
        assert _gap == 3.00, (_sid, _gap)

# ---- integrity checks -------------------------------------------------------
def _words(s: str) -> list[str]:
    return s.split()


for line, expected in LINES.items():
    pieces = [text for _, seg_line, text, _ in SEGMENTS if seg_line == line]
    got = " ".join(pieces)
    if got != expected:
        raise AssertionError(
            "Narration drift in %s:\n  expected: %s\n  got:      %s" % (line, expected, got)
        )
    # word consistency: segments carry exactly the spoken words, in order
    if _words(got) != _words(expected):
        raise AssertionError(f"Word-sequence drift in {line}")
    # each segment is a contiguous run of whole words of its line
    line_words = _words(expected)
    cursor = 0
    for _, seg_line, text, _ in SEGMENTS:
        if seg_line != line:
            continue
        seg_words = _words(text)
        if not seg_words or line_words[cursor:cursor + len(seg_words)] != seg_words:
            raise AssertionError(f"Segment {seg_line} is not a word-aligned slice: {text!r}")
        cursor += len(seg_words)
    if cursor != len(line_words):
        raise AssertionError(f"Segments do not cover every word of {line}")

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
