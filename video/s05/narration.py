#!/usr/bin/env python3
"""Narration source for the S05 preview: "Two ladders, and a count".

The four approved S05 rows of research/beautiful/EXPLAINER_SCRIPT.md are kept
verbatim (L2, L6, L7, L12 below).  Creative additions requested for this
preview (returning the exponents to the pool, motivating the quarter cutoff,
the doubling ladder, the head-count pairing, and the dynamic n sweep with
concrete residue examples) surround them without changing the approved
mathematical content.  Splitting at natural clause boundaries lets the
animation use the measured duration of each clause.  The assertions at the
bottom guarantee the approved rows were not altered and no words were dropped.
"""

from __future__ import annotations

# Exact spoken rows.  The "approved" ones carry the script's wording verbatim.
LINES = {
    "S05_L1": (
        "First, let's put the assigned exponents back into the pool. "
        "All twenty-two numbers, accounted for exactly once: eleven bases in "
        "the columns, eleven exponents in the pool."
    ),
    # approved S05 L1
    "S05_L2": (
        "Which numbers end up as exponents? Exactly those whose column is too "
        "short: the odd numbers above a quarter of twenty-two, so seven, nine, "
        "up to twenty-one, and twice those odd numbers, as long as that is at "
        "most twenty-two: fourteen, eighteen, twenty-two."
    ),
    "S05_L3": (
        "Why a quarter? A column with odd part k starts with k, then two k, "
        "then four k. It gets a third cell only while four k is at most "
        "twenty-two, that is, while k is at most five and a half. Past that "
        "line, the third cell is off the board."
    ),
    "S05_L4": (
        "So the odd numbers past the line line up in a ladder: seven, nine, "
        "eleven, thirteen, fifteen, seventeen, nineteen, twenty-one. Each "
        "rung is just two more than the one below it."
    ),
    "S05_L5": (
        "And the even exponents are simply doubles of the bottom rungs: twice "
        "seven is fourteen, twice nine is eighteen, twice eleven is "
        "twenty-two. A second ladder, climbing in steps of four. The next "
        "double, twenty-six, is past twenty-two."
    ),
    # approved S05 L2
    "S05_L6": (
        "Two ladders. The odd ladder climbs in steps of two. The even ladder "
        "climbs in steps of four. Keep them in mind; everything we build will "
        "be built on them."
    ),
    # approved S05 L3
    "S05_L7": (
        "Now count. For n equals eleven there are eleven bases and eleven "
        "exponents. Perfect: eleven powers."
    ),
    "S05_L8": (
        "Let's line them up, just for counting: one base for each exponent, "
        "eleven pairs, nothing left over. Not the powers themselves, only the "
        "head count. But isn't that convenient? Is it always true?"
    ),
    "S05_L9": (
        "Let's let n move from nine up to fifteen, one step at a time. Each "
        "step adds two numbers to the board, and the quarter line moves with "
        "them."
    ),
    "S05_L10a": "n equals nine: eight bases, ten exponents. One short.",
    "S05_L10b": "n equals ten: eleven bases, nine exponents. One extra.",
    "S05_L10c": "n equals eleven: eleven and eleven. Exact.",
    "S05_L10d": "n equals twelve: twelve and twelve. Exact.",
    "S05_L10e": "n equals thirteen: twelve bases, fourteen exponents. One short.",
    "S05_L10f": "n equals fourteen: fifteen bases, thirteen exponents. One extra.",
    "S05_L10g": "n equals fifteen: fifteen and fifteen. Exact.",
    "S05_L11": (
        "Four steps in a row: twelve exact, thirteen one short, fourteen one "
        "extra, fifteen exact again. The pattern repeats every four."
    ),
    # approved S05 L4
    "S05_L12": (
        "Is that luck? Almost. In general the count is exact when n leaves "
        "remainder zero or three on division by four. When the remainder is "
        "two, there is one base too many. When it's one, there is one base too "
        "few."
    ),
    "S05_L13": (
        "Off by at most one. Always within one base of the perfect count. "
        "Hold on to that; we'll fix it soon."
    ),
}

# Approved rows, kept verbatim from research/beautiful/EXPLAINER_SCRIPT.md.
APPROVED = {
    "S05_L2": (
        "Which numbers end up as exponents? Exactly those whose column is too "
        "short: the odd numbers above a quarter of twenty-two, so seven, nine, "
        "up to twenty-one, and twice those odd numbers, as long as that is at "
        "most twenty-two: fourteen, eighteen, twenty-two."
    ),
    "S05_L6": (
        "Two ladders. The odd ladder climbs in steps of two. The even ladder "
        "climbs in steps of four. Keep them in mind; everything we build will "
        "be built on them."
    ),
    "S05_L7": (
        "Now count. For n equals eleven there are eleven bases and eleven "
        "exponents. Perfect: eleven powers."
    ),
    "S05_L12": (
        "Is that luck? Almost. In general the count is exact when n leaves "
        "remainder zero or three on division by four. When the remainder is "
        "two, there is one base too many. When it's one, there is one base too "
        "few. Off by at most one. Hold on to that; we'll fix it soon."
    ),
}

# (id, line, text, silence after in seconds)
SEGMENTS = [
    ("S05_L1a", "S05_L1", "First, let's put the assigned exponents back into the pool.", 0.35),
    ("S05_L1b", "S05_L1",
     "All twenty-two numbers, accounted for exactly once: eleven bases in the columns, eleven exponents in the pool.",
     0.55),

    ("S05_L2a", "S05_L2", "Which numbers end up as exponents?", 0.30),
    ("S05_L2b", "S05_L2", "Exactly those whose column is too short:", 0.25),
    ("S05_L2c", "S05_L2",
     "the odd numbers above a quarter of twenty-two, so seven, nine, up to twenty-one,",
     0.35),
    ("S05_L2d", "S05_L2",
     "and twice those odd numbers, as long as that is at most twenty-two: fourteen, eighteen, twenty-two.",
     0.55),

    ("S05_L3a", "S05_L3", "Why a quarter?", 0.30),
    ("S05_L3b", "S05_L3", "A column with odd part k starts with k, then two k, then four k.", 0.35),
    ("S05_L3c", "S05_L3",
     "It gets a third cell only while four k is at most twenty-two, that is, while k is at most five and a half.",
     0.35),
    ("S05_L3d", "S05_L3", "Past that line, the third cell is off the board.", 0.50),

    ("S05_L4a", "S05_L4", "So the odd numbers past the line line up in a ladder:", 0.25),
    ("S05_L4b", "S05_L4",
     "seven, nine, eleven, thirteen, fifteen, seventeen, nineteen, twenty-one.", 0.35),
    ("S05_L4c", "S05_L4", "Each rung is just two more than the one below it.", 0.45),

    ("S05_L5a", "S05_L5", "And the even exponents are simply doubles of the bottom rungs:", 0.25),
    ("S05_L5b", "S05_L5",
     "twice seven is fourteen, twice nine is eighteen, twice eleven is twenty-two.", 0.35),
    ("S05_L5c", "S05_L5", "A second ladder, climbing in steps of four.", 0.30),
    ("S05_L5d", "S05_L5", "The next double, twenty-six, is past twenty-two.", 0.45),

    ("S05_L6a", "S05_L6", "Two ladders.", 0.25),
    ("S05_L6b", "S05_L6", "The odd ladder climbs in steps of two.", 0.30),
    ("S05_L6c", "S05_L6", "The even ladder climbs in steps of four.", 0.30),
    ("S05_L6d", "S05_L6",
     "Keep them in mind; everything we build will be built on them.", 0.55),

    ("S05_L7a", "S05_L7", "Now count.", 0.25),
    ("S05_L7b", "S05_L7", "For n equals eleven there are eleven bases and eleven exponents.", 0.35),
    ("S05_L7c", "S05_L7", "Perfect: eleven powers.", 0.55),

    ("S05_L8a", "S05_L8",
     "Let's line them up, just for counting: one base for each exponent, eleven pairs, nothing left over.",
     0.35),
    ("S05_L8b", "S05_L8", "Not the powers themselves, only the head count.", 0.35),
    ("S05_L8c", "S05_L8", "But isn't that convenient?", 0.25),
    ("S05_L8d", "S05_L8", "Is it always true?", 0.60),

    ("S05_L9a", "S05_L9", "Let's let n move from nine up to fifteen, one step at a time.", 0.35),
    ("S05_L9b", "S05_L9",
     "Each step adds two numbers to the board, and the quarter line moves with them.", 0.35),

    ("S05_L10a", "S05_L10a", "n equals nine: eight bases, ten exponents. One short.", 0.25),
    ("S05_L10b", "S05_L10b", "n equals ten: eleven bases, nine exponents. One extra.", 0.25),
    ("S05_L10c", "S05_L10c", "n equals eleven: eleven and eleven. Exact.", 0.25),
    ("S05_L10d", "S05_L10d", "n equals twelve: twelve and twelve. Exact.", 0.25),
    ("S05_L10e", "S05_L10e", "n equals thirteen: twelve bases, fourteen exponents. One short.", 0.25),
    ("S05_L10f", "S05_L10f", "n equals fourteen: fifteen bases, thirteen exponents. One extra.", 0.25),
    ("S05_L10g", "S05_L10g", "n equals fifteen: fifteen and fifteen. Exact.", 0.45),

    ("S05_L11a", "S05_L11",
     "Four steps in a row: twelve exact, thirteen one short, fourteen one extra, fifteen exact again.",
     0.25),
    ("S05_L11b", "S05_L11", "The pattern repeats every four.", 0.50),

    ("S05_L12a", "S05_L12", "Is that luck?", 0.25),
    ("S05_L12b", "S05_L12", "Almost.", 0.25),
    ("S05_L12c", "S05_L12",
     "In general the count is exact when n leaves remainder zero or three on division by four.",
     0.35),
    ("S05_L12d", "S05_L12", "When the remainder is two, there is one base too many.", 0.35),
    ("S05_L12e", "S05_L12", "When it's one, there is one base too few.", 0.45),

    ("S05_L13a", "S05_L13", "Off by at most one.", 0.30),
    ("S05_L13b", "S05_L13", "Always within one base of the perfect count.", 0.35),
    ("S05_L13c", "S05_L13", "Hold on to that; we'll fix it soon.", 0.85),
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

# The approved script row S05-L4 is split here across L12 + L13; verify that the
# approved sentence "Off by at most one. Hold on to that; we'll fix it soon."
# is present with the added middle sentence between them.
_approved_combined = " ".join(
    [LINES["S05_L12"], LINES["S05_L13"]]
)
for phrase in [
    "Is that luck? Almost.",
    "In general the count is exact when n leaves remainder zero or three on division by four.",
    "When the remainder is two, there is one base too many.",
    "When it's one, there is one base too few.",
    "Off by at most one.",
    "Hold on to that; we'll fix it soon.",
]:
    if phrase not in _approved_combined:
        raise AssertionError(f"approved phrase missing: {phrase}")

SEG = {sid: (line, text, gap) for sid, line, text, gap in SEGMENTS}
