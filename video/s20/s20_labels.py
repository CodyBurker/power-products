#!/usr/bin/env python3
"""On-screen copy for S20, taken verbatim from EXPLAINER_SCRIPT.md.

Numeric fields are templates: the scene formats them from
``data/s20_data.json`` (itself loaded/computed from the verified Lean data),
so no displayed integer is typed into the scene by hand.
"""

from __future__ import annotations

CHAPTER = "20   ·   EVERY n"

GREEN_LABEL_TEMPLATE = "the construction, proved for all n ≥ {cutoff}"
GREEN_LABEL_LINES = ("the construction,", "proved for all n ≥ {cutoff}")

BLUE_LABEL_TEMPLATE = "{cert_count} checked certificates (earlier method)"
BLUE_LABEL_LINES = ("{cert_count} checked certificates", "(earlier method)")

JOIN_LABEL_TEMPLATE = "every n ≥ {lo} ✓"

CHECK_TAG = "checked example"
