# Strategic adjustment 5 — From Free Sixes to the explainer

This records the owner's agreed priorities. Keep adjustment 4's Lean-first rule.
Follow this order where earlier plans differ. Defer Friedman's second question
(counting distinct solutions, including asymptotic bounds) until the owner reopens it.
Counting tiles and columns needed for the existence proof stays in scope.

## Finish Free Sixes

Verify the unconditional theorem against the original specification. Record the
commit, full build command, result and axiom audit in LEAN_MAP.md. Keep the verified
three-slide construction available as a baseline. If blocked, record the precise
open obligation and keep the candidate clearly labeled.

## M4 — Review elegance before production

After verification, compare Free Sixes with three-slide using the same worked example
where possible. Ask a reviewer unfamiliar with the construction to reconstruct the
moves from the puzzle. Record where they need an unexplained choice, constant or
exception. Count the work hidden inside lemmas, including the handling of small cases.

Pursue another simplification when it could remove a concept, motivate a difficult
step or make the argument materially easier to visualize. Verify each replacement
in Lean before adopting it. Move on when remaining proposals mainly relocate
complexity or tune constants without improving understanding. Record the chosen
verified version, alternatives, reviewer findings and reasons to continue or stop
in ELEGANCE_SCORECARD.md. Free Sixes is a candidate, not an automatic winner.

## M4a through M5a — Show how someone could discover the proof

Follow RESEARCH_PLAN.md for the detailed acceptance criteria. Find the smallest
faithful worked example practical for the video, aiming for n ≤ 20. Check the
exact displayed construction in Lean. Distinguish the smallest example found
from a proven minimum. Use the verified trace to motivate each step before
introducing it, including why 7 becomes an exponent in the introductory example.

Derive the manuscript, storyboard, word-for-word narration and synchronized Manim
plan from the chosen verified proof. Check each scene against its Lean references
before animating it. Keep preliminary storyboards labeled until then.
