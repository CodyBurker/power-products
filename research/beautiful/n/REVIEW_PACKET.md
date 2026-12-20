# REVIEW_PACKET — instructions for a cold reviewer (Agent N, round 2)

**Status.** A procedure, not a result: **no cold review has been run with it yet.** It serves the
owner's elegance review (Strategic Adjustment 5): *have a reviewer unfamiliar with the
construction reconstruct the moves; record every unexplained choice, constant or exception.*
One packet for either path file: `PATH_THREE_SLIDE.md` or `PATH_FREE_SIXES.md` (both derived from
the verified Lean proofs, `exp/slide-lean` @ 1d9d65b and `exp/free6-lean` @ 2307610; worked
example kernel-checked on `exp/example-lean` @ 8814d8d).

What exists already and is **not** a cold review: (1) my round-1 record `COLD.md` (I attacked the
bare puzzle before reading any proof; it predates the path files); (2) `scripts/path_rules.py`,
my own program of the rules exactly as the path text states them, which reproduces the Lean
inventories at 80 values of n with no difference (`data/path_rules_vs_lean.txt`). (2) shows that
the text is *sufficient* for an informed reader. Whether it is *discoverable* is what this packet
measures.

---

## 1. For the organiser

**Who.** A reviewer (person or fresh agent) who knows the puzzle statement and school
arithmetic, and nothing else about this project. Before the review they must not see: any other
file under `research/beautiful/`, the Lean sources, `TRACE.md`, the other path file, or the
names "three-slide" and "free sixes" explained. One reviewer per path file. If only one
reviewer is available, they do one file in full, and afterwards only the moves of the other file
that differ (Moves 12, 13, 14, 17, 19; `data/path_tally.md`); record which file came first.

**Material.** Split the path file so that nothing is seen too early:

    python3 research/beautiful/n/scripts/review_split.py research/beautiful/n/PATH_FREE_SIXES.md OUT

gives `00_header.md` and, for each move NN, four pieces: `NN_1_question.md`, `NN_2_move.md`,
`NN_3_example.md`, `NN_4_lean_tags.md`; and `99_end.md`. Hand out the header and the puzzle
(section 2), then the pieces in order, each only after the reviewer has written what section 3
asks for. The reviewer keeps everything already handed out.

**Time.** 5 minutes per attempt (stage A), 5 per example (stage C); about 4 hours for 23 moves
and the final test. An attempt that is blank after 5 minutes is a valid record.

**Answer key (organiser only).** n = 39: the path file itself (Move 23) and
`research/beautiful/example/TRACE.md` on `exp/example-lean`; unseen values: three-slide n = 80
and n = 81 (`TRACE.md`, appendices A and B), free sixes n = 54 and n = 81 (`Example/Free6_54.lean`,
`Example/Free6_81.lean`: `finalD`, `lhsD`, `rhsD`; also in `n/data/ex_verified.json`). For any
other n: `n/scripts/path_rules.py` gives the tiles the text prescribes, `n/scripts/from_lean.py`
on a dump of `n/lean/Dump.lean` gives the whole solution.

**What to do with the result.** Section 5.

**Briefing for a fresh agent as reviewer** (copy; replace the brackets):

> You are a reviewer. You know this puzzle and nothing else about the project: [section 2].
> You will be shown a proof in 23 moves, in pieces. Do not open any file other than the pieces
> you are given; do not search the repository or the web for the puzzle. For each move follow
> [section 3] exactly and fill in one row of the record [section 4] before you ask for the next
> piece. Write what you actually thought, including wrong attempts; a blank attempt is a valid
> answer. Do not be polite: the purpose is to find the steps that come from nowhere. At the end
> do the final test and answer the closing questions. Return the complete record.

---

## 2. The puzzle (all the reviewer knows)

Fix n ≥ 3. Use each of the numbers 1, 2, …, 2n exactly once to write n powers a^b. Put some of
the powers on the left and the others on the right so that the product on the left equals the
product on the right. Example, n = 3: 1^5 · 4^3 = 2^6 (6 numbers, 3 powers, 64 = 64).
Claim: this can be done for every n ≥ 3.

---

## 3. What the reviewer does, move by move

For each move, four stages. Write before you read on; do not go back and change what you wrote.

**A. Question only.** Read the question. Write (i) what you would try, concretely (a rule, a
formula, a picture, or "nothing comes to mind"); (ii) whether the question itself is one you
would have asked at this point (*natural* / *I see why once asked* / *why ask this?*).

**B. The move.** Read "Move" and "What it buys". Grade the move with one letter:

* **D — derivable.** My attempt was this, or would have become this with more time.
* **F — forced.** I did not think of it, but now I see no real alternative: anyone who asks the
  question ends here.
* **C — a choice I can accept.** One of several ways; the text says why this one, and the reason
  holds.
* **N — from nowhere.** I could not have found it, and I do not see why this and not something
  else.

For C and N write one sentence: what would you have needed to be told for it to be D or F?
List every number, formula or case distinction in the move that you would have to look up again
tomorrow.

**C. The example.** Before reading the n = 39 paragraph, apply the move to n = 39 yourself (by
hand or with a few lines of code written from the move's text alone) and write the result: the
numbers, lists or tiles the move produces. Then read the paragraph and record: *same* / *differs*
(where) / *could not apply the move from its text* (what was missing). A mechanism that does not
occur at n = 39 is recorded as "inactive"; say whether you could tell from the text that it is.

**D. Tags.** Read the tags. For each tag: *agree* / *not needed* (I found it derivable). Then add
what is missing: anything in the move that surprised you and has no tag (*untagged surprise*).
The Lean line is for the organiser; you need not read it.

**Final test (after Move 23).**

1. *Closed book.* Without the pieces, write the whole method in at most ten sentences and list
   every number or table you had to memorise.
2. *Open book, n = 39.* From your own stage-C notes assemble the complete solution for n = 39:
   the two lists of powers. Check it yourself with exact integer arithmetic (every number
   1, …, 78 once; the two products equal). Compare with Move 23. If you used the same rules for
   the choice of sides you get the same two lists; any valid solution built from the same tiles
   also counts, record which.
3. *Open book, unseen n.* Do the same for one value you have not seen worked: n = 80 or n = 81
   (three-slide file), n = 54 or n = 81 (free-sixes file). These use mechanisms that are inactive
   at n = 39. Record every place where the text did not tell you what to do.
4. *Closing questions.* Which three moves were the least motivated? Which was the most
   satisfying? Where did the story stop being one idea and become a list? Could you explain the
   method to someone else tomorrow without notes — which part not? If you have seen both
   versions: which moves of the second were easier or harder than the first, and which would you
   rather explain?

---

## 4. The record (one row per move)

| move | A: my attempt (short) | A: question natural? | B: grade D / F / C / N | B: needed to be told | B: must look up | C: example same / differs / could not apply | D: tags agree? | D: untagged surprises |
|---|---|---|---|---|---|---|---|---|
| 1 | | | | | | | | |
| … | | | | | | | | |
| 23 | | | | | | | | |

Final test: (1) the ten sentences and the list of memorised items; (2) n = 39: own two lists,
exact check passed? same as Move 23?; (3) unseen n: which n, exact check passed?, gaps in the
text; (4) answers to the closing questions. Total time.

---

## 5. Reading the result (organiser)

* **Counts.** Number of moves graded D, F, C, N; number of "must look up" items; number of
  untagged surprises. Put them next to the tag tally of the path (`data/path_tally.md`,
  `M4_COMPARISON.md`): a move graded N whose surprise is not tagged is a defect of the path
  file; a tag the reviewer found "not needed" is a tag to remove.
* **Stage C and the final test** measure the text, not the reviewer: every "differs" or "could
  not apply" is a sentence to repair in `scripts/make_paths.py` (the single source of both path
  files), and afterwards `scripts/path_rules.py` must still agree with the Lean dumps.
* **Comparison of the two versions.** Only the moves that differ can change the verdict
  (12, 13, 14, 17, 19, and the tags of 18 and 21). Compare their grades and look-up lists between
  the two reviewers; everything else is common to both proofs.
* **What a bad result looks like.** More than a handful of N; an N on a move the story depends
  on (Moves 3, 6, 9, 13, 14, 21); a final test that fails at an untagged place. Each N is a
  question for the next research round: *what would have to be true for this step to be forced?*
  (`M4_COMPARISON.md`, last section, lists my own candidates.)
* The reviewer's record is a research document: commit it unedited next to this packet.
