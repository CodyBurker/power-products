#!/usr/bin/env python3
"""S04 preview: "Where did 7 go?" (revised 2026-12-20 recording script).

Continues directly from the approved S03 end state (dimmed equation, prime
tallies, highlighted 7 tile, unanswered "?"), preserves the S01/S02-S03 visual
language and pipeline, and renders every displayed number from the verified
n = 11 data file.  Paint order is enforced on every frame (backdrops < bases <
exponents < annotations < badges) so no exponent is ever hidden behind a base.

New narrative (script revision 2026-12-20):
  L1  grow 5 -> 10 -> 20 and 3 -> 6 -> 12, then sort all 22 tiles into
      doubling columns (odd parts at level 0, levels 1-4 above)
  L2  return briefly to the S02 equation, trace 5^9, 20^13, 10^? to column 5,
      predict then uncover 22, morph 9 + 13 = 22 into a + b = c
  L3  column 7: 7, 14, then 28 > 22 crossed out; two e slots, the second turns
      red "used twice"
  L4  question, 5 s pause
  L5  one cell / two cells / three cells mini-columns, a + b = c
  L6  keep tall columns 1, 3, 5 as bases, move all 11 other tiles into the
      pool, move 7 from the pool to 3, expand 3^7 into seven threes
  L7  21 = 3 * 7 aside; brackets; move 18,11 -> 6,12 then 9,22,13 -> 5,10,20;
      tallies 7 + 11 = 18, 9 + 13 = 22; fade odd parts; pool = 14,15,17,19,21

Render draft:
  manim -qm --disable_caching --media_dir video/s04/build/draft \
        -o S04_draft.mp4 video/s04/s04_scene.py S04Preview
"""

from __future__ import annotations

import json
import os
import sys
from collections import Counter
from pathlib import Path

import numpy as np
from manim import *  # noqa: F401,F403

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
from components import (  # noqa: E402
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, TEAL, ORANGE, GREEN,
    SILVER, SLATE, TWOS, NumberTile, FactorChip, ExpBadge, check_path, caption,
    side_label,
)
from tile_invariants import (  # noqa: E402
    TileConservationError, TileLedger, check_tile_conservation,
)
from tile_plan import (  # noqa: E402
    ALL_ASSIGNMENTS, ASSIGN_L6, ASSIGN_L7, EXPECTED_POOL_FINAL,
    POOL_FINAL, POOL_INITIAL,
)

TIMING_PATH = Path(os.environ.get("S04_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s04/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

# ---- verified n = 11 data ---------------------------------------------------
DATA_PATH = HERE.parents[1] / "research/beautiful/explainer/data_n11.json"
DATA = json.loads(DATA_PATH.read_text())
N = int(DATA["n"])
N_NUMBERS = int(DATA["N"])
if N != 11 or N_NUMBERS != 22:
    raise SystemExit("S04 expects the verified n = 11 data file")
LHS = sorted((int(b), int(e)) for b, e in DATA["lhs"])
RHS = sorted((int(b), int(e)) for b, e in DATA["rhs"])
ALL_PAIRS = LHS + RHS
USED = sorted([b for b, _ in ALL_PAIRS] + [e for _, e in ALL_PAIRS])
if USED != list(range(1, N_NUMBERS + 1)):
    raise SystemExit(f"n = 11 solution is not a permutation of 1..22: {USED}")
L_PRODUCT = 1
for b, e in LHS:
    L_PRODUCT *= b ** e
R_PRODUCT = 1
for b, e in RHS:
    R_PRODUCT *= b ** e
if L_PRODUCT != R_PRODUCT:
    raise SystemExit("n = 11 products are not equal")
if len(str(L_PRODUCT)) != int(DATA["checks"]["product_digits"]):
    raise SystemExit("product digit check mismatch")
BASES_SOL = sorted(b for b, _ in ALL_PAIRS)
EXPS_SOL = sorted(e for _, e in ALL_PAIRS)
if POOL_INITIAL != sorted(EXPS_SOL):
    raise SystemExit(f"S04 pool plan disagrees with the data: {POOL_INITIAL}")
if POOL_FINAL != EXPECTED_POOL_FINAL:
    raise SystemExit(f"S04 final pool unexpected: {POOL_FINAL}")
if ASSIGN_L6 != (3, 7, "L") or ASSIGN_L7 != [
        (6, 18, "R"), (12, 11, "L"), (5, 9, "R"), (10, 22, "L"), (20, 13, "R")]:
    raise SystemExit("S04 assignment beats disagree with tile_plan")
if sorted(b for b, _, _ in ALL_ASSIGNMENTS) != [3, 5, 6, 10, 12, 20]:
    raise SystemExit("S04 assignment bases unexpected")


def _odd_level(m: int):
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


# Full odd-part partition of 1..22, derived exactly from N and checked against
# the verified data file.
ODD_COLUMNS: dict[int, list[int]] = {}
for _m in range(1, N_NUMBERS + 1):
    _k, _j = _odd_level(_m)
    ODD_COLUMNS.setdefault(_k, []).append(_m)
ODD_COLUMNS = {k: sorted(v, key=lambda m: _odd_level(m)[1])
               for k, v in sorted(ODD_COLUMNS.items())}
EXPECTED_HEIGHTS = {1: 5, 3: 3, 5: 3, 7: 2, 9: 2, 11: 2,
                    13: 1, 15: 1, 17: 1, 19: 1, 21: 1}
if {k: len(v) for k, v in ODD_COLUMNS.items()} != EXPECTED_HEIGHTS:
    raise SystemExit("unexpected odd-part column heights")
COL_KEYS = list(ODD_COLUMNS.keys())
if COL_KEYS != [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]:
    raise SystemExit(f"unexpected odd columns: {COL_KEYS}")
BASE_COLUMNS = [k for k in COL_KEYS if len(ODD_COLUMNS[k]) >= 3]
if BASE_COLUMNS != [1, 3, 5]:
    raise SystemExit(f"expected tall columns 1,3,5; got {BASE_COLUMNS}")
if sorted(m for k in BASE_COLUMNS for m in ODD_COLUMNS[k]) != BASES_SOL:
    raise SystemExit(">=3-cell columns do not match the solution's bases")
if sorted(m for k in COL_KEYS if k not in BASE_COLUMNS for m in ODD_COLUMNS[k]) != EXPS_SOL:
    raise SystemExit("short columns do not match the solution's exponents")

# Column cells with sides/exponents from the verified data.
COLUMN_CELLS = {int(k): v["cells"] for k, v in DATA["columns"].items()}
if sorted(COLUMN_CELLS) != [1, 3, 5]:
    raise SystemExit("data columns are not 1,3,5")
for k, cells in COLUMN_CELLS.items():
    if [c["cell"] for c in cells] != ODD_COLUMNS[k]:
        raise SystemExit(f"column {k} cells disagree with odd-part partition")

COL5_EXP = {c["cell"]: (int(c["exp"]), c["side"]) for c in COLUMN_CELLS[5]}
COL3_EXP = {c["cell"]: (int(c["exp"]), c["side"]) for c in COLUMN_CELLS[3]}
if COL5_EXP != {5: (9, "R"), 10: (22, "L"), 20: (13, "R")}:
    raise SystemExit(f"unexpected column 5 exponents: {COL5_EXP}")
if COL3_EXP != {3: (7, "L"), 6: (18, "R"), 12: (11, "L")}:
    raise SystemExit(f"unexpected column 3 exponents: {COL3_EXP}")
if 9 + 13 != 22:
    raise SystemExit("9 + 13 != 22")
if 7 + 11 != 18:
    raise SystemExit("7 + 11 != 18")
if 21 != 3 * 7:
    raise SystemExit("21 != 3 * 7")
if 4 * 7 != 28 or 28 <= N_NUMBERS:
    raise SystemExit("column 7 obstruction check failed")
for pair in ((5, 9), (10, 22), (20, 13), (3, 7), (6, 18), (12, 11)):
    b, e = pair
    if (b, e) not in ALL_PAIRS:
        raise SystemExit(f"claimed power {b}^{e} is not in the solution")
if COL5_EXP[10][1] != "L" or COL5_EXP[5][1] != "R" or COL5_EXP[20][1] != "R":
    raise SystemExit("column 5 sides unexpected")
if COL3_EXP[3][1] != "L" or COL3_EXP[12][1] != "L" or COL3_EXP[6][1] != "R":
    raise SystemExit("column 3 sides unexpected")

# ---- geometry ---------------------------------------------------------------
PITCH = 1.18
TILE_S = 0.80
EXP_S = 0.64
BADGE_S = 0.54
BADGE_DX, BADGE_DY = 0.48, 0.23
Y0 = -1.55
DY = 0.96
COL_X = {k: -5.9 + i * PITCH for i, k in enumerate(COL_KEYS)}
LEVEL_Y = [Y0 + j * DY for j in range(5)]

STRIP_Y = -3.38
STRIP_SIZE = 0.47
STRIP_PITCH = 0.56

# S03 echo equation geometry (matches the approved integrated preview).
E_PITCH = 1.85
E_ROWS_Y = [2.20, 1.08]
E_LEFT_C = -3.37
E_RIGHT_X = 3.37
E_BASE = 0.80
E_EXP = 0.52
E_EXP_DX = 0.56
E_EXP_DY = 0.23
E_ROW3_Y, E_ROW5_Y, E_ROW2_Y = -1.68, -2.12, -2.56
PRIME_Y = 3.45

# L2 equation return: lifted slightly so column 5 (top cell at y = 0.37) sits
# clear underneath the left-hand 10^22 row.
E2_ROWS_Y = [2.38, 1.24]
E2_SIDE_Y = 3.26

# L1 staging row for 5, 10, 20.
STAGE_Y = 0.38
STAGE_XS = [-2.40, 0.0, 2.40]

POOL_CX = 2.55
POOL_BOX = (2.55, 0.225)
POOL_DOCK_Y = 1.48
POOL_ROWS_Y = [0.40, -0.72]
POOL_XS = [0.31, 1.43, 2.55, 3.67, 4.79]
POOL_ORDER = [9, 11, 13, 14, 15, 17, 18, 19, 21, 22]

# paint order (same explicit scheme as the S02-S03 layering fix).
Z_BACKDROP = -3.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.0
Z_BADGE = 1.5   # exponent badges over annotations (highlight rings) on the same base

TALLY_Y3, TALLY_Y5, TALLY_Y1 = -2.72, -3.16, -3.60


def strip_pos(m: int):
    return np.array([(m - 11.5) * STRIP_PITCH, STRIP_Y, 0.0])


def col_pos(k: int, level: int):
    return np.array([COL_X[k], LEVEL_Y[level], 0.0])


def badge_pos(k: int, level: int):
    return col_pos(k, level) + np.array([BADGE_DX, BADGE_DY, 0.0])


def pool_pos(m: int):
    if m == 7:
        return np.array([POOL_CX, POOL_DOCK_Y, 0.0])
    idx = POOL_ORDER.index(m)
    r, c = divmod(idx, 5)
    return np.array([POOL_XS[c], POOL_ROWS_Y[r], 0.0])


def stage_pos(m: int):
    return np.array([STAGE_XS[(5, 10, 20).index(m)], STAGE_Y, 0.0])


class S04Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.ledger = TileLedger(range(1, N_NUMBERS + 1))
        self.pool_members: set[int] = set()
        self.attached_badges = {}
        self.all_badges = []
        self._tile_check_count = 0
        self.backdrop_layer = []
        self.base_layer = []
        self.exp_layer = []
        self.annot_layer = []
        self.badge_layer = []
        self.add_updater(lambda _dt: self._enforce_paint_order())
        self._build_echo()
        self._l1_columns()
        self._l2_equation_return()
        self._l3_column7()
        self._l4_question()
        self._l5_rule()
        self._l6_reveal()
        self._l7_insight()
        self._finish()

        if abs(self.clock - TOTAL) > 0.10:
            print(f"[S04] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S04] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s")
        print(f"[S04] tile conservation checks passed: {self._tile_check_count}")

    # ------------------------------------------------------------ infrastructure
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

    def _cue(self, seg_id: str, tokens, fallback_frac: float = 0.72) -> float:
        if isinstance(tokens, str):
            tokens = [tokens]
        wanted = {self._norm(t) for t in tokens}
        seg = SEG[seg_id]
        for word in TIMING.get("word_times", {}).get(seg_id, []):
            if self._norm(word["w"]) in wanted:
                return float(seg["start"]) + float(word["start"])
        return float(seg["start"]) + fallback_frac * (float(seg["end"]) - float(seg["start"]))

    def _frac(self, seg_id: str, frac: float) -> float:
        seg = SEG[seg_id]
        return float(seg["start"]) + frac * (float(seg["end"]) - float(seg["start"]))

    def _wait_to(self, target: float):
        now = self._now()
        dt = target - now
        if dt > 1e-3:
            self.wait(dt)
            now = self._now()
        elif dt < -0.06:
            print(f"[S04] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
        self.clock = now

    def _play(self, *anims, run_time: float = 0.6, **kwargs):
        self._enforce_paint_order()
        self.play(*anims, run_time=run_time, **kwargs)
        self._enforce_paint_order()
        self.clock = self._now()

    def _play_at(self, when: float, *anims, run_time: float = 0.6, **kwargs):
        self._wait_to(when)
        self._play(*anims, run_time=run_time, **kwargs)

    def _bump(self, mobj, scale: float = 1.10):
        """Scale-only pulse: keeps number labels legible (no colour wash)."""
        return mobj.animate(rate_func=there_and_back).scale(scale)

    def _reg(self, obj, layer: str):
        lst = getattr(self, layer + "_layer")
        if all(x is not obj for x in lst):
            lst.append(obj)
        return obj

    def _enforce_paint_order(self):
        for m in self.backdrop_layer:
            m.set_z_index(Z_BACKDROP, family=True)
        for m in self.base_layer:
            m.set_z_index(Z_BASE, family=True)
        for m in self.exp_layer:
            m.set_z_index(Z_EXP, family=True)
        for m in self.annot_layer:
            m.set_z_index(Z_ANNOT, family=True)
        for m in self.badge_layer:
            m.set_z_index(Z_BADGE, family=True)

    def _clear_except(self, keep_objs=(), run_time: float = 0.6):
        keep = [k for k in keep_objs if any(k is x for x in self.mobjects)]
        targets = [m for m in self.mobjects if all(m is not k for k in keep)]
        if targets:
            self._play(*[FadeOut(m) for m in targets], run_time=run_time)

    def _tick(self, center, scale=0.16, color=GREEN):
        ring = Circle(radius=0.25, stroke_color=color, stroke_width=2.6,
                      fill_color="#17251B", fill_opacity=0.95).move_to(center)
        tick = check_path(center=center, scale=scale, color=color, stroke_width=4.4)
        return VGroup(ring, tick)

    def _audit_live_tiles(self, tag: str):
        """Check that every number 1..22 has exactly one visible token object."""
        counts = Counter()
        seen = set()
        stack = list(self.mobjects)
        while stack:
            mob = stack.pop()
            if id(mob) in seen:
                continue
            seen.add(id(mob))
            stack.extend(mob.submobjects or [])
            if getattr(mob, "echo_snapshot", False):
                continue
            val = None
            if isinstance(mob, NumberTile):
                val = getattr(mob, "number", None)
            elif isinstance(mob, ExpBadge):
                txt = str(getattr(mob, "text", ""))
                if txt.isdigit():
                    val = int(txt)
            if isinstance(val, int) and 1 <= val <= N_NUMBERS:
                counts[val] += 1
        missing = [m for m in range(1, N_NUMBERS + 1) if counts[m] == 0]
        duplicated = [m for m in range(1, N_NUMBERS + 1) if counts[m] > 1]
        if missing or duplicated:
            raise TileConservationError(
                f"live tile audit failed at {tag}: "
                f"missing={missing}, duplicated={duplicated}"
            )

    def _check_tiles(self, tag: str):
        self.ledger.check()
        self._audit_live_tiles(tag)
        self._tile_check_count += 1
        print(f"[S04] tile conservation OK ({tag}): {self.ledger.summary()}")

    def _xmark(self, center, size=0.42, color=RED, width=4.6):
        c = np.array(center, dtype=float)
        return VGroup(
            Line(c + LEFT * size / 2 + UP * size / 2, c + RIGHT * size / 2 + DOWN * size / 2,
                 stroke_color=color, stroke_width=width),
            Line(c + LEFT * size / 2 + DOWN * size / 2, c + RIGHT * size / 2 + UP * size / 2,
                 stroke_color=color, stroke_width=width),
        )

    def _slot_badge(self, label, size=BADGE_S, color=GOLD):
        """Neutral rounded slot badge (used for the two e slots in L3)."""
        box = RoundedRectangle(
            width=size, height=size, corner_radius=0.24 * size,
            stroke_color=color, stroke_width=2.8,
            fill_color="#2A241A", fill_opacity=1.0,
        )
        lab = MathTex(str(label), font_size=38 * (size / 0.48), color="#FFE7C4")
        lab.move_to(box)
        g = VGroup(box, lab)
        return {"g": g, "box": box, "lab": lab}

    @staticmethod
    def _expr_parts(tokens, colors=None, font_size=46):
        colors = colors or ["INK"] * len(tokens)
        parts = []
        for tok, col in zip(tokens, colors):
            c = INK if col == "INK" else col
            colr = MUTED if tok in ("+", "=") else c
            m = MathTex(tok, font_size=font_size, color=colr)
            parts.append(m)
        g = VGroup(*parts).arrange(RIGHT, buff=0.16)
        return g, parts

    # ---------------------------------------------------------- S03 end echo
    def _build_echo(self):
        # Chapter 03 mark and n = 11 badge.
        self.chapter03 = caption("03   ·   ONE PRIME AT A TIME", size=23, color=MUTED,
                                 weight="BOLD").to_corner(UL, buff=0.42)
        self.add(self.chapter03)
        self._reg(self.chapter03, "annot")

        self.n11_badge = MathTex("n", "=", "11", font_size=62)
        self.n11_badge[0].set_color(BLUE)
        self.n11_badge[1].set_color(MUTED)
        self.n11_badge[2].set_color(GOLD)
        self.n11_badge.move_to([5.72, 3.46, 0])
        self.n11_badge.set_opacity(0.24)
        self.add(self.n11_badge)
        self._reg(self.n11_badge, "annot")

        # Equation at its S02/S03 positions, dimmed to 0.24.
        self.echo_fade = []
        eq_layout = []
        for side, pairs, center in (("L", LHS, E_LEFT_C), ("R", RHS, E_RIGHT_X)):
            for idx, (b, e) in enumerate(pairs):
                row, col = divmod(idx, 3)
                base_c = np.array([center + (col - 1) * E_PITCH, E_ROWS_Y[row], 0.0])
                exp_c = base_c + np.array([E_EXP_DX, E_EXP_DY, 0.0])
                eq_layout.append((side, b, e, base_c, exp_c))
        for side, b, e, base_c, exp_c in eq_layout:
            bt = NumberTile(b, size=E_BASE, state="base").move_to(base_c)
            et = NumberTile(e, size=E_EXP, state="exponent").move_to(exp_c)
            # Frozen dimmed snapshot of the S03 end-state equation: decorative
            # echo only, NOT active S04 tokens (excluded from the tile audit).
            bt.echo_snapshot = True
            et.echo_snapshot = True
            bt.set_opacity(0.24)
            et.set_opacity(0.24)
            self.add(bt)
            self.add(et)
            self._reg(bt, "base")
            self._reg(et, "exp")
            self.echo_fade.extend([bt, et])
        # Multiplication dots.
        for side, center in (("L", E_LEFT_C), ("R", E_RIGHT_X)):
            for row in (0, 1):
                for col in (0, 1):
                    if side == "R" and row == 1 and col == 1:
                        continue
                    x = center + (col - 0.5) * E_PITCH + 0.21
                    d = MathTex(r"\cdot", font_size=72, color=INK).move_to([x, E_ROWS_Y[row], 0])
                    d.set_opacity(0.24)
                    self.add(d)
                    self._reg(d, "annot")
                    self.echo_fade.append(d)
        self.eq_sign = MathTex("=", font_size=102, color=INK).move_to([0, 1.64, 0])
        self.left_label = side_label("LEFT", BLUE).move_to([E_LEFT_C, 3.02, 0])
        self.right_label = side_label("RIGHT", RIGHT_C).move_to([E_RIGHT_X, 3.02, 0])
        for o in (self.eq_sign, self.left_label, self.right_label):
            o.set_opacity(0.24)
            self.add(o)
            self._reg(o, "annot")
            self.echo_fade.append(o)

        # Top prime chips as they stand at the end of S03.
        self.echo_prime_chips = []
        for p, pos, state in (
            (3, [-0.58, PRIME_Y, 0], "off"),
            (5, [0.0, PRIME_Y, 0], "off"),
            (2, [0.58, PRIME_Y, 0], "two"),
        ):
            if state == "two":
                c = FactorChip(p, TWOS, size=0.40)
            else:
                c = FactorChip(p, MUTED, size=0.40, filled=False, text_color=MUTED)
            c.move_to(pos)
            self.add(c)
            self._reg(c, "annot")
            self.echo_prime_chips.append(c)
            self.echo_fade.append(c)

        # Other primes row.
        other = VGroup(*[
            FactorChip(q, MUTED, size=0.44, filled=False, text_color=MUTED)
            for q in (7, 11, 13, 17, 19)
        ]).arrange(RIGHT, buff=0.30).move_to([0, -0.18, 0])
        other.set_opacity(0.24)
        self.add(other)
        self._reg(other, "annot")
        self.echo_fade.append(other)

        # Summary rows (three/fives/twos) at their S03 positions.
        def tally_row(y, prime, pcolor, left_tokens, left_colors, right_tokens, right_colors,
                      dim_check=False):
            chip = FactorChip(prime, pcolor, size=0.32, filled=True, text_color=INK).move_to([-5.15, y, 0])
            le, _ = self._expr_parts(left_tokens, left_colors, 46)
            le.move_to([-3.45, y, 0])
            if len(right_tokens) == 1:
                re = VGroup(MathTex(right_tokens[0], font_size=46, color=INK))
            else:
                re, _ = self._expr_parts(right_tokens, right_colors, 46)
            re.move_to([3.45, y, 0])
            ck = self._tick([0, y, 0], scale=0.10, color=GREEN)
            if dim_check:
                ck.set_opacity(0.60)
            g = VGroup(chip, le, re, ck)
            g.set_opacity(0.24)
            return g

        row3 = tally_row(E_ROW3_Y, 3, TEAL,
                         ["7", "+", "11", "=", "18"], [TEAL, INK, TEAL, INK, GOLD],
                         ["18"], [INK])
        row5 = tally_row(E_ROW5_Y, 5, ORANGE,
                         ["22"], [INK],
                         ["9", "+", "13", "=", "22"], [ORANGE, INK, ORANGE, INK, GOLD])
        row2 = tally_row(E_ROW2_Y, 2, TWOS,
                         ["137"], [TWOS],
                         ["137"], [TWOS], dim_check=True)
        self.echo_summary = VGroup(row3, row5, row2)
        self.add(self.echo_summary)
        self._reg(self.echo_summary, "annot")
        self.echo_fade.append(self.echo_summary)

        # The 22 ticked rack tiles.  7 is still highlighted, the rest dimmed.
        self.tiles = {}
        for m in range(1, N_NUMBERS + 1):
            tile = NumberTile(m, size=STRIP_SIZE, state="ticked").move_to(strip_pos(m))
            if m != 7:
                tile.set_opacity(0.24)
            self.add(tile)
            self._reg(tile, "base")
            self.tiles[m] = tile
        # Dim gold rings around 11, 13, 17, 19 from S03.
        for q in (11, 13, 17, 19):
            ring = SurroundingRectangle(self.tiles[q], color=GOLD, buff=0.075,
                                        corner_radius=0.11, stroke_width=2.2,
                                        stroke_opacity=0.85)
            ring.set_opacity(0.24)
            self.add(ring)
            self._reg(ring, "annot")
            self.echo_fade.append(ring)

        # Persistent gold ring following the 7 tile for the entire scene.
        self.ring7_alpha = ValueTracker(1.0)

        def _ring_update(m):
            r = SurroundingRectangle(self.tiles[7], color=GOLD, buff=0.06,
                                     corner_radius=0.10, stroke_width=3.0)
            a = max(0.0, min(1.0, float(self.ring7_alpha.get_value())))
            r.set_stroke(opacity=a)
            m.become(r)
            m.set_z_index(1.2, family=True)

        self.ring7 = SurroundingRectangle(self.tiles[7], color=GOLD, buff=0.06,
                                          corner_radius=0.10, stroke_width=3.0)
        self.ring7.add_updater(_ring_update)
        self.ring7.set_z_index(1.2, family=True)
        self.add(self.ring7)
        self._reg(self.ring7, "annot")

        self.qmark7 = MathTex("?", font_size=68, color=GOLD).move_to([-2.52, -2.86, 0])
        self.add(self.qmark7)
        self._reg(self.qmark7, "annot")
        self.echo_fade.append(self.qmark7)

        # Do not fade the 22 rack tiles here; they become the board tiles.
        self.echo_fade = [o for o in self.echo_fade
                          if all(o is not self.tiles[m] for m in range(1, N_NUMBERS + 1))]
        self._check_tiles("S03 end state")

    # --------------------------------------------------------------- S04 L1
    def _l1_columns(self):
        t0 = SEG["S04_L1a"]["start"]
        self.chapter04 = caption("04   ·   WHERE DID 7 GO?", size=23, color=MUTED,
                                 weight="BOLD").to_corner(UL, buff=0.42)
        self._reg(self.chapter04, "annot")

        # S03's equation and tallies dissolve; the 22 rack tiles stay in place
        # and brighten.  The S03 ring on 7 fades until the column-7 beat.
        self._play_at(
            t0,
            FadeOut(self.chapter03, shift=LEFT * 0.12),
            FadeIn(self.chapter04, shift=RIGHT * 0.12),
            self.n11_badge.animate.set_opacity(1.0),
            *[FadeOut(o) for o in self.echo_fade],
            *[tile.animate.set_opacity(1.0) for m, tile in self.tiles.items() if m != 7],
            self.ring7_alpha.animate.set_value(0.0),
            run_time=0.70,
        )
        bobs = [tile.animate(rate_func=there_and_back).shift(UP * 0.13)
                for m, tile in self.tiles.items()]
        self._play_at(t0 + 0.78, LaggedStart(*bobs, lag_ratio=0.055), run_time=1.30)

        self.axis_group = self._build_axis()
        self.col_labels = {}
        self.col_tiles = {k: [] for k in COL_KEYS}
        self.x2_groups = []

        def make_col_label(k):
            return MathTex(str(k), font_size=36, color=MUTED).move_to(
                [COL_X[k], Y0 - 0.62, 0])

        def add_col_label(k):
            lab = make_col_label(k)
            self.col_labels[k] = lab
            self._reg(lab, "annot")
            return FadeIn(lab, scale=0.7)

        def add_x2(k, j):
            midy = (LEVEL_Y[j - 1] + LEVEL_Y[j]) / 2
            x2 = MathTex(r"\times 2", font_size=26, color=GOLD).move_to(
                [COL_X[k] + 0.60, midy, 0])
            self._reg(x2, "annot")
            self.x2_groups.append(x2)
            return FadeIn(x2, scale=0.6)

        # ---------------- L1b: Five, ten, twenty (recall the three S03 bases)
        tb = SEG["S04_L1b"]["start"]
        self.fives_chips = []
        lifts = []
        for idx, (m, tok) in enumerate(((5, "5"), (10, "10"), (20, "20"))):
            target = NumberTile(m, size=TILE_S, state="base").move_to(stage_pos(m))
            lifts.append(Transform(self.tiles[m], target,
                                   path_arc=0.10 if idx % 2 == 0 else -0.10))
        self._play_at(tb + 0.02, LaggedStart(*lifts, lag_ratio=0.22), run_time=0.78)

        # ---------------- L1c: doubling keeps exactly one five
        tc = SEG["S04_L1c"]["start"]
        self.double_arrows = []
        for x0, x1, lbl_x in ((-2.0, -0.4, -1.2), (0.4, 2.0, 1.2)):
            arr = Arrow([x0, STAGE_Y, 0], [x1, STAGE_Y, 0], buff=0.0,
                        stroke_width=3.2, color=GOLD,
                        tip_length=0.16, max_tip_length_to_length_ratio=0.28)
            x2lbl = MathTex(r"\times 2", font_size=30, color=GOLD).move_to(
                [lbl_x, STAGE_Y + 0.36, 0])
            self.double_arrows.extend([arr, x2lbl])
            self._reg(arr, "annot")
            self._reg(x2lbl, "annot")
        self._play_at(tc + 0.02,
                      *[GrowArrow(a) for a in self.double_arrows if isinstance(a, Arrow)],
                      *[FadeIn(a) for a in self.double_arrows if not isinstance(a, Arrow)],
                      run_time=0.45)
        for m in (5, 10, 20):
            chip5 = FactorChip(5, ORANGE, size=0.30, filled=True, text_color=INK)
            chip5.move_to(stage_pos(m) + DOWN * 0.78)
            self._reg(chip5, "annot")
            self.fives_chips.append(chip5)
        t_one = self._cue("S04_L1c", ["one"], 0.76)
        self._play_at(max(self._now() + 0.03, t_one - 0.32),
                      *[FadeIn(c, scale=0.6) for c in self.fives_chips],
                      run_time=0.40)
        self.stage_caption = caption("one 5 in each", size=30, color=ORANGE).move_to(
            [0, STAGE_Y - 1.42, 0])
        self._reg(self.stage_caption, "annot")
        self._play_at(max(self._now() + 0.03, self._cue("S04_L1c", ["five"], 0.86) - 0.08),
                      FadeIn(self.stage_caption, shift=UP * 0.04), run_time=0.34)

        # ---------------- L1d: put 5, 10, 20 into a column
        td = SEG["S04_L1d"]["start"]
        self._play_at(td,
                      FadeOut(self.stage_caption),
                      *[FadeOut(c) for c in self.fives_chips],
                      *[FadeOut(a) for a in self.double_arrows],
                      run_time=0.28)
        moves5 = []
        for j, m in enumerate((5, 10, 20)):
            target = NumberTile(m, size=TILE_S, state="base").move_to(col_pos(5, j))
            moves5.append(Transform(self.tiles[m], target,
                                    path_arc=0.10 if j % 2 == 0 else -0.10))
        lab5 = add_col_label(5)
        self.col_tiles[5] = [self.tiles[m] for m in (5, 10, 20)]
        self._play_at(td + 0.42,
                      *moves5, lab5,
                      run_time=0.66)

        # ---------------- L1e: try the same thing starting at three
        te = SEG["S04_L1e"]["start"]
        moves3 = []
        for j, m in enumerate((3, 6, 12)):
            target = NumberTile(m, size=TILE_S, state="neutral").move_to(col_pos(3, j))
            anims = [Transform(self.tiles[m], target,
                               path_arc=0.10 if j % 2 == 0 else -0.10)]
            if j >= 1:
                anims.append(add_x2(3, j))
            if j == 0:
                anims.append(add_col_label(3))
            moves3.append((te + 0.02 + 0.50 * j, AnimationGroup(*anims)))
        for when, anim in moves3:
            self._play_at(when, anim, run_time=0.34)
            # register the tile in its column (after its Transform)
        self.col_tiles[3] = [self.tiles[m] for m in (3, 6, 12)]
        self.col_tiles[5] = [self.tiles[m] for m in (5, 10, 20)]

        # ---------------- L1f: then at every odd number (bottom row)
        tf = SEG["S04_L1f"]["start"]
        odd_bottom = [1, 7, 9, 11, 13, 15, 17, 19, 21]
        cascade = []
        for idx, m in enumerate(odd_bottom):
            k = m
            target = NumberTile(m, size=TILE_S, state="neutral").move_to(col_pos(k, 0))
            anims = [Transform(self.tiles[m], target,
                               path_arc=0.10 if idx % 2 == 0 else -0.10),
                     add_col_label(k)]
            self.col_tiles[k] = [self.tiles[m]]
            cascade.append(AnimationGroup(*anims))
        self._play_at(tf + 0.03,
                      *[FadeOut(x) for x in self.x2_groups],
                      LaggedStart(*cascade, lag_ratio=0.06),
                      run_time=1.15)
        self.x2_groups = []

        # ---------------- L1g: every number lands somewhere (twos divide out)
        tg = SEG["S04_L1g"]["start"]
        self._play_at(tg + 0.02, FadeIn(self.axis_group), run_time=0.40)

        # level 1..4 of column 1 (the twos chain)
        t_div = self._cue("S04_L1g", ["divide"], 0.49)
        col1_chain = []
        for j, m in enumerate((2, 4, 8, 16), start=1):
            target = NumberTile(m, size=TILE_S, state="neutral").move_to(col_pos(1, j))
            anims = [Transform(self.tiles[m], target,
                               path_arc=0.10 if j % 2 else -0.10),
                     add_x2(1, j)]
            self.col_tiles[1].append(self.tiles[m])
            col1_chain.append(AnimationGroup(*anims))
        self._play_at(max(self._now() + 0.03, t_div - 0.10),
                      LaggedStart(*col1_chain, lag_ratio=0.22), run_time=1.25)

        # the last doubles: 14, 18, 22
        t_until = self._cue("S04_L1g", ["until"], 0.72)
        last_moves = []
        for idx, m in enumerate((14, 18, 22)):
            k, j = _odd_level(m)
            target = NumberTile(m, size=TILE_S, state="neutral").move_to(col_pos(k, j))
            anims = [Transform(self.tiles[m], target,
                               path_arc=0.10 if idx % 2 == 0 else -0.10),
                     add_x2(k, j)]
            self.col_tiles[k].append(self.tiles[m])
            last_moves.append(AnimationGroup(*anims))
        self._play_at(max(self._now() + 0.03, t_until - 0.08),
                      LaggedStart(*last_moves, lag_ratio=0.14), run_time=0.85)

        self.l1_caption = caption("bottom row: odd part   ·   one step up: ×2",
                                  size=32, color=MUTED).move_to([0, -2.86, 0])
        self._reg(self.l1_caption, "annot")
        self._play_at(
            max(self._now() + 0.03, self._cue("S04_L1g", ["odd"], 0.88) - 0.10),
            FadeIn(self.l1_caption, shift=UP * 0.05),
            *[FadeOut(x) for x in self.x2_groups],
            run_time=0.42,
        )
        self.x2_groups = []
        self.col_tiles = {k: [self.tiles[m] for m in ODD_COLUMNS[k]] for k in COL_KEYS}
        self._check_tiles("columns built")

    def _build_axis(self):
        labels = VGroup()
        for j, y in enumerate(LEVEL_Y):
            labels.add(MathTex(str(j), font_size=28, color=MUTED).move_to([-6.88, y, 0]))
        axis_line = Line([-6.56, Y0, 0], [-6.56, LEVEL_Y[4], 0], stroke_color=MUTED,
                         stroke_width=1.6, stroke_opacity=0.6)
        ticks = VGroup(*[Line([-6.63, y, 0], [-6.49, y, 0], stroke_color=MUTED,
                              stroke_width=1.6, stroke_opacity=0.6) for y in LEVEL_Y])
        cap = caption("level", size=26, color=MUTED).move_to([-6.55, LEVEL_Y[4] + 0.40, 0])
        g = VGroup(axis_line, ticks, labels, cap)
        self._reg(g, "annot")
        return g

    # --------------------------------------------------------------- S04 L2
    def _build_equation_overlay(self):
        """Bright return to the S02 equation (decorative snapshot tokens)."""
        overlay = {"mobs": [], "powers": {}, "dots": [], "labels": []}
        for side, pairs, center in (("L", LHS, E_LEFT_C), ("R", RHS, E_RIGHT_X)):
            for idx, (b, e) in enumerate(pairs):
                row, col = divmod(idx, 3)
                base_c = np.array([center + (col - 1) * E_PITCH, E2_ROWS_Y[row], 0.0])
                exp_c = base_c + np.array([E_EXP_DX, E_EXP_DY, 0.0])
                bt = NumberTile(b, size=E_BASE, state="base").move_to(base_c)
                et = NumberTile(e, size=E_EXP, state="exponent").move_to(exp_c)
                bt.echo_snapshot = True
                et.echo_snapshot = True
                self._reg(bt, "base")
                self._reg(et, "exp")
                overlay["mobs"].extend([bt, et])
                overlay["powers"][(side, b, e)] = (bt, et)
        for side, center in (("L", E_LEFT_C), ("R", E_RIGHT_X)):
            for row in (0, 1):
                for col in (0, 1):
                    if side == "R" and row == 1 and col == 1:
                        continue
                    x = center + (col - 0.5) * E_PITCH + 0.21
                    d = MathTex(r"\cdot", font_size=72, color=INK).move_to(
                        [x, E2_ROWS_Y[row], 0])
                    self._reg(d, "annot")
                    overlay["dots"].append(d)
                    overlay["mobs"].append(d)
        sign = MathTex("=", font_size=102, color=INK).move_to(
            [0, (E2_ROWS_Y[0] + E2_ROWS_Y[1]) / 2, 0])
        left = side_label("LEFT", BLUE).move_to([E_LEFT_C, E2_SIDE_Y, 0])
        right = side_label("RIGHT", RIGHT_C).move_to([E_RIGHT_X, E2_SIDE_Y, 0])
        for o in (sign, left, right):
            self._reg(o, "annot")
            overlay["labels"].append(o)
            overlay["mobs"].append(o)
        overlay["sign"] = sign
        return overlay

    def _l2_equation_return(self):
        t = SEG["S04_L2a"]["start"]
        # Board steps aside except column 5 (the three-cell column we trace to).
        others = []
        for k in COL_KEYS:
            if k == 5:
                continue
            others.extend(self.col_tiles[k])
            others.append(self.col_labels[k])
        self._play_at(
            t,
            FadeOut(self.l1_caption),
            self.chapter04.animate.set_opacity(0.0),
            *[o.animate.set_opacity(0.0) for o in others],
            self.axis_group.animate.set_opacity(0.0),
            run_time=0.42,
        )
        self.overlay = self._build_equation_overlay()
        eq_in = [m for m in self.overlay["mobs"]
                 if m is not self.overlay["sign"]
                 and all(m is not l for l in self.overlay["labels"])]
        self._play_at(
            self._now() + 0.02,
            *[FadeIn(m) for m in eq_in],
            FadeIn(self.overlay["sign"]),
            *[FadeIn(m) for m in self.overlay["labels"]],
            run_time=0.48,
        )

        # Orange rings around the three powers that give the fives.
        focus = [("L", 10, 22), ("R", 5, 9), ("R", 20, 13)]
        self.fives_rings = {}
        for key in focus:
            b, e = self.overlay["powers"][key]
            ring = SurroundingRectangle(VGroup(b, e), color=ORANGE, buff=0.06,
                                        corner_radius=0.10, stroke_width=2.6)
            self._reg(ring, "annot")
            self.fives_rings[key] = ring
        tf = self._cue("S04_L2a", ["fives"], 0.82)
        self._play_at(
            max(self._now() + 0.03, tf - 0.06),
            *[Create(r) for r in self.fives_rings.values()],
            run_time=0.34,
        )

        # ---------------- L2b: remember where 9 and 13 came from
        t9 = self._cue("S04_L2b", ["9"], 0.28)
        t13 = self._cue("S04_L2b", ["13"], 0.48)
        self._play_at(
            max(self._now() + 0.02, t9 - 0.04),
            self._bump(self.overlay["powers"][("R", 5, 9)][1], 1.16),
            self._bump(self.overlay["powers"][("R", 5, 9)][0], 1.06),
            run_time=0.30,
        )
        self._play_at(
            max(self._now() + 0.02, t13 - 0.04),
            self._bump(self.overlay["powers"][("R", 20, 13)][1], 1.16),
            self._bump(self.overlay["powers"][("R", 20, 13)][0], 1.06),
            run_time=0.30,
        )

        # ---------------- L2c: those were the exponents on five and twenty
        tc = SEG["S04_L2c"]["start"]
        dim_targets = [self.overlay["sign"], *self.overlay["dots"],
                       *self.overlay["labels"]]
        keep = set(focus)
        for key, (b, e) in self.overlay["powers"].items():
            if key not in keep:
                dim_targets.extend([b, e])
        self._play_at(
            tc - 0.02,
            *[o.animate.set_opacity(0.16) for o in dim_targets],
            run_time=0.42,
        )
        # Trace the three powers to column 5 with curved arrows.
        self.trace_arrows = self._trace_powers_to_column5()
        self._play_at(
            max(self._now() + 0.02, tc + 0.08),
            LaggedStart(*[Create(a) for a in self.trace_arrows], lag_ratio=0.16),
            run_time=0.62,
        )
        t5 = self._cue("S04_L2c", ["5", "five"], 0.43)
        t20 = self._cue("S04_L2c", ["20", "twenty"], 0.64)
        self._play_at(
            max(self._now() + 0.02, t5 - 0.04),
            self._bump(self.overlay["powers"][("R", 5, 9)][0], 1.08),
            self._bump(self.tiles[5], 1.10),
            run_time=0.30,
        )
        self._play_at(
            max(self._now() + 0.02, t20 - 0.04),
            self._bump(self.overlay["powers"][("R", 20, 13)][0], 1.08),
            self._bump(self.tiles[20], 1.10),
            run_time=0.30,
        )

        # ---------------- L2d: between them, 22 fives
        td = SEG["S04_L2d"]["start"]
        t22d = self._cue("S04_L2d", ["22", "twenty-two"], 0.36)
        self._play_at(
            max(self._now() + 0.02, td + 0.02),
            self._bump(self.overlay["powers"][("R", 5, 9)][1], 1.14),
            self._bump(self.overlay["powers"][("R", 20, 13)][1], 1.14),
            run_time=0.34,
        )
        self.eq_num = MathTex(r"9 + 13 = 22", font_size=62, color=GOLD).move_to(
            [1.75, -0.75, 0])
        self.eq_fives = caption("fives", size=30, color=ORANGE).next_to(
            self.eq_num, RIGHT, buff=0.22)
        self._reg(self.eq_num, "annot")
        self._reg(self.eq_fives, "annot")
        self._play_at(
            max(self._now() + 0.02, t22d - 0.08),
            FadeIn(self.eq_num, shift=UP * 0.05),
            FadeIn(self.eq_fives, shift=UP * 0.05),
            run_time=0.38,
        )

        # ---------------- L2e: cover the exponent on ten
        te = SEG["S04_L2e"]["start"]
        exp22 = self.overlay["powers"][("L", 10, 22)][1]
        cover_box = RoundedRectangle(
            width=E_EXP * 1.26, height=E_EXP * 1.26,
            corner_radius=0.24 * E_EXP * 1.26,
            stroke_color=GOLD, stroke_width=2.8,
            fill_color=BG, fill_opacity=1.0,
        ).move_to(exp22.get_center())
        cover_q = MathTex("?", font_size=44, color=GOLD).move_to(cover_box)
        self.cover = VGroup(cover_box, cover_q)
        self._reg(self.cover, "badge")
        t_cov = self._cue("S04_L2e", ["covered"], 0.13)
        self._play_at(
            max(self._now() + 0.02, t_cov - 0.06),
            exp22.animate.set_opacity(0.0),
            FadeIn(self.cover, scale=0.7),
            run_time=0.34,
        )
        t10 = self._cue("S04_L2e", ["10"], 0.40)
        self._play_at(
            max(self._now() + 0.02, t10 - 0.05),
            self._bump(self.overlay["powers"][("L", 10, 22)][0], 1.10),
            run_time=0.32,
        )
        # let the viewer predict: gentle pulse of the covered exponent
        t_tell = self._cue("S04_L2e", ["tell"], 0.68)
        self._play_at(
            max(self._now() + 0.02, t_tell - 0.05),
            self._bump(self.cover, 1.16),
            run_time=0.34,
        )

        # ---------------- L2f: uncover 22
        tf2 = SEG["S04_L2f"]["start"]
        self._play_at(
            tf2,
            FadeOut(self.cover),
            *[FadeOut(a) for a in self.trace_arrows],
            exp22.animate.set_opacity(1.0),
            self._bump(self.overlay["powers"][("L", 10, 22)][0], 1.10),
            run_time=0.34,
        )
        self._play_at(
            tf2 + 0.36,
            self._bump(exp22, 1.20),
            run_time=0.34,
        )

        # ---------------- L2g: run the reasoning backwards
        tg = SEG["S04_L2g"]["start"]
        t_back = self._cue("S04_L2g", ["backwards"], 0.62)
        self._play_at(
            max(self._now() + 0.02, t_back - 0.06),
            self._bump(self.eq_num, 1.06),
            run_time=0.32,
        )

        # ---------------- L2h: find two numbers and their sum -> a + b = c
        th = SEG["S04_L2h"]["start"]
        self._play_at(th + 0.02, FadeOut(self.eq_fives), run_time=0.22)
        self.eq_abc = MathTex(r"a + b = c", font_size=66, color=GOLD).move_to(
            self.eq_num.get_center())
        self._reg(self.eq_abc, "annot")
        t_sum = self._cue("S04_L2h", ["sum"], 0.23)
        self._play_at(
            max(self._now() + 0.02, t_sum - 0.28),
            Transform(self.eq_num, self.eq_abc),
            run_time=0.62,
        )
        t_bal = self._cue("S04_L2h", ["balance"], 0.53)
        self._play_at(
            max(self._now() + 0.02, t_bal - 0.06),
            *[self._bump(self.tiles[m], 1.10) for m in (5, 10, 20)],
            run_time=0.38,
        )
        self.col5_caption = caption("three-cell column", size=26, color=GOLD).move_to(
            [COL_X[5], Y0 - 1.06, 0])
        self._reg(self.col5_caption, "annot")
        t_cell = self._cue("S04_L2h", ["three", "cell"], 0.82)
        self._play_at(
            max(self._now() + 0.02, t_cell - 0.06),
            FadeIn(self.col5_caption, shift=UP * 0.04),
            run_time=0.34,
        )

        # ---------------- restore the unassigned board
        t_restore = SEG["S04_L2h"]["end"] + 0.02
        self._play_at(
            t_restore,
            *[FadeOut(m) for m in self.overlay["mobs"]],
            *[FadeOut(r) for r in self.fives_rings.values()],
            FadeOut(self.eq_num),
            FadeOut(self.col5_caption),
            self.chapter04.animate.set_opacity(1.0),
            *[o.animate.set_opacity(1.0) for o in others],
            self.axis_group.animate.set_opacity(1.0),
            run_time=0.46,
        )
        self.overlay = None
        self._check_tiles("board restored")

    def _trace_powers_to_column5(self):
        """Three curved arrows from 5^9, 20^13 and 10^22 to column 5."""
        arrows = []
        specs = [
            (("R", 5, 9), "R", np.array([2.93, 2.12, 0.0]), np.array([-3.08, -1.25, 0.0]), -0.22),
            (("R", 20, 13), "R", np.array([2.93, 1.02, 0.0]), np.array([-3.08, 0.42, 0.0]), -0.18),
            (("L", 10, 22), "L", np.array([-2.95, 0.90, 0.0]), np.array([-3.08, -0.58, 0.0]), 0.75),
        ]
        for key, side, start, end, angle in specs:
            col = BLUE if side == "L" else RIGHT_C
            arr = CurvedArrow(start, end, angle=angle, color=col, stroke_width=3.0,
                              tip_length=0.18, stroke_opacity=0.88)
            self._reg(arr, "annot")
            arrows.append(arr)
        return arrows

    # --------------------------------------------------------------- S04 L3
    def _l3_column7(self):
        t = SEG["S04_L3a"]["start"]
        anims = []
        for k in COL_KEYS:
            for tile in self.col_tiles[k]:
                anims.append(tile.animate.set_opacity(1.0 if k == 7 else 0.20))
            anims.append(self.col_labels[k].animate.set_opacity(1.0 if k == 7 else 0.20))
        anims.append(self.axis_group.animate.set_opacity(0.26))
        anims.append(self.ring7_alpha.animate.set_value(1.0))
        self._play_at(t, *anims, run_time=0.45)
        t7 = self._cue("S04_L3a", ["7", "seven"], 0.64)
        self._play_at(
            max(self._now() + 0.02, t7 - 0.04),
            self._bump(self.tiles[7], 1.12),
            run_time=0.36,
        )

        # L3b: we have seven, fourteen ... and we've run out of room
        seg = "S04_L3b"
        t7b = self._cue(seg, ["7"], 0.26)
        t14b = self._cue(seg, ["14"], 0.46)
        self._play_at(max(self._now() + 0.02, t7b - 0.04),
                      self._bump(self.tiles[7], 1.10), run_time=0.28)
        self._play_at(max(self._now() + 0.02, t14b - 0.04),
                      self._bump(self.tiles[14], 1.10), run_time=0.28)
        t_room = self._cue(seg, ["room"], 0.84)
        dash_rect = RoundedRectangle(width=TILE_S, height=TILE_S,
                                     corner_radius=0.19 * TILE_S,
                                     stroke_color=GOLD, stroke_width=2.0,
                                     fill_opacity=0.0)
        self.empty_cell = DashedVMobject(dash_rect, num_dashes=8, dashed_ratio=0.55)
        self.empty_cell.move_to(col_pos(7, 2))
        self.empty_cell.set_stroke(opacity=0.85)
        self._reg(self.empty_cell, "annot")
        self._play_at(max(self._now() + 0.02, t_room - 0.06),
                      FadeIn(self.empty_cell), run_time=0.34)

        # L3c: twenty-eight is too big
        seg = "S04_L3c"
        t28 = self._cue(seg, ["28"], 0.0)
        self.ghost28 = NumberTile(28, size=TILE_S, state="ghost").move_to(col_pos(7, 2))
        self._reg(self.ghost28, "base")
        self._play_at(
            max(self._now() + 0.02, t28 - 0.02),
            FadeOut(self.empty_cell),
            FadeIn(self.ghost28, scale=0.6, shift=UP * 0.15),
            run_time=0.34,
        )
        self.big_caption = caption("> 22", size=32, color=RIGHT_C).move_to(
            [COL_X[7], LEVEL_Y[2] + 0.68, 0])
        self._reg(self.big_caption, "annot")
        self.slash28 = Line(self.ghost28.get_corner(UL) + RIGHT * 0.08 + DOWN * 0.08,
                            self.ghost28.get_corner(DR) + LEFT * 0.08 + UP * 0.08,
                            stroke_color=RED, stroke_width=4.2, stroke_opacity=0.9)
        self._reg(self.slash28, "annot")
        t_big = self._cue(seg, ["big"], 0.94)
        self._play_at(
            max(self._now() + 0.02, t_big - 0.06),
            Create(self.slash28),
            FadeIn(self.big_caption, shift=UP * 0.05),
            self.ghost28.animate.set_opacity(0.80),
            run_time=0.36,
        )

        # L3d: two e slots on opposite sides; the second turns red "used twice"
        seg = "S04_L3d"
        t_sevens = self._cue(seg, ["sevens"], 0.15)
        self._play_at(
            max(self._now() + 0.02, t_sevens - 0.05),
            self._bump(self.tiles[7], 1.10),
            self._bump(self.tiles[14], 1.10),
            run_time=0.32,
        )
        t_alone = self._cue(seg, ["alone"], 0.55)
        self._play_at(
            max(self._now() + 0.02, t_alone - 0.05),
            self._bump(self.tiles[7], 1.10),
            self._bump(self.tiles[14], 1.10),
            run_time=0.32,
        )
        t_same = self._cue(seg, ["same"], 0.66)
        t_exp = self._cue(seg, ["exponent"], 0.70)
        t_twice = self._cue(seg, ["twice"], 0.88)
        self.eL = self._slot_badge("e")
        self.eL["g"].move_to(badge_pos(7, 0))
        self.eR = self._slot_badge("e")
        self.eR["g"].move_to(badge_pos(7, 1))
        for b in (self.eL, self.eR):
            self._reg(b["g"], "badge")
        self._play_at(max(self._now() + 0.02, t_same - 0.16),
                      FadeIn(self.eL["g"], scale=0.5), run_time=0.28)
        self._play_at(max(self._now() + 0.02, t_exp - 0.04),
                      FadeIn(self.eR["g"], scale=0.5), run_time=0.28)
        self.used_twice = caption("used twice", size=32, color=RIGHT_C).move_to(
            [COL_X[7], -2.82, 0])
        self._reg(self.used_twice, "annot")
        self._play_at(
            max(self._now() + 0.02, t_twice - 0.05),
            self.eR["box"].animate.set_stroke(color=RED, width=3.4).set_fill(
                color="#3A1B17", opacity=1.0),
            self.eR["lab"].animate.set_color("#FFD0C8"),
            FadeIn(self.used_twice, shift=UP * 0.04),
            run_time=0.34,
        )
        self.l3_live = [self.ghost28, self.slash28, self.big_caption,
                        self.eL["g"], self.eR["g"], self.used_twice]

    # --------------------------------------------------------------- S04 L4
    def _l4_question(self):
        t = SEG["S04_L4a"]["start"]
        self._play_at(
            t + 0.02,
            *[FadeOut(o) for o in self.l3_live],
            run_time=0.36,
        )
        t_how = self._cue("S04_L4a", ["how"], 0.0)
        self.question = caption("How many cells to balance an odd factor in one column?",
                                size=36, color=GOLD, weight="BOLD").move_to([0, 2.98, 0])
        if self.question.width > 10.0:
            self.question.scale_to_fit_width(10.0)
            self.question.move_to([0, 2.98, 0])
        self._reg(self.question, "annot")
        self._play_at(
            max(self._now() + 0.02, t_how + 0.02),
            FadeIn(self.question, shift=UP * 0.05),
            run_time=0.42,
        )
        self._wait_to(SEG["S04_L5a"]["start"])

    # --------------------------------------------------------------- S04 L5
    def _l5_rule(self):
        t0 = SEG["S04_L5a"]["start"]
        self.card = RoundedRectangle(width=12.6, height=5.90, corner_radius=0.22,
                                     stroke_color=HAIR, stroke_width=1.6,
                                     fill_color=BG, fill_opacity=0.985).move_to([0, -0.22, 0])
        self.card.set_z_index(1.05, family=True)
        self.card_objs = [self.card]
        board_objs = []
        for k in COL_KEYS:
            board_objs.extend(self.col_tiles[k])
            board_objs.append(self.col_labels[k])
        board_objs.append(self.axis_group)
        self._play_at(
            t0,
            FadeOut(self.question),
            *[o.animate.set_opacity(0.10) for o in board_objs],
            self.ring7_alpha.animate.set_value(0.0),
            FadeIn(self.card),
            run_time=0.42,
        )
        self._l5_board_objs = board_objs

        MINI_BOTTOM = -1.05
        MINI_PITCH = 1.06
        MINI_SIZE = 0.94
        MINI_BADGE = 0.56

        def verdict_y(height):
            top_center = MINI_BOTTOM + (height - 1) * MINI_PITCH
            return top_center + MINI_SIZE / 2 + 0.43

        def cell(x, level):
            c = RoundedRectangle(width=MINI_SIZE, height=MINI_SIZE, corner_radius=0.22,
                                 stroke_color=INK, stroke_width=2.4,
                                 fill_color="#242424", fill_opacity=1.0).move_to(
                [x, MINI_BOTTOM + MINI_PITCH * level, 0])
            c.set_z_index(1.10, family=True)
            return c

        def mini_badge(lbl, side, x, level):
            b = ExpBadge(lbl, side, MINI_BADGE).move_to(
                [x + 0.48, MINI_BOTTOM + MINI_PITCH * level + 0.25, 0])
            b.set_z_index(1.20, family=True)
            return b

        def col_label_txt(txt, x):
            t = caption(txt, size=32, color=MUTED).move_to([x, -1.76, 0])
            t.set_z_index(1.30, family=True)
            return t

        # ---- L5a: one cell gives us nothing to pair it with
        x1 = -3.7
        self.m1_cells = VGroup(*[cell(x1, 0)])
        self.m1_lab = col_label_txt("1 cell", x1)
        self.m1_reason = caption("nothing to pair", size=28, color=MUTED).move_to(
            [x1, -2.46, 0])
        self.m1_reason.set_z_index(1.30, family=True)
        self.m1_x = self._xmark([x1, verdict_y(1), 0], size=0.58)
        self.m1_x.set_z_index(1.30, family=True)
        self.card_objs += [self.m1_cells, self.m1_lab, self.m1_reason, self.m1_x]
        self._play_at(t0 + 0.43,
                      FadeIn(self.m1_cells, scale=0.9),
                      FadeIn(self.m1_lab),
                      run_time=0.28)
        t_nothing = self._cue("S04_L5a", ["nothing"], 0.44)
        self._play_at(max(self._now() + 0.02, t_nothing - 0.05),
                      Create(self.m1_x),
                      FadeIn(self.m1_reason, shift=UP * 0.04),
                      run_time=0.30)

        # ---- L5b: two force a repeat
        t1b = SEG["S04_L5b"]["start"]
        x2 = 0.0
        self.m2_cells = VGroup(*[cell(x2, lv) for lv in (0, 1)])
        self.m2_lab = col_label_txt("2 cells", x2)
        self.m2_eL = mini_badge("e", "L", x2, 0)
        self.m2_eR = mini_badge("e", "R", x2, 1)
        self.m2_x = self._xmark([x2, verdict_y(2), 0], size=0.58)
        self.m2_x.set_z_index(1.30, family=True)
        self.m2_reason = caption("same e, twice", size=28, color=MUTED).move_to(
            [x2, -2.46, 0])
        self.m2_reason.set_z_index(1.30, family=True)
        self.m2_eL.set_opacity(0)
        self.m2_eR.set_opacity(0)
        self.card_objs += [self.m2_cells, self.m2_lab, self.m2_eL, self.m2_eR,
                           self.m2_x, self.m2_reason]
        self._play_at(t1b,
                      FadeIn(self.m2_cells, scale=0.9),
                      FadeIn(self.m2_lab),
                      run_time=0.28)
        self._play_at(t1b + 0.30,
                      self.m2_eL.animate.set_opacity(1.0), run_time=0.18)
        self._play_at(t1b + 0.50,
                      self.m2_eR.animate.set_opacity(1.0), run_time=0.18)
        t_rep = self._cue("S04_L5b", ["repeat"], 0.58)
        self._play_at(max(self._now() + 0.02, t_rep - 0.05),
                      Create(self.m2_x),
                      FadeIn(self.m2_reason, shift=UP * 0.04),
                      run_time=0.30)

        # ---- L5c: at three, we can use our addition trick
        t1c = SEG["S04_L5c"]["start"]
        x3 = 3.7
        self.m3_cells = VGroup(*[cell(x3, lv) for lv in (0, 1, 2)])
        self.m3_lab = col_label_txt("3 cells", x3)
        self.m3_tick = self._tick([x3, verdict_y(3), 0], scale=0.18)
        self.m3_a = mini_badge("a", "L", x3, 0)
        self.m3_b = mini_badge("b", "L", x3, 1)
        self.m3_c = mini_badge("c", "R", x3, 2)
        for b in (self.m3_a, self.m3_b, self.m3_c):
            b.set_opacity(0)
        self.m3_tick.set_z_index(1.30, family=True)
        self.m3_tick.set_opacity(0)
        eq3 = MathTex("a", "+", "b", "=", "c", font_size=54, color=GREEN)
        eq3[1].set_color(MUTED)
        eq3[3].set_color(MUTED)
        eq3.move_to([x3, -2.46, 0])
        eq3.set_z_index(1.30, family=True)
        eq3.set_opacity(0)
        self.card_objs += [self.m3_cells, self.m3_lab, self.m3_tick,
                           self.m3_a, self.m3_b, self.m3_c, eq3]
        self._play_at(t1c,
                      FadeIn(self.m3_cells, scale=0.9),
                      FadeIn(self.m3_lab),
                      run_time=0.34)
        t_three = self._cue("S04_L5c", ["three"], 0.06)
        self._play_at(max(self._now() + 0.02, t_three - 0.05),
                      self.m3_tick.animate.set_opacity(1.0),
                      self.m3_a.animate.set_opacity(1.0),
                      self.m3_b.animate.set_opacity(1.0),
                      self.m3_c.animate.set_opacity(1.0),
                      run_time=0.32)
        t_add = self._cue("S04_L5c", ["addition"], 0.61)
        self._play_at(max(self._now() + 0.02, t_add - 0.06),
                      eq3.animate.set_opacity(1.0),
                      *[self._bump(b, 1.10) for b in (self.m3_a, self.m3_b, self.m3_c)],
                      run_time=0.42)
        self._wait_to(SEG["S04_L6a"]["start"])

    # --------------------------------------------------------------- S04 L6
    def _l6_reveal(self):
        ta = SEG["S04_L6a"]["start"]
        self._play_at(
            ta,
            *[FadeOut(o) for o in self.card_objs],
            *[o.animate.set_opacity(1.0) for o in self._l5_board_objs],
            self.ring7_alpha.animate.set_value(1.0),
            run_time=0.52,
        )

        # ---- L6a: keep the tall columns as bases; everything else -> pool
        seg = "S04_L6a"
        t_tall = self._cue(seg, ["tall"], 0.20)
        self.l6_caption = caption("tall columns stay as bases", size=34,
                                  color=BLUE, weight="BOLD").move_to([-2.4, 2.95, 0])
        self._reg(self.l6_caption, "annot")
        base_nums = [m for k in BASE_COLUMNS for m in ODD_COLUMNS[k]]
        base_tiles = [self.tiles[m] for m in base_nums]
        self._play_at(
            max(self._now() + 0.02, t_tall - 0.08),
            FadeIn(self.l6_caption, shift=UP * 0.05),
            *[Transform(self.tiles[m],
                        NumberTile(m, size=TILE_S, state="base").move_to(
                            col_pos(k, _odd_level(m)[1])))
              for k in (1, 3) for m in ODD_COLUMNS[k]],
            *[self._bump(self.tiles[m], 1.05) for m in ODD_COLUMNS[5]],
            run_time=0.56,
        )
        for m in ODD_COLUMNS[1] + ODD_COLUMNS[3] + ODD_COLUMNS[5]:
            self.tiles[m].set_opacity(1.0)
        t_bases = self._cue(seg, ["bases"], 0.38)
        self._play_at(
            max(self._now() + 0.02, t_bases - 0.05),
            *[self._bump(self.tiles[m], 1.05) for m in base_nums],
            run_time=0.36,
        )

        # pool box appears just before the 11 other tiles fly in
        t_everything = self._cue(seg, ["everything"], 0.66)
        self.pool_box = RoundedRectangle(width=8.0, height=4.55, corner_radius=0.18,
                                         stroke_color=GOLD, stroke_width=2.2,
                                         stroke_opacity=0.55, fill_color="#181613",
                                         fill_opacity=0.55).move_to(
            [POOL_BOX[0], POOL_BOX[1], 0])
        self.pool_label = caption("exponents", size=40, color=GOLD,
                                  weight="BOLD").move_to([POOL_CX, 2.20, 0])
        self.pool_box.set_z_index(Z_BACKDROP, family=True)
        self._reg(self.pool_box, "backdrop")
        self._reg(self.pool_label, "annot")
        self.add(self.pool_box, self.pool_label)
        self.pool_box.set_opacity(0)
        self.pool_label.set_opacity(0)
        leave_labels = [self.col_labels[k] for k in COL_KEYS if k not in BASE_COLUMNS]
        self._play_at(
            max(self._now() + 0.02, t_everything - 0.28),
            self.pool_box.animate.set_opacity(1.0),
            self.pool_label.animate.set_opacity(1.0),
            *[FadeOut(lab) for lab in leave_labels],
            run_time=0.34,
        )
        fly = []
        for m in POOL_INITIAL:
            target = NumberTile(m, size=EXP_S, state="exponent").move_to(pool_pos(m))
            fly.append(Transform(self.tiles[m], target,
                                 path_arc=0.12 if m % 2 else -0.12))
            self._reg(self.tiles[m], "exp")
            k = _odd_level(m)[0]
            self.col_tiles[k] = [tile for tile in self.col_tiles[k]
                                 if tile is not self.tiles[m]]
            self.pool_members.add(m)
            self.ledger.move(m, "pool")
        self._play_at(
            max(self._now() + 0.02, t_everything - 0.02),
            LaggedStart(*fly, lag_ratio=0.07),
            run_time=1.35,
        )
        self._check_tiles("pool complete")

        # ---- L6b: there's our missing seven
        tb = SEG["S04_L6b"]["start"]
        self._play_at(tb + 0.02, FadeOut(self.l6_caption), run_time=0.28)
        t7 = self._cue("S04_L6b", ["7"], 0.58)
        self._play_at(
            max(self._now() + 0.02, t7 - 0.05),
            self._bump(self.tiles[7], 1.18),
            run_time=0.40,
        )

        # ---- L6c: it went upstairs, onto the three
        tc = SEG["S04_L6c"]["start"]
        p0 = pool_pos(7)
        target_badge_pos = badge_pos(3, 0)
        hover = np.array([target_badge_pos[0], 1.45, 0.0])
        path1 = CubicBezier(p0, np.array([0.6, 3.0, 0.0]),
                            np.array([-2.2, 3.0, 0.0]), hover)
        self._play_at(
            max(self._now() + 0.02, tc + 0.04),
            MoveAlongPath(self.tiles[7], path1, rate_func=smooth),
            run_time=0.80,
        )
        badge7_target = ExpBadge("7", "L", BADGE_S).move_to(target_badge_pos)
        badge7_target.set_z_index(Z_EXP, family=True)
        self.ledger.move(7, "badge:3")
        self.pool_members.discard(7)
        self.attached_badges[3] = self.tiles[7]
        self.all_badges.append(self.tiles[7])
        t_three = self._cue("S04_L6c", ["three"], 0.71)
        self._play_at(
            max(self._now() + 0.02, t_three - 0.30),
            Transform(self.tiles[7], badge7_target),
            self._bump(self.tiles[3], 1.08),
            run_time=0.34,
        )
        self._reg(self.tiles[7], "badge")
        self.badge7 = self.tiles[7]
        self._check_tiles("badge 3 <- 7")

        # ---- L6d: 3^7 expands briefly into seven threes
        seg = "S04_L6d"
        t_seventh = self._cue(seg, ["7th"], 0.10)
        self._play_at(
            max(self._now() + 0.02, t_seventh - 0.04),
            self._bump(self.badge7, 1.18),
            self.ring7_alpha.animate.set_value(0.0),
            run_time=0.36,
        )
        self.ring7.clear_updaters()
        n_copies = int(COL3_EXP[3][0])
        if n_copies != 7:
            raise SystemExit("3^7 expansion expects seven copies")
        hdr = MathTex(r"3^7 =", font_size=46, color=INK)
        chips = [FactorChip(3, TEAL, size=0.44, filled=True, text_color=INK)
                 for _ in range(n_copies)]
        expand_row = VGroup(hdr, *chips).arrange(RIGHT, buff=0.16).move_to(
            [-0.30, -2.86, 0])
        self.expand_objs = [hdr, *chips]
        for o in self.expand_objs:
            self._reg(o, "annot")
        t_gives = self._cue(seg, ["gives"], 0.20)
        self._play_at(
            max(self._now() + 0.02, t_gives - 0.08),
            FadeIn(hdr),
            LaggedStart(*[FadeIn(c, scale=0.55) for c in chips], lag_ratio=0.16),
            run_time=1.30,
        )
        self.no7_caption = caption("no factor of 7", size=28, color=GOLD).move_to(
            [3.65, -2.86, 0])
        self._reg(self.no7_caption, "annot")
        t_without = self._cue(seg, ["without"], 0.60)
        self._play_at(
            max(self._now() + 0.02, t_without - 0.08),
            FadeIn(self.no7_caption, shift=UP * 0.04),
            run_time=0.34,
        )
        # clear the brief expansion before L7
        self._play_at(SEG["S04_L6d"]["end"] + 0.03,
                      *[FadeOut(o) for o in self.expand_objs],
                      FadeOut(self.no7_caption),
                      run_time=0.32)
        self._wait_to(SEG["S04_L7a"]["start"])

    # --------------------------------------------------------------- S04 L7
    def _l7_insight(self):
        ta = SEG["S04_L7a"]["start"]
        # "a choice" badge top centre
        pill = RoundedRectangle(width=2.05, height=0.54, corner_radius=0.27,
                                stroke_color=GOLD, stroke_width=1.8,
                                fill_color=BG, fill_opacity=0.85).move_to([0, 3.60, 0])
        txt = caption("a choice", size=27, color=GOLD).move_to(pill)
        self.choice_badge = VGroup(pill, txt)
        self.choice_badge.set_opacity(0.80)
        self._reg(self.choice_badge, "annot")
        self._play_at(ta + 0.06,
                      FadeIn(self.choice_badge, scale=0.85), run_time=0.32)
        t_sevens = self._cue("S04_L7a", ["sevens"], 0.38)
        self._play_at(
            max(self._now() + 0.02, t_sevens - 0.05),
            self._bump(self.badge7, 1.14),
            run_time=0.32,
        )

        # L7b: twenty-one contains a seven too
        seg = "S04_L7b"
        t21 = self._cue(seg, ["21"], 0.0)
        self._play_at(max(self._now() + 0.02, t21 + 0.02),
                      self._bump(self.tiles[21], 1.16), run_time=0.36)
        eq21 = MathTex("21", "=", "3", r"\cdot", "7", font_size=42)
        eq21[0].set_color(INK)
        eq21[1].set_color(MUTED)
        eq21[2].set_color(TEAL)
        eq21[3].set_color(MUTED)
        eq21[4].set_color(GOLD)
        eq21.move_to([pool_pos(21)[0], -1.72, 0])
        self.eq21 = eq21
        self._reg(eq21, "annot")
        t7in = self._cue(seg, ["7"], 0.60)
        self._play_at(max(self._now() + 0.02, t7in - 0.05),
                      FadeIn(eq21, shift=UP * 0.05), run_time=0.34)

        # L7c: but look at what we gain this way (common odd-part brackets)
        tc = SEG["S04_L7c"]["start"]
        self._play_at(tc, FadeOut(eq21), run_time=0.28)

        def bracket(k, color):
            x = COL_X[k] - 0.55
            y_lo = LEVEL_Y[0] - 0.41
            y_hi = LEVEL_Y[2] + 0.74
            pts = [np.array([x + 0.11, y_hi, 0]), np.array([x, y_hi, 0]),
                   np.array([x, y_lo, 0]), np.array([x + 0.11, y_lo, 0])]
            m = VMobject(stroke_color=color, stroke_width=3.2)
            m.set_points_as_corners(pts)
            return m

        self.bracket3 = bracket(3, TEAL)
        self.bracket5 = bracket(5, ORANGE)
        self.chip3 = FactorChip(3, TEAL, size=0.42, filled=True, text_color=INK).move_to(
            [COL_X[3], LEVEL_Y[2] + 0.97, 0])
        self.chip5 = FactorChip(5, ORANGE, size=0.42, filled=True, text_color=INK).move_to(
            [COL_X[5], LEVEL_Y[2] + 0.97, 0])
        for o in (self.bracket3, self.bracket5):
            self._reg(o, "backdrop")
        for o in (self.chip3, self.chip5):
            self._reg(o, "annot")
        self._play_at(
            max(self._now() + 0.02, tc + 0.10),
            Create(self.bracket3), Create(self.bracket5),
            FadeIn(self.chip3, scale=0.7), FadeIn(self.chip5, scale=0.7),
            run_time=0.52,
        )

        # L7d: every base in a column carries the same odd part
        seg = "S04_L7d"
        t_col = self._cue(seg, ["column"], 0.20)
        self.l7_caption = caption("same odd part in every cell", size=34,
                                  color=MUTED).move_to([0, 2.86, 0])
        self._reg(self.l7_caption, "annot")
        self._play_at(
            max(self._now() + 0.02, t_col - 0.18),
            FadeIn(self.l7_caption, shift=UP * 0.05),
            run_time=0.40,
        )
        t_same = self._cue(seg, ["same"], 0.66)
        self._play_at(
            max(self._now() + 0.02, t_same - 0.05),
            self._bump(self.chip3, 1.12),
            self._bump(self.chip5, 1.12),
            run_time=0.36,
        )

        # L7e: match the exponent sums -> the five remaining assignments
        seg = "S04_L7e"
        td = SEG[seg]["start"]
        t18, a18 = self._assign_motion(6, 18, "R", path_arc=-0.26)
        t11, a11 = self._assign_motion(12, 11, "L", path_arc=0.26)
        self._play_at(
            max(self._now() + 0.02, td + 0.02),
            a18, a11,
            run_time=0.52,
        )
        b18, b11 = t18, t11
        self._check_tiles("badges 6 <- 18, 12 <- 11")

        def row_line(prime, pcolor, tokens, colors, y):
            expr, parts = self._expr_parts(tokens, colors, 40)
            expr.move_to([-3.58, y, 0])
            chip = FactorChip(prime, pcolor, size=0.32, filled=True, text_color=INK)
            chip.next_to(expr, LEFT, buff=0.32)
            ck = self._tick(expr.get_right() + RIGHT * 0.42 + UP * 0.01, scale=0.11)
            for o in (expr, chip, ck):
                self._reg(o, "annot")
            return expr, parts, chip, ck

        self.row3 = row_line(3, TEAL, ["7", "+", "11", "=", "18"],
                             [BLUE, MUTED, BLUE, MUTED, RIGHT_C], TALLY_Y3)
        self.row5 = row_line(5, ORANGE, ["9", "+", "13", "=", "22"],
                             [RIGHT_C, MUTED, RIGHT_C, MUTED, BLUE], TALLY_Y5)
        t_sums = self._cue(seg, ["sums"], 0.13)
        self._play_at(
            max(self._now() + 0.02, t_sums - 0.05),
            FadeIn(self.row3[0], shift=UP * 0.04),
            FadeIn(self.row3[2], scale=0.7),
            FadeIn(self.row3[3], scale=0.6),
            self._bump(self.badge7, 1.10),
            self._bump(b18, 1.10),
            self._bump(b11, 1.10),
            run_time=0.40,
        )

        t_and = self._cue(seg, ["and"], 0.28)
        t9, a9 = self._assign_motion(5, 9, "R", path_arc=-0.22)
        t22, a22 = self._assign_motion(10, 22, "L", path_arc=0.22)
        t13, a13 = self._assign_motion(20, 13, "R", path_arc=-0.22)
        self._play_at(
            max(self._now() + 0.02, t_and - 0.04),
            a9, a22, a13,
            run_time=0.68,
        )
        self._check_tiles("badges 5 <- 9, 10 <- 22, 20 <- 13")
        t_entire = self._cue(seg, ["entire"], 0.32)
        self._play_at(
            max(self._now() + 0.02, t_entire - 0.04),
            FadeIn(self.row5[0], shift=UP * 0.04),
            FadeIn(self.row5[2], scale=0.7),
            FadeIn(self.row5[3], scale=0.6),
            self._bump(t9, 1.10),
            self._bump(t22, 1.10),
            self._bump(t13, 1.10),
            run_time=0.42,
        )
        t_cancel = self._cue(seg, ["cancels"], 0.49)
        self._play_at(
            max(self._now() + 0.02, t_cancel - 0.05),
            *[self._bump(b, 1.10) for b in
              (self.badge7, b18, b11, t9, t22, t13)],
            run_time=0.36,
        )

        # fade matching odd factors (sweep over columns 3 and 5)
        t_however = self._cue(seg, ["however"], 0.66)
        self._play_at(
            max(self._now() + 0.02, t_however - 0.04),
            FadeOut(self.l7_caption),
            run_time=0.26,
        )
        sweep = Line([-6.35, -2.35, 0], [-6.35, 2.62, 0], stroke_color=GOLD,
                     stroke_width=2.4, stroke_opacity=0.85)
        self._reg(sweep, "annot")
        self._play_at(
            max(self._now() + 0.02, t_however + 0.08),
            FadeIn(sweep),
            sweep.animate.shift(RIGHT * 1.60),
            run_time=0.44,
        )
        chip3_grey = FactorChip(3, MUTED, size=0.42, filled=False, text_color=MUTED).move_to(
            self.chip3.get_center())
        chip5_grey = FactorChip(5, MUTED, size=0.42, filled=False, text_color=MUTED).move_to(
            self.chip5.get_center())
        self._play_at(
            max(self._now() + 0.02, t_however + 0.50),
            sweep.animate.shift(RIGHT * 1.16),
            Transform(self.chip3, chip3_grey),
            self.bracket3.animate.set_stroke(color=MUTED, opacity=0.8),
            run_time=0.40,
        )
        self._play_at(
            max(self._now() + 0.02, t_however + 0.92),
            sweep.animate.shift(RIGHT * 1.14),
            Transform(self.chip5, chip5_grey),
            self.bracket5.animate.set_stroke(color=MUTED, opacity=0.8),
            run_time=0.38,
        )
        self.l7_cancel_cap = caption("odd parts cancel — all at once", size=36,
                                     color=GOLD, weight="BOLD").move_to([0, 2.86, 0])
        self._reg(self.l7_cancel_cap, "annot")
        self._play_at(
            max(self._now() + 0.02, t_however + 1.30),
            FadeIn(self.l7_cancel_cap, shift=UP * 0.05),
            FadeOut(sweep),
            run_time=0.38,
        )
        remaining = [14, 15, 17, 19, 21]
        self._play_at(
            max(self._now() + 0.02, t_however + 1.72),
            *[self._bump(self.tiles[m], 1.08) for m in remaining],
            run_time=0.32,
        )

        # L7f: all that's left is the twos
        segf = "S04_L7f"
        tf = SEG[segf]["start"]
        self._play_at(
            tf + 0.02,
            FadeOut(self.l7_cancel_cap),
            run_time=0.28,
        )
        twos_txt = caption("only the twos remain", size=40, color=TWOS).move_to(
            [-2.85, TALLY_Y1, 0])
        twos_chip = FactorChip(2, TWOS, size=0.32, filled=True, text_color=INK)
        twos_chip.next_to(twos_txt, LEFT, buff=0.30)
        for o in (twos_chip, twos_txt):
            self._reg(o, "annot")
        self._play_at(
            tf + 0.38,
            FadeIn(twos_chip, scale=0.7),
            FadeIn(twos_txt, shift=UP * 0.05),
            run_time=0.36,
        )
        t_twos = self._cue(segf, ["twos"], 0.72)
        self._play_at(
            max(self._now() + 0.02, t_twos - 0.05),
            self._bump(twos_chip, 1.14),
            self._bump(twos_txt, 1.05),
            run_time=0.32,
        )
        self._wait_to(TOTAL - 0.85)

    # --------------------------------------------------------------- helpers
    def _assign_motion(self, base_num, exp_val, side, path_arc=None):
        """Physical pool -> badge move of token ``exp_val`` onto ``base_num``."""
        m = int(exp_val)
        where = self.ledger.location_of(m)
        if where != "pool":
            raise TileConservationError(
                f"cannot assign exponent {m} to base {base_num}: token is at "
                f"{where!r}, not in the pool"
            )
        tile = self.tiles[m]
        k, j = _odd_level(base_num)
        target = ExpBadge(str(m), side, size=BADGE_S).move_to(badge_pos(k, j))
        target.set_z_index(Z_EXP, family=True)
        if path_arc is None:
            path_arc = 0.22 if m % 2 else -0.22
        self.ledger.move(m, f"badge:{base_num}")
        self.pool_members.discard(m)
        self._reg(tile, "exp")
        self._reg(tile, "badge")
        self.attached_badges[base_num] = tile
        self.all_badges.append(tile)
        return tile, Transform(tile, target, path_arc=path_arc)

    def _final_tile_audit(self):
        self._check_tiles("final")
        locs = self.ledger.locations()
        pool = sorted(n for n, loc in locs.items() if loc == "pool")
        if pool != POOL_FINAL or pool != EXPECTED_POOL_FINAL:
            raise TileConservationError(
                f"final exponent pool is {pool}, expected {EXPECTED_POOL_FINAL}"
            )
        badges = {int(loc.split(":")[1]): n for n, loc in locs.items()
                  if loc.startswith("badge:")}
        expected_badges = {base: exp for base, exp, _ in ALL_ASSIGNMENTS}
        if badges != expected_badges:
            raise TileConservationError(
                f"final exponent badges are {badges}, expected {expected_badges}"
            )
        check_tile_conservation(self.ledger, expected=range(1, N_NUMBERS + 1))
        audit = {
            "ok": True,
            "n": N,
            "N": N_NUMBERS,
            "checks": self._tile_check_count,
            "final_pool": pool,
            "badges": {str(k): v for k, v in sorted(badges.items())},
            "by_location": self.ledger.by_location(),
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(audit, indent=2) + "\n")
        print(f"[S04] FINAL tile audit OK: pool={pool}; badges={badges}")

    def _finish(self):
        self._final_tile_audit()
        self._clear_except(run_time=0.82)
        self._wait_to(TOTAL)
