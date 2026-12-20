#!/usr/bin/env python3
"""S04 preview: "Where did 7 go?".

Continues directly from the approved S03 end state (dimmed equation, prime
tallies, highlighted 7 tile, unanswered "?"), preserves the S01/S02-S03 visual
language and pipeline, and renders every displayed number from the verified
n = 11 data file.  Paint order is enforced on every frame (backdrops < bases <
exponents < annotations) so no exponent is ever hidden behind a base.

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
    ALL_ASSIGNMENTS, ASSIGN_INITIAL, ASSIGN_LATE, ASSIGN_SEVEN,
    EXPECTED_POOL_FINAL, POOL_FINAL, POOL_INITIAL,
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
if POOL_INITIAL != sorted(m for m in EXPS_SOL if m not in (7, 14)):
    raise SystemExit(f"S04 pool plan disagrees with the data: {POOL_INITIAL}")
if POOL_FINAL != EXPECTED_POOL_FINAL:
    raise SystemExit(f"S04 final pool unexpected: {POOL_FINAL}")
if (ASSIGN_INITIAL != [(5, 9, "R"), (20, 13, "R"), (10, 22, "L")]
        or ASSIGN_SEVEN != (3, 7, "L")
        or ASSIGN_LATE != [(6, 18, "R"), (12, 11, "L")]):
    raise SystemExit("S04 assignment beats disagree with tile_plan")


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
# Column 5 base side check matches S03 colours: 22 is LEFT, 9/13 are RIGHT.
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


def stage_pos(m: int):
    if m <= 11:
        return np.array([(m - 6) * 1.16, 0.55, 0.0])
    return np.array([(m - 17) * 1.16, -0.70, 0.0])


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


def tile_center(num: int):
    k, j = _odd_level(num)
    return col_pos(k, j)


class S04Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.ledger = TileLedger(range(1, N_NUMBERS + 1))
        self.pool_members: set[int] = set()
        self._tile_check_count = 0
        self.backdrop_layer = []
        self.base_layer = []
        self.exp_layer = []
        self.annot_layer = []
        self.badge_layer = []
        self.add_updater(lambda _dt: self._enforce_paint_order())
        self._build_echo()
        self._l1_columns()
        self._l2_column5()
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
            re = VGroup(MathTex("".join(right_tokens), font_size=46, color=INK))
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

        self.strip_echo_keep = {m: self.tiles[m] for m in self.tiles}
        # Do not fade the 22 rack tiles here; they become the board tiles.
        self.echo_fade = [o for o in self.echo_fade
                          if all(o is not self.tiles[m] for m in range(1, N_NUMBERS + 1))]
        self._check_tiles("S03 end state")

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

    # --------------------------------------------------------------- S04 L1
    def _l1_columns(self):
        t0 = SEG["S04_L1a"]["start"]
        self.chapter04 = caption("04   ·   WHERE DID 7 GO?", size=23, color=MUTED,
                                 weight="BOLD").to_corner(UL, buff=0.42)
        self._reg(self.chapter04, "annot")

        # S03's equation and tallies dissolve; the 22 rack tiles stay in place,
        # brighten, and breathe together before the sort begins.
        self._play_at(
            t0,
            FadeOut(self.chapter03, shift=LEFT * 0.12),
            FadeIn(self.chapter04, shift=RIGHT * 0.12),
            self.n11_badge.animate.set_opacity(1.0),
            *[FadeOut(o) for o in self.echo_fade],
            *[tile.animate.set_opacity(1.0) for m, tile in self.tiles.items() if m != 7],
            run_time=0.70,
        )
        bobs = [tile.animate(rate_func=there_and_back).shift(UP * 0.13)
                for m, tile in self.tiles.items()]
        self._play_at(t0 + 0.78, LaggedStart(*bobs, lag_ratio=0.055), run_time=1.85)

        # Geometry legend (level axis) appears with the column idea.
        self.level_labels = VGroup()
        for j, y in enumerate(LEVEL_Y):
            self.level_labels.add(MathTex(str(j), font_size=28, color=MUTED).move_to([-6.88, y, 0]))
        axis_line = Line([-6.56, Y0, 0], [-6.56, LEVEL_Y[4], 0], stroke_color=MUTED,
                         stroke_width=1.6, stroke_opacity=0.6)
        ticks = VGroup(*[Line([-6.63, y, 0], [-6.49, y, 0], stroke_color=MUTED,
                              stroke_width=1.6, stroke_opacity=0.6) for y in LEVEL_Y])
        level_cap = caption("level", size=26, color=MUTED).move_to([-6.55, LEVEL_Y[4] + 0.40, 0])
        self.axis_group = VGroup(axis_line, ticks, self.level_labels, level_cap)
        self._reg(self.axis_group, "annot")

        self.col_labels = {}
        self.col_tiles = {k: [] for k in COL_KEYS}
        self.x2_groups = {k: [] for k in COL_KEYS}
        self._flash_labels = []

        # ---------------- L1b: every number = odd part x power of two
        tb = SEG["S04_L1b"]["start"]
        self.tile6 = self.tiles[6]
        center6 = np.array([0.0, 0.55, 0.0])
        # Tile 6 lifts out of the rack and becomes the worked example.
        self._play_at(
            tb + 0.05,
            Transform(self.tile6,
                      NumberTile(6, size=TILE_S, state="neutral").move_to(center6)),
            run_time=0.40,
        )
        p6 = [
            MathTex(t, font_size=64, color=c).move_to([x, -2.10, 0])
            for t, c, x in (
                ("6", INK, -2.55), ("=", MUTED, -1.70), ("3", TEAL, -0.70),
                (r"\times", MUTED, 0.40), ("2^1", TWOS, 1.55),
            )
        ]
        eq6 = VGroup(*p6)
        for idx in (2, 3, 4):
            p6[idx].set_opacity(0)
        ring6 = None
        self._play_at(
            tb + 0.52,
            FadeIn(p6[0]),
            FadeIn(p6[1]),
            run_time=0.34,
        )
        odd_lbl = caption("odd part", size=28, color=MUTED).move_to([-0.70, -2.88, 0])
        pow_lbl = caption("power of two", size=28, color=MUTED).move_to([1.85, -2.88, 0])
        t_odd = self._cue("S04_L1b", ["odd"], 0.42)
        self._play_at(
            max(self._now() + 0.03, t_odd - 0.05),
            self._bump(self.tile6, 1.14),
            p6[2].animate.set_opacity(1.0),
            FadeIn(odd_lbl, shift=UP * 0.05),
            run_time=0.42,
        )
        t_times = self._cue("S04_L1b", ["times"], 0.52)
        self._play_at(
            max(self._now() + 0.03, t_times - 0.05),
            p6[3].animate.set_opacity(1.0),
            p6[4].animate.set_opacity(1.0),
            FadeIn(pow_lbl, shift=UP * 0.05),
            run_time=0.42,
        )
        self.eq6_objs = [eq6, odd_lbl, pow_lbl]

        # ---------------- L1c: the column idea
        tc = SEG["S04_L1c"]["start"]
        self._play_at(
            tc - 0.02,
            *[FadeOut(o) for o in self.eq6_objs],
            Transform(self.tile6,
                      NumberTile(6, size=STRIP_SIZE, state="ticked").move_to(strip_pos(6))),
            FadeIn(self.axis_group),
            run_time=0.40,
        )

        def make_col_label(k):
            lab = MathTex(str(k), font_size=36, color=MUTED).move_to([COL_X[k], Y0 - 0.62, 0])
            return lab

        def move_to_col(m, when, run_time=0.22, fade_prev_x2=True, next_prev_col=None):
            k, j = _odd_level(m)
            target = NumberTile(m, size=TILE_S, state="neutral").move_to(col_pos(k, j))
            anims = [Transform(self.tiles[m], target, path_arc=0.10 if j % 2 else -0.10)]
            if j == 0 and k not in self.col_labels:
                lab = make_col_label(k)
                self.col_labels[k] = lab
                self.col_labels[k].set_z_index(Z_ANNOT, family=True)
                pass  # label is added by its FadeIn
                self._reg(lab, "annot")
                anims.append(FadeIn(lab, scale=0.7))
            self.col_tiles.setdefault(k, []).append(self.tiles[m])
            if j >= 1:
                # transient "x2" between levels, safe while neighbour is empty
                midy = (LEVEL_Y[j - 1] + LEVEL_Y[j]) / 2
                x2 = MathTex(r"\times 2", font_size=28, color=GOLD).move_to(
                    [COL_X[k] + 0.60, midy, 0])
                self._reg(x2, "annot")
                anims.append(FadeIn(x2, scale=0.6))
                self.x2_groups[k].append(x2)
            self._play_at(when, *anims, run_time=run_time)
            return target

        # ---------------- L1d: 1,2,4,8,16 (ASR offsets in seconds)
        seg = "S04_L1d"
        for m, off in ((1, 0.00), (2, 0.20), (4, 0.48), (8, 0.78), (16, 1.10)):
            when = SEG[seg]["start"] + off - 0.02
            k = 1
            j = _odd_level(m)[1]
            anims = [Transform(self.tiles[m],
                               NumberTile(m, size=TILE_S, state="neutral")
                               .move_to(col_pos(k, j)),
                               path_arc=0.10 if j % 2 else -0.10)]
            if j == 0:
                lab = make_col_label(k)
                self.col_labels[k] = lab
                pass  # label is added by its FadeIn
                self._reg(lab, "annot")
                anims.append(FadeIn(lab, scale=0.7))
            self.col_tiles[k].append(self.tiles[m])
            if j >= 1:
                midy = (LEVEL_Y[j - 1] + LEVEL_Y[j]) / 2
                x2 = MathTex(r"\times 2", font_size=28, color=GOLD).move_to(
                    [COL_X[k] + 0.60, midy, 0])
                self._reg(x2, "annot")
                anims.append(FadeIn(x2, scale=0.6))
                self.x2_groups[k].append(x2)
            self._play_at(when, *anims, run_time=0.20)

        # ---------------- L1e: 3,6,12
        def move_chain(seg_id, k, members, offsets, start_prefix_x2=None):
            for idx, (m, off) in enumerate(zip(members, offsets)):
                j = _odd_level(m)[1]
                anims = [Transform(self.tiles[m],
                                   NumberTile(m, size=TILE_S, state="neutral")
                                   .move_to(col_pos(k, j)),
                                   path_arc=0.10 if j % 2 else -0.10)]
                if j == 0:
                    lab = make_col_label(k)
                    self.col_labels[k] = lab
                    pass  # label is added by its FadeIn
                    self._reg(lab, "annot")
                    anims.append(FadeIn(lab, scale=0.7))
                self.col_tiles[k].append(self.tiles[m])
                if j >= 1:
                    midy = (LEVEL_Y[j - 1] + LEVEL_Y[j]) / 2
                    x2 = MathTex(r"\times 2", font_size=28, color=GOLD).move_to(
                        [COL_X[k] + 0.60, midy, 0])
                    self._reg(x2, "annot")
                    anims.append(FadeIn(x2, scale=0.6))
                    self.x2_groups[k].append(x2)
                if idx == 0 and start_prefix_x2:
                    anims += [FadeOut(x) for x in self.x2_groups[start_prefix_x2]]
                self._play_at(SEG[seg_id]["start"] + off - 0.01, *anims, run_time=0.20)

        move_chain("S04_L1e", 3, (3, 6, 12), (0.0, 0.22, 0.62), start_prefix_x2=1)
        move_chain("S04_L1f", 5, (5, 10, 20), (0.0, 0.28, 0.60), start_prefix_x2=3)

        # L1g ("seven, fourteen") ASR merged the words; use measured fractions.
        for idx, (m, frac) in enumerate(((7, 0.04), (14, 0.62))):
            k = 7
            j = _odd_level(m)[1]
            anims = [Transform(self.tiles[m],
                               NumberTile(m, size=TILE_S, state="neutral")
                               .move_to(col_pos(k, j)),
                               path_arc=0.10 if j % 2 else -0.10)]
            if idx == 0:
                anims += [FadeOut(x) for x in self.x2_groups[5]]
            if j == 0:
                lab = make_col_label(k)
                self.col_labels[k] = lab
                pass  # label is added by its FadeIn
                self._reg(lab, "annot")
                anims.append(FadeIn(lab, scale=0.7))
            self.col_tiles[k].append(self.tiles[m])
            if j >= 1:
                midy = (LEVEL_Y[j - 1] + LEVEL_Y[j]) / 2
                x2 = MathTex(r"\times 2", font_size=28, color=GOLD).move_to(
                    [COL_X[k] + 0.60, midy, 0])
                self._reg(x2, "annot")
                anims.append(FadeIn(x2, scale=0.6))
                self.x2_groups[k].append(x2)
            self._play_at(self._frac("S04_L1g", frac), *anims, run_time=0.20)

        for idx, (m, frac) in enumerate(((9, 0.04), (18, 0.60))):
            k = 9
            j = _odd_level(m)[1]
            anims = [Transform(self.tiles[m],
                               NumberTile(m, size=TILE_S, state="neutral")
                               .move_to(col_pos(k, j)),
                               path_arc=0.10 if j % 2 else -0.10)]
            if idx == 0:
                anims += [FadeOut(x) for x in self.x2_groups[7]]
            if j == 0:
                lab = make_col_label(k)
                self.col_labels[k] = lab
                pass  # label is added by its FadeIn
                self._reg(lab, "annot")
                anims.append(FadeIn(lab, scale=0.7))
            self.col_tiles[k].append(self.tiles[m])
            if j >= 1:
                midy = (LEVEL_Y[j - 1] + LEVEL_Y[j]) / 2
                x2 = MathTex(r"\times 2", font_size=28, color=GOLD).move_to(
                    [COL_X[k] + 0.60, midy, 0])
                self._reg(x2, "annot")
                anims.append(FadeIn(x2, scale=0.6))
                self.x2_groups[k].append(x2)
            self._play_at(self._frac("S04_L1h", frac), *anims, run_time=0.20)

        # ---------------- L1i: the remaining columns organise themselves
        ti = SEG["S04_L1i"]["start"]
        cascade = []
        for m in (11, 22, 13, 15, 17, 19, 21):
            k, j = _odd_level(m)
            target = NumberTile(m, size=TILE_S, state="neutral").move_to(col_pos(k, j))
            anims = [Transform(self.tiles[m], target, path_arc=0.10 if m % 2 else -0.10)]
            if j == 0:
                lab = make_col_label(k)
                self.col_labels[k] = lab
                pass  # label is added by its FadeIn
                self._reg(lab, "annot")
                anims.append(FadeIn(lab, scale=0.7))
            self.col_tiles.setdefault(k, []).append(self.tiles[m])
            cascade.append(AnimationGroup(*anims))
        self._play_at(ti + 0.02,
                      *[FadeOut(x) for x in self.x2_groups[9]],
                      LaggedStart(*cascade, lag_ratio=0.09),
                      run_time=1.50)
        # "all by itself" — the lone 21 gets its quiet accent.
        t21 = self._cue("S04_L1i", ["21", "twenty-one"], 0.38)
        self._play_at(
            max(self._now() + 0.05, t21 + 0.18),
            self._bump(self.tiles[21], 1.14),
            Indicate(self.col_labels[21], color=GOLD, scale_factor=1.22),
            run_time=0.48,
        )
        self.l1_caption = caption("bottom row: odd part   ·   one step up: ×2",
                                  size=33, color=MUTED).move_to([0, -2.86, 0])
        self._reg(self.l1_caption, "annot")
        self._play_at(
            max(self._now() + 0.05, self._cue("S04_L1i", ["itself"], 0.74) - 0.1),
            FadeIn(self.l1_caption, shift=UP * 0.05),
            run_time=0.45,
        )
        self.attached_badges = {}
        self.all_badges = []
        self.col_tiles = {k: [self.tiles[m] for m in ODD_COLUMNS[k]] for k in COL_KEYS}

    # --------------------------------------------------------------- S04 L2
    def _dim_columns_except(self, keep, op=0.22, run_time=0.42):
        anims = []
        for k in COL_KEYS:
            for tile in self.col_tiles[k]:
                anims.append(tile.animate.set_opacity(1.0 if k == keep else op))
            anims.append(self.col_labels[k].animate.set_opacity(1.0 if k == keep else op))
        anims.append(self.axis_group.animate.set_opacity(0.32 if keep else 0.28))
        self.axis_group.set_opacity(1.0)  # parent group opacity, children animate
        for base_num, badge in getattr(self, "attached_badges", {}).items():
            k, _ = _odd_level(base_num)
            anims.append(badge.animate.set_opacity(1.0 if k == keep else op))
        self._play(*anims, run_time=run_time)

    def _restore_board(self, run_time=0.45):
        anims = []
        for k in COL_KEYS:
            for tile in self.col_tiles[k]:
                anims.append(tile.animate.set_opacity(1.0))
            anims.append(self.col_labels[k].animate.set_opacity(1.0))
        anims.append(self.axis_group.animate.set_opacity(1.0))
        for base_num, badge in getattr(self, "attached_badges", {}).items():
            anims.append(badge.animate.set_opacity(1.0))
        self._play(*anims, run_time=run_time)

    def _assign_motion(self, base_num, exp_val, side, path_arc=None):
        """Build the physical pool -> badge move of token ``exp_val`` onto ``base_num``."""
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
        self.attached_badges[base_num] = tile
        self.all_badges.append(tile)
        return tile, Transform(tile, target, path_arc=path_arc)

    def _add_badge(self, base_num, exp_val, side, when, run_time=0.36, pulse_tile=False):
        """Move the SAME token from the exponent pool onto a base's badge slot."""
        tile, anim = self._assign_motion(base_num, exp_val, side)
        anims = [anim]
        if pulse_tile:
            anims.append(self._bump(self.tiles[base_num], 1.08))
        self._play_at(when, *anims, run_time=run_time)
        self._check_tiles(f"badge {base_num} <- {int(exp_val)}")
        return tile

    def _l2_column5(self):
        t = SEG["S04_L2a"]["start"]
        self.focus5 = VMobject()

        # The exponent pool exists BEFORE the first exponent is assigned, so
        # every assignment is a physical move of the SAME token out of it.
        # The nine exponents that are not in column 7 leave their columns and
        # gather here; 7 and 14 stay in column 7 for the L3 obstruction beat.
        self.pool_box = RoundedRectangle(width=8.0, height=4.55, corner_radius=0.18,
                                         stroke_color=GOLD, stroke_width=2.2,
                                         stroke_opacity=0.55, fill_color="#181613",
                                         fill_opacity=0.55).move_to([POOL_BOX[0], POOL_BOX[1], 0])
        self.pool_label = caption("exponents", size=40, color=GOLD,
                                  weight="BOLD").move_to([POOL_CX, 2.20, 0])
        self.pool_box.set_z_index(Z_BACKDROP, family=True)
        self._reg(self.pool_box, "backdrop")
        self._reg(self.pool_label, "annot")
        self.add(self.pool_box, self.pool_label)
        self.pool_box.set_opacity(0)
        self.pool_label.set_opacity(0)

        fly = []
        for m in POOL_INITIAL:
            target = NumberTile(m, size=EXP_S, state="exponent").move_to(pool_pos(m))
            target.set_opacity(0.55)
            fly.append(Transform(self.tiles[m], target,
                                 path_arc=0.12 if m % 2 else -0.12))
            self.exp_layer.append(self.tiles[m])
            k = _odd_level(m)[0]
            self.col_tiles[k] = [tile for tile in self.col_tiles[k]
                                 if tile is not self.tiles[m]]
            self.pool_members.add(m)
            self.ledger.move(m, "pool")

        self._play_at(
            t,
            FadeOut(self.l1_caption),
            *[tile.animate.set_opacity(0.22) for k in COL_KEYS if k != 5
              for tile in self.col_tiles[k]],
            *[self.col_labels[k].animate.set_opacity(0.22) for k in COL_KEYS if k != 5],
            self.axis_group.animate.set_opacity(0.28),
            self.ring7_alpha.animate.set_value(0.22),
            self.pool_box.animate.set_opacity(1.0),
            self.pool_label.animate.set_opacity(1.0),
            run_time=0.35,
        )
        t_cf = self._cue("S04_L2a", ["column", "5", "five"], 0.45)
        self._play_at(
            max(self._now() + 0.02, t_cf - 0.06),
            LaggedStart(*fly, lag_ratio=0.10),
            *[self._bump(self.tiles[m], 1.05) for m in (5, 10, 20)],
            run_time=1.30,
        )
        self._check_tiles("pool formed")

        # L2b: 5, 10, 20 are bases
        seg = "S04_L2b"
        for m, frac in ((5, 0.26), (10, 0.48), (20, 0.58)):
            when = self._frac(seg, frac)
            self._play_at(
                max(self._now() + 0.04, when - 0.04),
                self._bump(self.tiles[m], 1.08),
                run_time=0.28,
            )
        t_bases = self._cue(seg, ["bases"], 0.80)
        self._play_at(
            max(self._now() + 0.03, t_bases - 0.08),
            *[Transform(self.tiles[m],
                        NumberTile(m, size=TILE_S, state="base").move_to(col_pos(5, j)))
              for m, j in ((5, 0), (10, 1), (20, 2))],
            run_time=0.55,
        )
        # keep opacity and z-order after style change
        for m in (5, 10, 20):
            self.tiles[m].set_opacity(1.0)

        # L2c: one shared factor 5
        seg = "S04_L2c"
        for i, m in enumerate((5, 10, 20)):
            when = self._frac(seg, 0.0 + 0.19 * i)
            self._play_at(
                max(self._now() + 0.03, when),
                self._bump(self.tiles[m], 1.06),
                run_time=0.26,
            )
        self.brace5 = Brace(VGroup(*self.col_tiles[5]), LEFT, buff=0.12, color=ORANGE)
        self.brace5.set_stroke(width=2.6)
        self.brace5.set_z_index(Z_BACKDROP, family=True)
        self.label5 = caption("one 5 in each", size=29, color=ORANGE).move_to(
            [COL_X[5], LEVEL_Y[2] + 0.94, 0])
        self._reg(self.brace5, "backdrop")
        self._reg(self.label5, "annot")
        t_one5 = self._cue(seg, ["one"], 0.65)
        self._play_at(
            max(self._now() + 0.03, t_one5),
            Create(self.brace5),
            FadeIn(self.label5, shift=UP * 0.05),
            run_time=0.45,
        )

        # L2d: attach 9 (R) on 5 and 13 (R) on 20
        seg = "S04_L2d"
        t5 = self._cue(seg, ["5", "five"], 0.0)
        self._play_at(t5, self._bump(self.tiles[5], 1.10),
                      run_time=0.28)
        t9 = self._cue(seg, ["9th", "ninth"], 0.16)
        self._add_badge(5, "9", "R", max(self._now() + 0.03, t9 - 0.04), run_time=0.30)
        t20 = self._cue(seg, ["20", "twenty"], 0.40)
        self._play_at(max(self._now() + 0.03, t20 - 0.04),
                      self._bump(self.tiles[20], 1.08),
                      run_time=0.28)
        t13 = self._cue(seg, ["13th", "thirteenth"], 0.55)
        self._add_badge(20, "13", "R", max(self._now() + 0.03, t13 - 0.04), run_time=0.30)
        t_right = self._cue(seg, ["right"], 0.87)
        self._play_at(max(self._now() + 0.03, t_right - 0.05),
                      self._bump(self.attached_badges[5], 1.12),
                      self._bump(self.attached_badges[20], 1.12),
                      run_time=0.32)

        # L2e: attach 22 (L) on 10
        seg = "S04_L2e"
        t10 = self._cue(seg, ["10", "ten"], 0.0)
        self._play_at(t10, self._bump(self.tiles[10], 1.10),
                      run_time=0.28)
        t22 = self._cue(seg, ["22nd", "twenty-second"], 0.19)
        self._add_badge(10, "22", "L", max(self._now() + 0.03, t22 - 0.04), run_time=0.30)
        t_left = self._cue(seg, ["left"], 0.77)
        self._play_at(max(self._now() + 0.03, t_left - 0.05),
                      self._bump(self.attached_badges[10], 1.12),
                      run_time=0.32)

        # L2f: prime accounting 9 + 13 = 22
        seg = "S04_L2f"
        expr, parts = self._expr_parts(["9", "+", "13", "=", "22"],
                                       [RIGHT_C, MUTED, RIGHT_C, MUTED, BLUE], 44)
        expr.move_to([-2.55, -2.98, 0])
        chip = FactorChip(5, ORANGE, size=0.34, filled=True, text_color=INK)
        chip.next_to(expr, LEFT, buff=0.34)
        check = self._tick(expr.get_right() + RIGHT * 0.42 + UP * 0.01, scale=0.13)
        self._reg(expr, "annot")
        self._reg(chip, "annot")
        self._reg(check, "annot")
        t_fives = self._cue(seg, ["fives"], 0.05)
        self._play_at(
            max(self._now() + 0.05, t_fives),
            Indicate(self.label5, color=GOLD, scale_factor=1.10),
            FadeIn(chip, shift=RIGHT * 0.06),
            run_time=0.32,
        )
        t9e = self._cue(seg, ["9"], 0.44)
        self._play_at(
            max(self._now() + 0.03, t9e - 0.04),
            FadeIn(parts[0], shift=UP * 0.05),
            self._bump(self.attached_badges[5], 1.12),
            run_time=0.26,
        )
        t_plus = self._cue(seg, ["plus"], 0.56)
        self._play_at(
            max(self._now() + 0.03, t_plus - 0.05),
            FadeIn(parts[1]),
            FadeIn(parts[2]),
            self._bump(self.attached_badges[20], 1.12),
            run_time=0.28,
        )
        t_eq = self._cue(seg, ["equals"], 0.72)
        self._play_at(max(self._now() + 0.03, t_eq - 0.05),
                      FadeIn(parts[3]), run_time=0.20)
        t22e = self._cue(seg, ["22"], 0.82)
        self._play_at(
            max(self._now() + 0.03, t22e - 0.05),
            FadeIn(parts[4]),
            FadeIn(check, scale=0.65),
            self._bump(self.attached_badges[10], 1.12),
            run_time=0.34,
        )
        # (other columns are dimmed; the orange brace and label carry the focus)
        self.focus5 = VMobject()
        self.l2_extra = [expr, chip, check, self.brace5, self.label5]

    def _replace_last_badge(self, base_num, new_badge):
        """Register a badge that was already faded in directly."""
        new_badge.set_z_index(Z_EXP, family=True)
        self.add(new_badge)
        self._reg(new_badge, "exp")
        self.attached_badges[base_num] = new_badge
        self.all_badges.append(new_badge)

    # --------------------------------------------------------------- S04 L3
    def _l3_column7(self):
        t = SEG["S04_L3a"]["start"]
        # dim everything except column 7; bring the gold ring back
        anims = [FadeOut(o) for o in self.l2_extra]
        for k in COL_KEYS:
            for tile in self.col_tiles[k]:
                anims.append(tile.animate.set_opacity(1.0 if k == 7 else 0.20))
            anims.append(self.col_labels[k].animate.set_opacity(1.0 if k == 7 else 0.20))
        anims.append(self.axis_group.animate.set_opacity(0.26))
        for base_num, badge in self.attached_badges.items():
            k, _ = _odd_level(base_num)
            anims.append(badge.animate.set_opacity(1.0 if k == 7 else 0.20))
        for m in sorted(self.pool_members):
            anims.append(self.tiles[m].animate.set_opacity(0.20))
        anims.append(self.pool_box.animate.set_opacity(0.28))
        anims.append(self.pool_label.animate.set_opacity(0.22))
        anims.append(self.ring7_alpha.animate.set_value(1.0))
        self._play_at(t, *anims, run_time=0.45)

        t7 = self._cue("S04_L3a", ["7", "seven"], 0.70)
        self._play_at(
            max(self._now() + 0.05, t7 - 0.05),
            self._bump(self.tiles[7], 1.12),
            run_time=0.42,
        )

        # L3b: only 7 and 14; 28 is too big
        seg = "S04_L3b"
        t7b = self._cue(seg, ["7"], 0.22)
        self._play_at(max(self._now() + 0.05, t7b - 0.04),
                      self._bump(self.tiles[7], 1.10),
                      run_time=0.26)
        t14b = self._cue(seg, ["14"], 0.38)
        self._play_at(max(self._now() + 0.03, t14b - 0.04),
                      self._bump(self.tiles[14], 1.10),
                      run_time=0.26)
        t28 = self._cue(seg, ["28", "twenty-eight"], 0.61)
        self.ghost28 = NumberTile(28, size=TILE_S, state="ghost").move_to(col_pos(7, 2))
        self._reg(self.ghost28, "base")
        self.ghost_pos = col_pos(7, 2)
        self._play_at(max(self._now() + 0.03, t28 - 0.06),
                      FadeIn(self.ghost28, scale=0.52, shift=UP * 0.20),
                      run_time=0.38)
        self.big_caption = caption("> 22", size=32, color=RIGHT_C).move_to(
            [COL_X[7], LEVEL_Y[2] + 0.68, 0])
        self._reg(self.big_caption, "annot")
        t_big = self._cue(seg, ["big"], 0.86)
        self.slash28 = Line(self.ghost28.get_corner(UL) + RIGHT * 0.08 + DOWN * 0.08,
                            self.ghost28.get_corner(DR) + LEFT * 0.08 + UP * 0.08,
                            stroke_color=RED, stroke_width=4.2, stroke_opacity=0.9)
        self._reg(self.slash28, "annot")
        self._play_at(
            max(self._now() + 0.03, t_big - 0.06),
            Create(self.slash28),
            FadeIn(self.big_caption, shift=UP * 0.05),
            self.ghost28.animate.set_opacity(0.80),
            run_time=0.36,
        )

        # L3c: two cells would need the same exponent on opposite sides
        seg = "S04_L3c"
        t_inside = self._cue(seg, ["inside"], 0.32)
        self.l3_cap1 = caption("inside column 7, the two exponents must match",
                               size=32, color=MUTED).move_to([-0.4, -2.76, 0])
        self._reg(self.l3_cap1, "annot")
        self._play_at(max(self._now() + 0.05, t_inside - 0.05),
                      FadeIn(self.l3_cap1, shift=UP * 0.04),
                      run_time=0.38)
        t7c = self._cue(seg, ["7"], 0.40)
        self._play_at(max(self._now() + 0.03, t7c - 0.04),
                      self._bump(self.tiles[7], 1.09),
                      run_time=0.24)
        t14c = self._cue(seg, ["14"], 0.46)
        self._play_at(max(self._now() + 0.03, t14c - 0.04),
                      self._bump(self.tiles[14], 1.09),
                      run_time=0.24)
        t_same = self._cue(seg, ["same"], 0.62)
        self.eL = ExpBadge("e", "L", BADGE_S).move_to(badge_pos(7, 0))
        self._reg(self.eL, "exp")
        self._reg(self.eL, "badge")
        self._play_at(max(self._now() + 0.03, t_same - 0.05),
                      FadeIn(self.eL, scale=0.45), run_time=0.30)
        t_opp = self._cue(seg, ["opposite"], 0.82)
        self.eR = ExpBadge("e", "R", BADGE_S).move_to(badge_pos(7, 1))
        self._reg(self.eR, "exp")
        self._reg(self.eR, "badge")
        self._play_at(max(self._now() + 0.03, t_opp - 0.05),
                      FadeIn(self.eR, scale=0.45), run_time=0.30)

        # L3d: can't use a number twice
        seg = "S04_L3d"
        t_cant = self._cue(seg, ["can't", "cant"], 0.10)
        self.x_eR = self._xmark(badge_pos(7, 1), size=0.50, color=RED, width=4.4)
        self._reg(self.x_eR, "annot")
        self._play_at(max(self._now() + 0.03, t_cant - 0.04),
                      Create(self.x_eR), run_time=0.28)
        t_twice = self._cue(seg, ["twice"], 0.62)
        self.l3_cap2 = caption("but one number cannot be used twice",
                               size=34, color=RIGHT_C).move_to([-0.4, -3.26, 0])
        self._reg(self.l3_cap2, "annot")
        self._play_at(max(self._now() + 0.03, t_twice - 0.05),
                      FadeIn(self.l3_cap2, shift=UP * 0.04),
                      self._bump(self.eL, 1.12),
                      self._bump(self.eR, 1.12),
                      run_time=0.36)
        self.l3_objs = [self.ghost28, self.slash28, self.big_caption,
                        self.eL, self.eR, self.x_eR, self.l3_cap1, self.l3_cap2]
        self.l3_live = [self.ghost28, self.slash28, self.big_caption,
                        self.eL, self.eR, self.x_eR]

    # --------------------------------------------------------------- S04 L4
    def _l4_question(self):
        t = SEG["S04_L4a"]["start"]
        self._play_at(t + 0.02,
                      FadeOut(self.l3_cap1), FadeOut(self.l3_cap2),
                      run_time=0.35)
        t_how = self._cue("S04_L4a", ["how"], 0.34)
        self.question = caption("How many cells to balance a column?",
                                size=40, color=GOLD, weight="BOLD").move_to([-0.35, 3.12, 0])
        if self.question.width > 8.6:
            self.question.scale_to_fit_width(8.6)
        self._reg(self.question, "annot")
        self._play_at(max(self._now() + 0.05, t_how - 0.06),
                      FadeIn(self.question, shift=UP * 0.05),
                      run_time=0.45)
        self._wait_to(SEG["S04_L5a"]["start"])

    # --------------------------------------------------------------- S04 L5
    def _l5_rule(self):
        t0 = SEG["S04_L5a"]["start"]
        # Dark card isolates the rule discovery from the dimmed board.
        self.card = RoundedRectangle(width=12.6, height=5.90, corner_radius=0.22,
                                     stroke_color=HAIR, stroke_width=1.6,
                                     fill_color=BG, fill_opacity=0.985).move_to([0, -0.22, 0])
        self.card.set_z_index(1.05, family=True)
        self.card_objs = [self.card]
        # dim/fade the board behind the card
        board_objs = []
        for k in COL_KEYS:
            board_objs.extend(self.col_tiles[k])
            board_objs.append(self.col_labels[k])
        board_objs.append(self.axis_group)
        board_objs.extend(self.all_badges)
        board_objs.extend([self.pool_box, self.pool_label])
        board_objs.extend(self.tiles[m] for m in sorted(self.pool_members))
        self._play_at(
            t0,
            FadeOut(self.question),
            *[FadeOut(o) for o in self.l3_live],
            *[o.animate.set_opacity(0.10) for o in board_objs],
            self.ring7_alpha.animate.set_value(0.10),
            FadeIn(self.card),
            run_time=0.42,
        )

        MINI_BOTTOM = -1.05
        MINI_PITCH = 1.06
        MINI_SIZE = 0.94
        MINI_BADGE = 0.56

        def verdict_y(height):
            top_center = MINI_BOTTOM + (height - 1) * MINI_PITCH
            return top_center + MINI_SIZE / 2 + 0.43

        # helper to build a blank mini cell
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

        self._mini_cell = cell
        self._mini_badge = mini_badge

        # ---- L5a: one cell is hopeless
        x1 = -3.7
        self.m1_cells = VGroup(*[cell(x1, 0)])
        self.m1_lab = col_label_txt("1 cell", x1)
        self.m1_reason = caption("needs exponent 0", size=28, color=MUTED).move_to(
            [x1, -2.46, 0])
        self.m1_x = self._xmark([x1, verdict_y(1), 0], size=0.58)
        self.m1_x.set_z_index(1.30, family=True)
        self.m1_reason.set_z_index(1.30, family=True)
        self.card_objs += [self.m1_cells, self.m1_lab, self.m1_reason, self.m1_x]
        self._play_at(t0 + 0.43,
                      FadeIn(self.m1_cells, scale=0.9),
                      FadeIn(self.m1_lab),
                      run_time=0.28)
        t_hop = self._cue("S04_L5a", ["hopeless"], 0.50)
        self._play_at(max(self._now() + 0.03, t_hop - 0.05),
                      Create(self.m1_x),
                      FadeIn(self.m1_reason, shift=UP * 0.04),
                      run_time=0.32)

        # ---- L5b: two cells force a repeated exponent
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
                      run_time=0.34)
        t_a = self._cue("S04_L5b", ["a"], 0.34)
        self._play_at(max(self._now() + 0.03, t_a - 0.04),
                      self.m2_eL.animate.set_opacity(1.0), run_time=0.22)
        t_rep = self._cue("S04_L5b", ["repeated"], 0.52)
        self._play_at(max(self._now() + 0.03, t_rep - 0.04),
                      self.m2_eR.animate.set_opacity(1.0), run_time=0.22)
        t_exp = self._cue("S04_L5b", ["exponent"], 0.68)
        self._play_at(max(self._now() + 0.03, t_exp - 0.05),
                      Create(self.m2_x),
                      FadeIn(self.m2_reason, shift=UP * 0.04),
                      run_time=0.32)

        # ---- L5c: three cells are enough
        t1c = SEG["S04_L5c"]["start"]
        x3 = 3.7
        self.m3_cells = VGroup(*[cell(x3, lv) for lv in (0, 1, 2)])
        self.m3_lab = col_label_txt("3 cells", x3)
        self.m3_tick = self._tick([x3, verdict_y(3), 0], scale=0.18)
        self.m3_a = mini_badge("a", "L", x3, 0)
        self.m3_b = mini_badge("b", "L", x3, 1)
        self.m3_c = mini_badge("c", "R", x3, 2)
        self.m3_a.set_opacity(0)
        self.m3_b.set_opacity(0)
        self.m3_c.set_opacity(0)
        self.m3_tick.set_z_index(1.30, family=True)
        self.m3_tick.set_opacity(0)
        eq3, p3 = self._expr_parts(["a", "+", "b", "=", "c"],
                                   [BLUE, MUTED, BLUE, MUTED, RIGHT_C], 54)
        eq3.move_to([x3, -2.46, 0])
        eq3.set_z_index(1.30, family=True)
        for p in p3:
            p.set_opacity(0)
        self.card_objs += [self.m3_cells, self.m3_lab, self.m3_tick,
                           self.m3_a, self.m3_b, self.m3_c, eq3]
        self._play_at(t1c,
                      FadeIn(self.m3_cells, scale=0.9),
                      FadeIn(self.m3_lab),
                      run_time=0.38)
        t_enough = self._cue("S04_L5c", ["enough"], 0.13)
        self._play_at(max(self._now() + 0.03, t_enough - 0.05),
                      self.m3_tick.animate.set_opacity(1.0), run_time=0.26)
        t_a3 = self._cue("S04_L5c", ["a"], 0.26)
        self._play_at(max(self._now() + 0.03, t_a3 - 0.04),
                      self.m3_a.animate.set_opacity(1.0),
                      p3[0].animate.set_opacity(1.0),
                      p3[1].animate.set_opacity(1.0),
                      run_time=0.20)
        t_b3 = self._cue("S04_L5c", ["b"], 0.32)
        self._play_at(max(self._now() + 0.03, t_b3 - 0.04),
                      self.m3_b.animate.set_opacity(1.0),
                      p3[2].animate.set_opacity(1.0),
                      run_time=0.20)
        t_eq3 = self._cue("S04_L5c", ["equals"], 0.35)
        self._play_at(max(self._now() + 0.03, t_eq3 - 0.04),
                      p3[3].animate.set_opacity(1.0), run_time=0.18)
        t_c3 = self._cue("S04_L5c", ["c"], 0.41)
        self._play_at(max(self._now() + 0.03, t_c3 - 0.04),
                      self.m3_c.animate.set_opacity(1.0),
                      p3[4].animate.set_opacity(1.0),
                      run_time=0.20)
        t_two = self._cue("S04_L5c", ["two"], 0.56)
        self._play_at(max(self._now() + 0.03, t_two - 0.05),
                      self._bump(self.m3_a, 1.12),
                      self._bump(self.m3_b, 1.12),
                      Indicate(p3[0], color=GOLD, scale_factor=1.10),
                      Indicate(p3[2], color=GOLD, scale_factor=1.10),
                      run_time=0.32)
        t_sum = self._cue("S04_L5c", ["sum"], 0.83)
        self._play_at(max(self._now() + 0.03, t_sum - 0.05),
                      self._bump(self.m3_c, 1.13),
                      Indicate(p3[4], color=GOLD, scale_factor=1.12),
                      run_time=0.32)
        self._wait_to(SEG["S04_L6a"]["start"])

    # --------------------------------------------------------------- S04 L6
    def _l6_reveal(self):
        ta = SEG["S04_L6a"]["start"]
        board_objs = []
        for k in COL_KEYS:
            board_objs.extend(self.col_tiles[k])
            board_objs.append(self.col_labels[k])
        board_objs.append(self.axis_group)
        board_objs.extend(self.all_badges)
        board_objs.extend([self.pool_box, self.pool_label])
        board_objs.extend(self.tiles[m] for m in sorted(self.pool_members))
        self._play_at(
            ta,
            *[FadeOut(o) for o in self.card_objs],
            *[o.animate.set_opacity(1.0) for o in board_objs],
            self.ring7_alpha.animate.set_value(1.0),
            run_time=0.55,
        )
        # ---- L6b: columns with >= 3 cells become bases
        seg = "S04_L6b"
        t_least = self._cue(seg, ["least"], 0.16)
        self.l6_caption = caption("columns with at least 3 cells", size=36,
                                  color=BLUE, weight="BOLD").move_to([0, 2.95, 0])
        self._reg(self.l6_caption, "annot")
        base_group_tiles = [self.tiles[m] for k in BASE_COLUMNS for m in ODD_COLUMNS[k]]
        self._play_at(
            max(self._now() + 0.05, t_least - 0.04),
            FadeIn(self.l6_caption, shift=UP * 0.05),
            *[self._bump(t, 1.04) for t in base_group_tiles],
            run_time=0.50,
        )
        t_keeps = self._cue(seg, ["keeps"], 0.40)
        self._play_at(
            max(self._now() + 0.03, t_keeps - 0.06),
            *[Transform(self.tiles[m],
                        NumberTile(m, size=TILE_S, state="base").move_to(col_pos(k, j)))
              for k in (1, 3) for m in ODD_COLUMNS[k]
              for j in [_odd_level(m)[1]]],
            run_time=0.55,
        )
        for k in (1, 3):
            for m in ODD_COLUMNS[k]:
                self.tiles[m].set_opacity(1.0)
        t_bases = self._cue(seg, ["bases"], 0.83)
        self._play_at(
            max(self._now() + 0.03, t_bases - 0.06),
            *[self._bump(t, 1.04) for t in base_group_tiles],
            run_time=0.42,
        )

        # ---- L6c: every other number becomes an exponent (pool already holds nine)
        tc = SEG["S04_L6c"]["start"]
        # dashed dock for 7
        dock_rect = RoundedRectangle(width=EXP_S, height=EXP_S, corner_radius=0.19 * EXP_S,
                                     stroke_color=GOLD, stroke_width=2.2, fill_opacity=0)
        self.pool_dock = DashedVMobject(dock_rect, num_dashes=8, dashed_ratio=0.55)
        self.pool_dock.move_to(pool_pos(7))
        self.pool_dock.set_stroke(opacity=0.85)
        self._reg(self.pool_dock, "backdrop")
        self.add(self.pool_dock)
        self.pool_dock.set_opacity(0)
        # non-base odd labels leave
        leave_labels = [self.col_labels[k] for k in COL_KEYS if k not in BASE_COLUMNS]
        self._play_at(
            tc - 0.02,
            FadeOut(self.l6_caption),
            *[FadeOut(lab) for lab in leave_labels],
            self.pool_dock.animate.set_opacity(1.0),
            run_time=0.30,
        )
        # 14 is the last board tile to become an exponent here; the other nine
        # exponent tokens already left their columns for the pool at L2a.  7
        # stays behind in its column until its own beat at L6e.
        movers = [14]
        fly = []
        for m in movers:
            target = NumberTile(m, size=EXP_S, state="exponent").move_to(pool_pos(m))
            fly.append(Transform(self.tiles[m], target,
                                 path_arc=0.12 if m % 2 else -0.12))
            self.exp_layer.append(self.tiles[m])  # z override: exponent above bases
            k = _odd_level(m)[0]
            self.col_tiles[k] = [tile for tile in self.col_tiles[k]
                                 if tile is not self.tiles[m]]
            self.pool_members.add(m)
            self.ledger.move(m, "pool")
        self._play_at(tc + 0.34,
                      LaggedStart(*fly, lag_ratio=0.10),
                      run_time=0.55)
        t_exp = self._cue("S04_L6c", ["exponent"], 0.68)
        self._play_at(
            max(self._now() + 0.02, t_exp - 0.05),
            *[self._bump(self.tiles[m], 1.08) for m in sorted(self.pool_members)],
            run_time=0.32,
        )
        self._check_tiles("pool complete")

        # ---- L6d: seven doesn't vanish
        td = SEG["S04_L6d"]["start"]
        self._play_at(td,
                      self._bump(self.tiles[7], 1.14),
                      run_time=0.45)
        t_van = self._cue("S04_L6d", ["vanish"], 0.52)
        self._play_at(max(self._now() + 0.03, t_van - 0.04),
                      self._bump(self.tiles[7], 1.10),
                      run_time=0.32)

        # ---- L6e: to the pool, then into the exponent slot of 3
        te = SEG["S04_L6e"]["start"]
        t_moves = self._cue("S04_L6e", ["moves"], 0.03)
        t7_here = col_pos(7, 0)
        self.col_tiles[7] = [tile for tile in self.col_tiles[7]
                             if tile is not self.tiles[7]]
        # turn into a pool-style exponent tile at the same spot
        self._play_at(
            max(self._now() + 0.03, t_moves - 0.04),
            Transform(self.tiles[7], NumberTile(7, size=EXP_S, state="exponent").move_to(t7_here)),
            run_time=0.28,
        )
        self.exp_layer.append(self.tiles[7])
        # curved flight into the reserved dock
        p0 = np.array(t7_here)
        p1 = pool_pos(7)
        path1 = CubicBezier(p0, np.array([-1.3, 0.9, 0.0]), np.array([0.6, 2.35, 0.0]), p1)
        t_pool = self._cue("S04_L6e", ["pool"], 0.18)
        self._play_at(max(self._now() + 0.03, t_pool - 0.55),
                      MoveAlongPath(self.tiles[7], path1, rate_func=smooth),
                      run_time=0.72)
        self.pool_members.add(7)
        self.ledger.move(7, "pool")
        self._check_tiles("7 joined pool")
        self._play_at(
            max(self._now() + 0.02, self._cue("S04_L6e", ["exponents"], 0.28)),
            FadeOut(self.pool_dock),
            self._bump(self.tiles[7], 1.10),
            run_time=0.34,
        )
        t_there = self._cue("S04_L6e", ["there"], 0.48)
        self._play_at(max(self._now() + 0.03, t_there - 0.05),
                      self._bump(self.tiles[7], 1.14),
                      run_time=0.36)
        # arc over the board to a hover directly above the exponent slot of 3
        target_badge_pos = badge_pos(3, 0)
        hover = np.array([target_badge_pos[0], 1.55, 0.0])
        path2 = CubicBezier(p1, np.array([1.2, 2.75, 0.0]), np.array([-1.9, 2.65, 0.0]), hover)
        t_three = self._cue("S04_L6e", ["3"], 0.75)
        self._play_at(max(self._now() + 0.03, t_three - 0.20),
                      MoveAlongPath(self.tiles[7], path2, rate_func=smooth),
                      run_time=0.52)
        # vertical drop into the slot, transforming into the side-coloured badge
        badge7 = ExpBadge("7", "L", BADGE_S).move_to(target_badge_pos)
        self._play_at(
            max(self._now() + 0.02, t_three + 0.32),
            Transform(self.tiles[7], badge7),
            run_time=0.38,
        )
        badge7_obj = self.tiles[7]
        self._reg(badge7_obj, "exp")
        self.pool_members.discard(7)
        self.ledger.move(7, "badge:3")
        self.attached_badges[3] = badge7_obj
        self.all_badges.append(badge7_obj)
        self.badge7 = badge7_obj
        self._check_tiles("badge 3 <- 7")
        t_seventh = self._cue("S04_L6e", ["7th", "seventh"], 0.88)
        self._play_at(
            max(self._now() + 0.02, t_seventh - 0.05),
            self._bump(badge7_obj, 1.16),
            self.ring7_alpha.animate.set_value(0.0),
            run_time=0.38,
        )
        self.ring7.clear_updaters()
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
        t_choice = self._cue("S04_L7a", ["choice"], 0.18)
        self._play_at(max(self._now() + 0.05, t_choice - 0.06),
                      FadeIn(self.choice_badge, scale=0.85), run_time=0.34)

        # L7b: twenty-one contains a seven
        seg = "S04_L7b"
        t_sev = self._cue(seg, ["sevens"], 0.0)
        self._play_at(t_sev,
                      self._bump(self.badge7, 1.12),
                      run_time=0.30)
        t21 = self._cue(seg, ["21", "twenty-one"], 0.64)
        self._play_at(max(self._now() + 0.05, t21 - 0.06),
                      self._bump(self.tiles[21], 1.14),
                      run_time=0.42)
        eq21 = MathTex("21", "=", "3", r"\cdot", "7", font_size=42)
        eq21[0].set_color(INK)
        eq21[1].set_color(MUTED)
        eq21[2].set_color(TEAL)
        eq21[3].set_color(MUTED)
        eq21[4].set_color(GOLD)
        eq21.move_to([pool_pos(21)[0], -1.72, 0])
        self.eq21 = eq21
        self._reg(eq21, "annot")
        t_7in = self._cue(seg, ["7"], 0.79)
        self._play_at(max(self._now() + 0.03, t_7in - 0.05),
                      FadeIn(eq21, shift=UP * 0.05),
                      run_time=0.34)
        self._wait_to(SEG["S04_L7c"]["start"])

        # L7c: common odd part brackets (the choice buys something enormous)
        tc = SEG["S04_L7c"]["start"]
        self._play_at(tc, FadeOut(eq21), run_time=0.30)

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
            tc + 0.42,
            Create(self.bracket3), Create(self.bracket5),
            FadeIn(self.chip3, scale=0.7), FadeIn(self.chip5, scale=0.7),
            run_time=0.55,
        )
        self.l7_caption = caption("same odd part in every cell", size=34,
                                  color=MUTED).move_to([0, 2.86, 0])
        self._reg(self.l7_caption, "annot")
        self._play_at(
            tc + 1.05,
            FadeIn(self.l7_caption, shift=UP * 0.05),
            self._bump(self.chip3, 1.10),
            self._bump(self.chip5, 1.10),
            run_time=0.40,
        )
        self._wait_to(SEG["S04_L7d"]["start"])

        # L7d: exponents cancel in every column -> every odd prime cancels
        td = SEG["S04_L7d"]["start"]
        t_exps = self._cue("S04_L7d", ["exponents"], 0.0)
        t18, a18 = self._assign_motion(6, 18, "R", path_arc=-0.26)
        t11, a11 = self._assign_motion(12, 11, "L", path_arc=0.26)
        self._play_at(
            max(self._now() + 0.03, t_exps - 0.05),
            a18, a11,
            run_time=0.50,
        )
        b18, b11 = t18, t11
        self._check_tiles("badges 6 <- 18, 12 <- 11")
        # summary rows for column 3 and column 5
        def row_line(prime, pcolor, tokens, colors, y):
            expr, parts = self._expr_parts(tokens, colors, 42)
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
        t_every = self._cue("S04_L7d", ["every"], 0.14)
        self._play_at(
            max(self._now() + 0.03, t_every - 0.04),
            FadeIn(self.row3[0], shift=UP * 0.04),
            FadeIn(self.row3[2], scale=0.7),
            FadeIn(self.row3[3], scale=0.6),
            run_time=0.36,
        )
        t_cancel = self._cue("S04_L7d", ["cancel"], 0.23)
        self._play_at(
            max(self._now() + 0.03, t_cancel - 0.06),
            FadeIn(self.row5[0], shift=UP * 0.04),
            FadeIn(self.row5[2], scale=0.7),
            FadeIn(self.row5[3], scale=0.6),
            self._bump(self.badge7, 1.10),
            self._bump(b18, 1.10),
            self._bump(b11, 1.10),
            run_time=0.40,
        )
        # sweep the odd parts out (grey them + strike)
        t_then = self._cue("S04_L7d", ["then"], 0.40)
        self._play_at(
            max(self._now() + 0.05, t_then - 0.05),
            FadeOut(self.l7_caption),
            run_time=0.30,
        )
        sweep = Line([-6.35, -2.35, 0], [-6.35, 2.62, 0], stroke_color=GOLD,
                     stroke_width=2.4, stroke_opacity=0.85)
        self._reg(sweep, "annot")
        self._play_at(
            max(self._now() + 0.05, t_then + 0.02),
            FadeIn(sweep),
            sweep.animate.shift(RIGHT * 1.60),
            run_time=0.50,
        )
        chip3_grey = FactorChip(3, MUTED, size=0.42, filled=False, text_color=MUTED).move_to(
            self.chip3.get_center())
        chip5_grey = FactorChip(5, MUTED, size=0.42, filled=False, text_color=MUTED).move_to(
            self.chip5.get_center())
        self._play_at(
            max(self._now() + 0.03, self._cue("S04_L7d", ["odd"], 0.52) - 0.04),
            sweep.animate.shift(RIGHT * 1.16),
            Transform(self.chip3, chip3_grey),
            self.bracket3.animate.set_stroke(color=MUTED, opacity=0.8),
            run_time=0.46,
        )
        self._play_at(
            max(self._now() + 0.03, self._cue("S04_L7d", ["prime"], 0.62) - 0.04),
            sweep.animate.shift(RIGHT * 1.14),
            Transform(self.chip5, chip5_grey),
            self.bracket5.animate.set_stroke(color=MUTED, opacity=0.8),
            run_time=0.42,
        )
        self._play_at(
            max(self._now() + 0.03, self._cue("S04_L7d", ["cancels"], 0.56) - 0.04),
            FadeOut(sweep),
            run_time=0.30,
        )
        self.l7_cancel_cap = caption("odd parts cancel — all at once", size=36,
                                     color=GOLD, weight="BOLD").move_to([0, 2.86, 0])
        self._reg(self.l7_cancel_cap, "annot")
        t_all = self._cue("S04_L7d", ["all"], 0.68)
        self._play_at(
            max(self._now() + 0.03, t_all - 0.05),
            FadeIn(self.l7_cancel_cap, shift=UP * 0.05),
            self._bump(self.chip3, 1.10),
            self._bump(self.chip5, 1.10),
            run_time=0.40,
        )
        self._wait_to(SEG["S04_L7e"]["start"])

        # L7e: every base in a column carries the same odd part; twos remain
        te = SEG["S04_L7e"]["start"]
        t_base = self._cue("S04_L7e", ["base"], 0.13)
        self._play_at(
            max(self._now() + 0.05, t_base - 0.05),
            self._bump(self.bracket3, 1.02),
            self._bump(self.bracket5, 1.02),
            run_time=0.36,
        )
        t_same = self._cue("S04_L7e", ["same"], 0.68)
        self._play_at(
            max(self._now() + 0.03, t_same - 0.05),
            FadeOut(self.l7_cancel_cap),
            self._bump(self.chip3, 1.12),
            self._bump(self.chip5, 1.12),
            run_time=0.38,
        )
        # final row: only the twos remain
        twos_txt = caption("only the twos remain", size=40, color=TWOS).move_to(
            [-2.85, TALLY_Y1, 0])
        twos_chip = FactorChip(2, TWOS, size=0.32, filled=True, text_color=INK)
        twos_chip.next_to(twos_txt, LEFT, buff=0.30)
        for o in (twos_chip, twos_txt):
            self._reg(o, "annot")
        t_part = self._cue("S04_L7e", ["part"], 0.84)
        self._play_at(
            max(self._now() + 0.05, t_part - 0.28),
            FadeIn(twos_chip, scale=0.7),
            FadeIn(twos_txt, shift=UP * 0.05),
            run_time=0.32,
        )
        all_base_group = VGroup(*[self.tiles[m] for k in BASE_COLUMNS for m in ODD_COLUMNS[k]])
        self._play_at(
            max(self._now() + 0.03, t_part + 0.02),
            *[self._bump(t, 1.05) for t in self.tiles.values()
              if _odd_level(t.number)[0] in BASE_COLUMNS],
            run_time=0.45,
        )
        self._wait_to(TOTAL - 0.85)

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
        # Cross-check the static plan as well.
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
