#!/usr/bin/env python3
"""Integrated S02–S03 preview: "A bigger solution" / "One prime at a time".

Visual/production baseline is the approved S01 pilot (video/s01): same palette,
NumberTile objects, typography, chapter marks, measured Kokoro narration and
word-level cue synchronization.  All displayed arithmetic is loaded from the
verified n = 11 data file and cross-checked at import time.

Render:
  manim -qm --disable_caching --media_dir video/s02_s03/build/draft \
        -o S02_S03_draft.mp4 video/s02_s03/s02_s03_scene.py S02S03Preview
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
from components import (  # noqa: E402
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, TEAL, ORANGE, GREEN,
    SILVER, SLATE, TWOS, BASE_SIZE, EXP_SIZE, BASE_OFFSET, EXP_OFFSET,
    NumberTile, FactorChip, check_path, caption, side_label, prime_chip,
)

TIMING_PATH = Path(os.environ.get("S02S03_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s02_s03/build_audio.py` first."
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
    raise SystemExit("S02–S03 expect the verified n = 11 data file")
LHS = sorted((int(b), int(e)) for b, e in DATA["lhs"])   # sorted by base for display
RHS = sorted((int(b), int(e)) for b, e in DATA["rhs"])
ALL_POWERS = [("L", b, e) for b, e in LHS] + [("R", b, e) for b, e in RHS]
USED = sorted([b for b, _ in LHS + RHS] + [e for _, e in LHS + RHS])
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
DIGITS = len(str(L_PRODUCT))
if DIGITS != int(DATA["checks"]["product_digits"]) or DIGITS != 66:
    raise SystemExit(f"unexpected product digit count: {DIGITS}")


def factor(n: int) -> Counter:
    f: Counter = Counter()
    q = 2
    while q * q <= n:
        while n % q == 0:
            f[q] += 1
            n //= q
        q += 1
    if n > 1:
        f[n] += 1
    return f


def side_prime_counts(pairs):
    out: Counter = Counter()
    for b, e in pairs:
        for p, k in factor(b).items():
            out[p] += k * e
    return out


COUNT_L = side_prime_counts(LHS)
COUNT_R = side_prime_counts(RHS)
if COUNT_L != COUNT_R:
    raise SystemExit(f"prime exponents differ: {COUNT_L} vs {COUNT_R}")
for p in ("2", "3", "5"):
    chk = DATA["checks"]["prime_exponents"][p]
    if COUNT_L[int(p)] != int(chk["left"]) or COUNT_R[int(p)] != int(chk["right"]):
        raise SystemExit(f"prime {p} count disagrees with data checks")
if COUNT_L.get(3) != 18 or COUNT_L.get(5) != 22 or COUNT_L.get(2) != 137:
    raise SystemExit("unexpected prime counts")
BASES = [b for b, _ in LHS + RHS]
OTHER_PRIMES = [7, 11, 13, 17, 19]
for q in OTHER_PRIMES:
    if any(b % q == 0 for b in BASES):
        raise SystemExit(f"claimed non-base prime {q} divides a base")

# ---- geometry ---------------------------------------------------------------
PITCH = 1.85
ROWS_Y = [2.20, 1.08]
LEFT_C = -3.37
RIGHT_X = 3.37
BASE_TILE = 0.80
EXP_TILE = 0.52
EXP_DX = 0.56
EXP_DY = 0.23
STRIP_Y = -3.38
STRIP_SIZE = 0.47
STRIP_PITCH = 0.56

# Explicit paint order (Manim's Cairo camera sorts mobjects by z_index).
# Backdrops/rings sit behind everything; every exponent sits above every base
# no matter what order the strip tiles were created or transformed in.
Z_BACKDROP = -2.0
Z_BASE = -1.0
Z_EXP = 0.0

GRID_CX = 2.65
GRID_CY = -0.25
GRID_PITCH = 0.35
TOKEN_SIZE = 0.30
SOURCE_X = 5.45
SOURCE_Y = -0.25
ROW3_Y = -1.68
ROW5_Y = -2.12
ROW2_Y = -2.56
PRIME_Y = 3.45


def strip_pos(m: int):
    return np.array([(m - 11.5) * STRIP_PITCH, STRIP_Y, 0.0])


def build_layout():
    """Return list of power dicts with absolute base/exponent centres."""
    out = []
    for side, pairs, center in (("L", LHS, LEFT_C), ("R", RHS, RIGHT_X)):
        for idx, (b, e) in enumerate(pairs):
            row, col = divmod(idx, 3)
            base_c = np.array([center + (col - 1) * PITCH, ROWS_Y[row], 0.0])
            exp_c = base_c + np.array([EXP_DX, EXP_DY, 0.0])
            out.append(dict(side=side, base=b, exp=e, idx=idx, row=row, col=col,
                            base_c=base_c, exp_c=exp_c))
    return out


POWERS = build_layout()
POWER = {(p["side"], p["base"]): p for p in POWERS}
POWER_OF_NUM = {}
for p in POWERS:
    POWER_OF_NUM[p["base"]] = (p["side"], p["base"], "base")
    POWER_OF_NUM[p["exp"]] = (p["side"], p["base"], "exponent")


def expr_parts(tokens, colors=None, font_size=46):
    """Fixed-row expression; future terms can be faded in by opacity."""
    colors = colors or ["INK"] * len(tokens)
    parts = []
    for tok, col in zip(tokens, colors):
        c = INK if col == "INK" else col
        colr = MUTED if tok in ("+", "=") else c
        m = MathTex(tok, font_size=font_size, color=colr)
        parts.append(m)
    g = VGroup(*parts).arrange(RIGHT, buff=0.16)
    return g, parts


def grid_layout(total: int, side: str):
    """Deterministic 6-column tally grid; returns positions and label y."""
    cols = 6
    rows = (total + cols - 1) // cols
    height = rows * GRID_PITCH - (GRID_PITCH - TOKEN_SIZE)
    cx = -GRID_CX if side == "L" else GRID_CX
    positions = []
    for i in range(total):
        r, c = divmod(i, cols)
        x = cx + (c - 2.5) * GRID_PITCH
        y = GRID_CY + ((rows - 1) / 2 - r) * GRID_PITCH
        positions.append(np.array([x, y, 0.0]))
    label_y = GRID_CY - height / 2 - 0.34
    return positions, label_y


class S02S03Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.summary_objs = []
        self.add_updater(lambda _dt: self._enforce_paint_order())
        self._chapter_02()
        self._s02_intro()
        self._s02_check_numbers()
        self._s02_products()
        self._transition_to_s03()
        self._s03_criterion()
        self._s03_threes()
        self._s03_fives()
        self._s03_twos()
        self._s03_other_primes()
        self._s03_mystery()
        self._finish()

        if abs(self.clock - TOTAL) > 0.10:
            print(f"[S02S03] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S02S03] timing check OK: scene {self.clock:.3f}s, timeline {TOTAL:.3f}s")

    # ------------------------------------------------------------------ helpers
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

    def _wait_to(self, target: float):
        now = self._now()
        dt = target - now
        if dt > 1e-3:
            self.wait(dt)
            now = self._now()
        elif dt < -0.06:
            print(f"[S02S03] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
        self.clock = now

    def _play(self, *anims, run_time: float = 0.6, **kwargs):
        self._enforce_paint_order()
        self.play(*anims, run_time=run_time, **kwargs)
        self._enforce_paint_order()
        self.clock = self._now()

    def _enforce_paint_order(self):
        """Force backdrop < base < exponent z-order on every tile family.

        Called before and after each play, and as a scene updater so the order
        also holds on every rendered frame of every animation/transform.
        """
        for slot in getattr(self, "ghost_slots", ()):
            slot.set_z_index(Z_BACKDROP, family=True)
        for slot in getattr(self, "slots", {}).values():
            slot.set_z_index(Z_BACKDROP, family=True)
        for glow in getattr(self, "even_glows", ()):
            glow.set_z_index(Z_BACKDROP, family=True)
        for p in POWERS:
            if "base_tile" in p:
                p["base_tile"].set_z_index(Z_BASE, family=True)
            if "exp_tile" in p:
                p["exp_tile"].set_z_index(Z_EXP, family=True)

    def _play_at(self, when: float, *anims, run_time: float = 0.6, **kwargs):
        self._wait_to(when)
        self._play(*anims, run_time=run_time, **kwargs)

    def _clear_except(self, keep_objs=(), run_time: float = 0.6):
        keep = [k for k in keep_objs if any(k is x for x in self.mobjects)]
        targets = [m for m in self.mobjects if all(m is not k for k in keep)]
        if targets:
            self._play(*[FadeOut(m) for m in targets], run_time=run_time)

    def _fade_out(self, objs, run_time=0.4):
        live = [o for o in objs if any(o is x for x in self.mobjects)]
        if live:
            self._play(*[FadeOut(o) for o in live], run_time=run_time)

    # ------------------------------------------------------------------ S02
    def _chapter_02(self):
        self.chapter = caption("02   ·   A BIGGER SOLUTION", size=23, color=MUTED, weight="BOLD")
        self.chapter.to_corner(UL, buff=0.42)
        self._play_at(0.18, FadeIn(self.chapter, shift=RIGHT * 0.15), run_time=0.6)

    def _s02_intro(self):
        # Ghost power slots appear first: eleven powers, twenty-two places to fill.
        self.ghost_slots = []
        for p in POWERS:
            for size, center in ((BASE_TILE, p["base_c"]), (EXP_TILE, p["exp_c"])):
                rect = RoundedRectangle(
                    width=size, height=size, corner_radius=0.19 * size,
                    stroke_color="#9A9A9A", stroke_width=2.0, fill_opacity=0.0,
                ).move_to(center)
                slot = DashedVMobject(rect, num_dashes=10 if size == BASE_TILE else 7,
                                      dashed_ratio=0.55)
                slot.set_stroke(opacity=0.55)
                self.ghost_slots.append(slot)
        self._play_at(
            0.92,
            LaggedStart(*[FadeIn(s, scale=0.92) for s in self.ghost_slots], lag_ratio=0.035),
            run_time=1.05,
        )

        # n = 11 badge, anchored top right and kept through S03.
        self.n11_badge = MathTex("n", "=", "11", font_size=62)
        self.n11_badge[0].set_color(BLUE)
        self.n11_badge[1].set_color(MUTED)
        self.n11_badge[2].set_color(GOLD)
        self.n11_badge.move_to([5.72, 3.46, 0])
        self._play_at(
            max(SEG["S02_L1a"]["start"] + 0.9,
                self._cue("S02_L1a", ["n"], 0.42) + 0.35),
            FadeIn(self.n11_badge, shift=LEFT * 0.12),
            run_time=0.55,
        )

        # The 22 numbers themselves rise along the bottom on "one to twenty-two".
        self.strip_tiles = {}
        for m in range(1, N_NUMBERS + 1):
            tile = NumberTile(m, size=STRIP_SIZE).move_to(strip_pos(m))
            role = POWER_OF_NUM[m][2]
            tile.set_z_index(Z_EXP if role == "exponent" else Z_BASE, family=True)
            self.strip_tiles[m] = tile
        t_tiles = max(SEG["S02_L1b"]["start"] + 0.05,
                      self._cue("S02_L1b", ["one", "1"], 0.18) - 0.08)
        self._play_at(
            t_tiles,
            LaggedStart(*[FadeIn(self.strip_tiles[m], shift=UP * 0.16, scale=0.85)
                          for m in range(1, N_NUMBERS + 1)], lag_ratio=0.055),
            run_time=0.85,
        )

        # Equation objects (target states for all 22 numbers).
        self.tiles = {}
        for p in POWERS:
            for role, num, size, center in (
                ("base", p["base"], BASE_TILE, p["base_c"]),
                ("exponent", p["exp"], EXP_TILE, p["exp_c"]),
            ):
                target = NumberTile(num, size=size, state=role).move_to(center)
                self.tiles[num] = self.strip_tiles[num]
                p[f"{role}_tile"] = self.tiles[num]
                p[f"{role}_target"] = target
                if role == "exponent":
                    p["exp_tile"] = self.tiles[num]

        # Reading order for the flight: powers row by row, base then exponent.
        flight_order = []
        for p in sorted(POWERS, key=lambda q: (q["side"] == "R", q["row"], q["col"])):
            flight_order.extend([p["base"], p["exp"]])
        transforms = [
            Transform(self.strip_tiles[num], self._target_for_num(num),
                      path_arc=0.22 if i % 2 else -0.22)
            for i, num in enumerate(flight_order)
        ]

        # Side labels and the equals sign rise as the equation assembles.
        self.eq_sign = MathTex("=", font_size=102, color=INK).move_to([0, 1.64, 0])
        self.left_label = side_label("LEFT", BLUE).move_to([LEFT_C, 3.02, 0])
        self.right_label = side_label("RIGHT", RIGHT_C).move_to([RIGHT_X, 3.02, 0])

        t_fly = max(self._now() + 0.12,
                    self._cue("S02_L1b", ["22", "twenty-two"], 0.88) - 0.12)
        self._play_at(
            t_fly,
            LaggedStart(*transforms, lag_ratio=0.18),
            FadeIn(self.eq_sign, scale=1.2),
            FadeIn(self.left_label, shift=DOWN * 0.08),
            FadeIn(self.right_label, shift=DOWN * 0.08),
            run_time=1.10,
        )
        self._play(FadeOut(VGroup(*self.ghost_slots)), run_time=0.22)

        # Multiplication dots between the powers in each row.
        self.dots = []
        for side, center in (("L", LEFT_C), ("R", RIGHT_X)):
            for row in (0, 1):
                for col in (0, 1):
                    if side == "R" and row == 1 and col == 1:
                        continue
                    x = center + (col - 0.5) * PITCH + 0.21
                    y = ROWS_Y[row]
                    d = MathTex(r"\cdot", font_size=72, color=INK).move_to([x, y, 0])
                    self.dots.append(d)
        self._play(*[FadeIn(d, scale=0.55) for d in self.dots], run_time=0.22)

        self.eq_objs = [self.tiles[m] for m in range(1, N_NUMBERS + 1)]
        self.eq_objs += self.dots + [self.eq_sign, self.left_label, self.right_label]
        self.eq_extra = [self.n11_badge]  # always on screen

        # Ghost slots left behind along the strip (the checklist for L2).
        self.slots = {}
        for m in range(1, N_NUMBERS + 1):
            self.slots[m] = NumberTile(m, size=STRIP_SIZE, state="ghost").move_to(strip_pos(m))
        self._play(*[FadeIn(self.slots[m]) for m in range(1, N_NUMBERS + 1)],
                   run_time=0.22)

    def _target_for_num(self, num: int):
        side, base, role = POWER_OF_NUM[num]
        return POWER[(side, base)][f"{role}_target"]

    def _s02_check_numbers(self):
        seg = SEG["S02_L2a"]
        start = seg["start"] + 0.40
        end = min(seg["end"] - 0.32, self._cue("S02_L2a", ["once"], 0.80) + 0.25)
        step = (end - start) / (N_NUMBERS - 1)
        for m in range(1, N_NUMBERS + 1):
            when = start + (m - 1) * step
            self._wait_to(when)
            target_slot = NumberTile(m, size=STRIP_SIZE, state="ticked").move_to(strip_pos(m))
            self._play(
                Indicate(self.tiles[m], color=GOLD, scale_factor=1.18),
                Transform(self.slots[m], target_slot),
                run_time=0.10,
            )
        # Quiet green confirmation under the rack.
        self.used_check = VGroup(
            check_path(center=ORIGIN, scale=0.13, color=GREEN, stroke_width=4.6),
            caption("every number used exactly once", size=36, color=GREEN),
        ).arrange(RIGHT, buff=0.20).move_to([0, -2.84, 0])
        self._play_at(
            max(self._now() + 0.05, self._cue("S02_L2a", ["once"], 0.82) - 0.05),
            FadeIn(self.used_check, shift=UP * 0.08),
            run_time=0.42,
        )

    def _make_digit_panel(self, side: str):
        cx = -3.45 if side == "L" else 3.45
        color = BLUE if side == "L" else RIGHT_C
        rect = RoundedRectangle(
            width=5.85, height=2.52, corner_radius=0.14,
            stroke_color=color, stroke_width=2.4, fill_color="#181E22",
            fill_opacity=0.72,
        ).move_to([cx, 0.02, 0])
        digits = str(L_PRODUCT)
        rows = [digits[i:i + 14] for i in range(0, 66, 14)]
        lines = VGroup(*[
            Text(r, font="DejaVu Sans Mono", font_size=39,
                 color="#CFEFF8" if side == "L" else "#FFDAD4")
            for r in rows
        ]).arrange(DOWN, buff=0.07).move_to(rect)
        if lines.height > 2.34:
            lines.scale_to_fit_height(2.34)
        if lines.width > 5.35:
            lines.scale_to_fit_width(5.35)
        label = caption("66 digits", size=36, color=color, weight="BOLD").move_to([cx, 1.58, 0])
        return rect, lines, label

    def _s02_products(self):
        # "Now the second rule."
        self._play_at(
            SEG["S02_L3a"]["start"] + 0.05,
            Indicate(self.eq_sign, color=GOLD, scale_factor=1.22),
            run_time=0.65,
        )
        # "Are these two products really equal?"
        self.qmark = MathTex("?", font_size=72, color=GOLD).move_to([0.78, 1.66, 0])
        self._play_at(
            self._cue("S02_L3b", ["equal"], 0.72) - 0.10,
            FadeIn(self.qmark, scale=0.6),
            Indicate(self.eq_sign, color=INK, scale_factor=1.14),
            run_time=0.52,
        )

        # Equation gives way to the two actual 66-digit products.
        self.digit_panels = {}
        for side in ("L", "R"):
            rect, lines, label = self._make_digit_panel(side)
            self.digit_panels[side] = (rect, lines, label)

        t_panel = SEG["S02_L3c"]["start"] - 0.02
        self._play_at(
            t_panel,
            *[FadeOut(o) for o in self.eq_objs],
            FadeOut(self.qmark),
            run_time=0.38,
        )
        eq_small = MathTex("=", font_size=86, color=GOLD).move_to([0, 0.05, 0])
        self.digit_eq = eq_small
        self._play(
            FadeIn(self.digit_panels["L"][0], scale=0.9),
            FadeIn(self.digit_panels["R"][0], scale=0.9),
            FadeIn(self.digit_eq, scale=0.7),
            run_time=0.36,
        )
        # Lines stream in quickly, row by row.
        line_anims = []
        for side in ("L", "R"):
            for line in self.digit_panels[side][1]:
                line_anims.append(FadeIn(line, shift=LEFT * 0.25))
        self._play(LaggedStart(*line_anims, lag_ratio=0.08), run_time=0.82)

        t_66 = self._cue("S02_L3c", ["66", "sixty-six"], 0.78) - 0.08
        self._play_at(
            t_66,
            FadeIn(self.digit_panels["L"][2], shift=UP * 0.06),
            FadeIn(self.digit_panels["R"][2], shift=UP * 0.06),
            Indicate(self.digit_eq, color=GOLD, scale_factor=1.25),
            run_time=0.55,
        )

        # "You could multiply them out." — matching rows pulse in sync.
        t_rows = SEG["S02_L3d"]["start"] + 0.18
        n_rows = len(self.digit_panels["L"][1])
        for i in range(n_rows):
            when = t_rows + i * 0.27
            self._play_at(
                when,
                Indicate(self.digit_panels["L"][1][i], color=GOLD, scale_factor=1.055),
                Indicate(self.digit_panels["R"][1][i], color=GOLD, scale_factor=1.055),
                run_time=0.22,
            )
        self.same_caption = caption("the same 66 digits", size=36, color=GOLD, weight="BOLD")
        self.same_caption.move_to([0, -1.64, 0])
        self._play_at(
            max(self._now() + 0.05, SEG["S02_L3d"]["end"] + 0.22),
            FadeIn(self.same_caption, shift=UP * 0.08),
            Indicate(self.digit_eq, color=GREEN, scale_factor=1.3),
            run_time=0.55,
        )
        self._wait_to(SEG["S02_L3d"]["end"] + 3.0)

        # "Matching sixty-six digits settles the question." — digit strings fade; equation returns.
        self._play_at(
            SEG["S02_L4a"]["start"] + 0.02,
            *[FadeOut(o) for o in [self.digit_panels["L"][0], self.digit_panels["L"][1],
                                   self.digit_panels["L"][2], self.digit_panels["R"][0],
                                   self.digit_panels["R"][1], self.digit_panels["R"][2],
                                   self.digit_eq, self.same_caption]],
            run_time=0.50,
        )
        self._play(
            *[FadeIn(o, shift=UP * 0.12) for o in self.eq_objs],
            run_time=0.80,
        )
        # "But it leaves us with a much better one." — the equation settles, equal sign glowing.
        self._play_at(
            self._cue("S02_L4b", ["better"], 0.60) - 0.10,
            Indicate(self.eq_sign, color=GOLD, scale_factor=1.28),
            Indicate(self.left_label, color=INK, scale_factor=1.08),
            Indicate(self.right_label, color=INK, scale_factor=1.08),
            run_time=0.80,
        )
        # "How would you find an equation like this yourself?" — the question lands on the equal sign.
        self._play_at(
            self._cue("S02_L4c", ["equation"], 0.35) - 0.10,
            Indicate(self.eq_sign, color=GOLD, scale_factor=1.22),
            run_time=0.85,
        )
        self._wait_to(SEG["S02_L4c"]["end"])

    # ------------------------------------------------------------------ transition
    def _transition_to_s03(self):
        t = SEG["S02_L4c"]["end"] + 0.32
        self.chapter_03 = caption("03   ·   ONE PRIME AT A TIME", size=23, color=MUTED,
                                  weight="BOLD").to_corner(UL, buff=0.42)
        self._play_at(
            t,
            FadeOut(self.chapter, shift=LEFT * 0.12),
            FadeIn(self.chapter_03, shift=RIGHT * 0.12),
            FadeOut(self.used_check),
            run_time=0.62,
        )
        self._play(Indicate(self.eq_sign, color=GOLD, scale_factor=1.16), run_time=0.55)
        self._wait_to(SEG["S03_L1a"]["start"])

    # ------------------------------------------------------------------ S03
    def _s03_criterion(self):
        # L1a "Let's take both sides apart.": 12 appears, then breaks into its prime
        # factors as L1b names unique prime factorization (a discovery, not a caption).
        self.demo12 = NumberTile(12, size=0.82, state="base").move_to([0, -0.18, 0])
        self.demo_chips = VGroup(
            FactorChip(2, TWOS, size=0.52),
            FactorChip(2, TWOS, size=0.52),
            FactorChip(3, TEAL, size=0.52),
        ).arrange(RIGHT, buff=0.42).move_to([0.92, -0.18, 0])
        self.demo_dots = VGroup(
            MathTex(r"\cdot", font_size=64, color=INK),
            MathTex(r"\cdot", font_size=64, color=INK),
        )
        for i, d in enumerate(self.demo_dots):
            d.move_to((self.demo_chips[i].get_center() + self.demo_chips[i + 1].get_center()) / 2)
        caption12 = MathTex("12", "=", "2 \\cdot 2 \\cdot 3", font_size=58).move_to([0, -1.15, 0])
        caption12[0].set_color(BLUE)
        caption12[1].set_color(MUTED)
        self.demo_caption = caption12

        self._play_at(
            SEG["S03_L1a"]["start"] + 0.12,
            FadeIn(self.demo12, shift=UP * 0.10),
            run_time=0.55,
        )
        self._play_at(
            SEG["S03_L1b"]["start"] + 0.10,
            FadeOut(self.demo12, scale=0.35),
            FadeIn(self.demo_chips, scale=0.55),
            FadeIn(self.demo_dots, scale=0.5),
            FadeIn(self.demo_caption, shift=UP * 0.08),
            run_time=0.80,
        )
        self._play_at(
            self._cue("S03_L1b", ["unique"], 0.52) - 0.10,
            Indicate(self.demo_chips, color=INK, scale_factor=1.10),
            Indicate(self.demo_caption, color=GOLD, scale_factor=1.04),
            run_time=0.72,
        )
        self._wait_to(SEG["S03_L1b"]["end"] - 0.15)
        self._play(
            FadeOut(self.demo_chips), FadeOut(self.demo_dots),
            FadeOut(self.demo_caption),
            run_time=0.35,
        )

        # L1c: the equivalence card writes on with the sentence.
        line1 = caption("two products are equal", size=46, color=INK).move_to([0, 0.22, 0])
        iff = MathTex(r"\Longleftrightarrow", font_size=64, color=GOLD).move_to([0, -0.33, 0])
        line2 = caption("every prime appears equally often on both sides", size=40, color=INK)
        line2.move_to([0, -0.98, 0])
        if line2.width > 11.0:
            line2.scale_to_fit_width(11.0)
        self.criterion = VGroup(line1, iff, line2)
        self._play_at(
            SEG["S03_L1c"]["start"] + 0.04,
            FadeIn(line1, shift=UP * 0.06),
            run_time=0.45,
        )
        self._play_at(
            self._cue("S03_L1c", ["agree"], 0.16) - 0.10,
            FadeIn(iff, scale=0.7),
            run_time=0.42,
        )
        self._play_at(
            self._cue("S03_L1c", ["exactly"], 0.42) - 0.12,
            FadeIn(line2, shift=UP * 0.06),
            run_time=0.62,
        )
        # "each prime ...": three prime badges appear; we will take them one at a time.
        self.prime_pos = {3: np.array([-0.58, PRIME_Y, 0.0]),
                          5: np.array([0.0, PRIME_Y, 0.0]),
                          2: np.array([0.58, PRIME_Y, 0.0])}
        self.prime_chips = {
            p: FactorChip(p, MUTED, size=0.40, filled=False, text_color=MUTED).move_to(pos)
            for p, pos in self.prime_pos.items()
        }
        self._play_at(
            self._cue("S03_L1c", ["each"], 0.66) - 0.08,
            LaggedStart(*[FadeIn(self.prime_chips[p], scale=0.7) for p in (3, 5, 2)],
                        lag_ratio=0.22),
            Indicate(line2, color=INK, scale_factor=1.025),
            run_time=0.78,
        )
        self._play_at(
            self._cue("S03_L1c", ["either", "side"], 0.84) - 0.06,
            *[Indicate(self.prime_chips[p], color=INK, scale_factor=1.12) for p in (3, 5, 2)],
            run_time=0.55,
        )
        self._wait_to(SEG["S03_L1c"]["end"] - 0.10)
        self._play(
            FadeOut(line1), FadeOut(iff), FadeOut(line2),
            run_time=0.45,
        )

    def _dim_for_prime(self, active_keys, color, run_time=0.45):
        anims = []
        for p in POWERS:
            key = (p["side"], p["base"])
            op = 1.0 if key in active_keys else 0.30
            anims.append(p["base_tile"].animate.set_opacity(op))
            anims.append(p["exp_tile"].animate.set_opacity(op))
        self._play(*anims, run_time=run_time)
        self._play(
            *[Indicate(VGroup(p["base_tile"], p["exp_tile"]), color=color, scale_factor=1.05)
              for p in POWERS if (p["side"], p["base"]) in active_keys],
            run_time=0.55, lag_ratio=0.35,
        )

    def _restore_equation_opacity(self, run_time=0.40):
        anims = []
        for p in POWERS:
            anims.append(p["base_tile"].animate.set_opacity(1.0))
            anims.append(p["exp_tile"].animate.set_opacity(1.0))
        self._play(*anims, run_time=run_time)

    def _move_power_down(self, side, base, run_time=0.55):
        """Carry a power to the workbench: across at row height, then down.

        Keeping the horizontal leg above the tally grid avoids collisions.
        """
        p = POWER[(side, base)]
        src_x = -SOURCE_X if side == "L" else SOURCE_X
        target_base = np.array([src_x, SOURCE_Y, 0.0])
        delta = target_base - p["base_c"]
        dx, dy = float(delta[0]), float(delta[1])
        half = run_time * 0.5
        self._play(
            p["base_tile"].animate.shift([dx, 0.0, 0.0]),
            p["exp_tile"].animate.shift([dx, 0.0, 0.0]),
            run_time=half,
        )
        self._play(
            p["base_tile"].animate.shift([0.0, dy, 0.0]),
            p["exp_tile"].animate.shift([0.0, dy, 0.0]),
            run_time=half,
        )
        # Track the workbench offsets for this power.
        self.work_shift = delta

    def _return_power(self, side, base, run_time=0.40):
        p = POWER[(side, base)]
        delta = -self.work_shift
        if p["base_tile"] not in self.mobjects:
            self.add(p["base_tile"])
        self._play(
            p["base_tile"].animate.shift(delta),
            p["exp_tile"].animate.shift(delta),
            run_time=run_time,
        )

    def _return_power(self, side, base, run_time=0.36):
        """Return a workbench power to its equation slot: up first, then across.

        The two-leg path keeps the moving tile clear of the tally grid.
        """
        p = POWER[(side, base)]
        dx, dy = float(-self.work_shift[0]), float(-self.work_shift[1])
        half = run_time * 0.5
        self._play(
            p["base_tile"].animate.shift([0.0, dy, 0.0]),
            p["exp_tile"].animate.shift([0.0, dy, 0.0]),
            run_time=half,
        )
        self._play(
            p["base_tile"].animate.shift([dx, 0.0, 0.0]),
            p["exp_tile"].animate.shift([dx, 0.0, 0.0]),
            run_time=half,
        )

    def _split_base(self, side, base, active_prime, active_color, run_time=0.50):
        """Break composite base into factor chips under the workbench power."""
        p = POWER[(side, base)]
        src_x = -SOURCE_X if side == "L" else SOURCE_X
        facs = []
        for q in sorted(factor(base)):
            facs.extend([q] * factor(base)[q])
        size = 0.44
        gap = 0.56 if len(facs) == 3 else 0.64
        chips = []
        for i, q in enumerate(facs):
            col = active_color if q == active_prime else MUTED
            chip = FactorChip(q, col, size=size, filled=(q == active_prime),
                              text_color=INK if q == active_prime else MUTED)
            chip.move_to([src_x + (i - (len(facs) - 1) / 2) * gap, SOURCE_Y - 0.78, 0])
            chips.append(chip)
        self._play(
            p["base_tile"].animate.set_opacity(0.20),
            LaggedStart(*[FadeIn(c, scale=0.55) for c in chips], lag_ratio=0.18),
            run_time=run_time,
        )
        active_chip = next(c for c in chips if c.number == active_prime)
        return VGroup(*chips), active_chip

    def _emit_tokens(self, count, start_idx, source_point, side, color, label,
                     final_total, run_time=1.05, lag_ratio=0.16):
        positions, _ = grid_layout(final_total, side)
        tokens = []
        anims = []
        for i in range(count):
            tok = FactorChip(label, color, size=TOKEN_SIZE, filled=True, text_color=INK)
            tok.move_to(positions[start_idx + i])
            tokens.append(tok)
            anims.append(FadeIn(tok, target_position=np.array(source_point),
                                scale=0.45))
        self._play(LaggedStart(*anims, lag_ratio=lag_ratio), run_time=run_time)
        return VGroup(*tokens)

    def _make_check(self, center, dimmed=False):
        ring = Circle(radius=0.26, stroke_color=GREEN, stroke_width=2.6,
                      fill_color="#17251B", fill_opacity=0.95).move_to(center)
        tick = check_path(center=center, scale=0.155, color=GREEN, stroke_width=4.4)
        g = VGroup(ring, tick)
        if dimmed:
            g.set_opacity(0.48)
        return g

    def _collapse_to_summary_row(self, prime, row_y, left_expr, right_expr, check,
                                 grid_tokens, color, run_time=0.62):
        chip = FactorChip(prime, color, size=0.32, filled=True, text_color=INK)
        chip.move_to([-5.15, row_y, 0])
        self._play(
            *[FadeOut(t) for t in grid_tokens],
            left_expr.animate.move_to([-3.45, row_y, 0]),
            right_expr.animate.move_to([3.45, row_y, 0]),
            check.animate.scale(0.62).move_to([0, row_y, 0]),
            FadeIn(chip, shift=RIGHT * 0.08),
            run_time=run_time,
        )
        self.summary_objs.extend([left_expr, right_expr, check, chip])
        return chip

    # ------------------------------------------------------------------ S03 L2: threes
    def _s03_threes(self):
        active = {("L", 3), ("L", 12), ("R", 6)}
        self._play_at(
            SEG["S03_L2a"]["start"] + 0.08,
            Transform(self.prime_chips[3],
                      FactorChip(3, TEAL, size=0.40).move_to(self.prime_pos[3])),
            run_time=0.32,
        )
        self._dim_for_prime(active, TEAL, run_time=0.40)

        positions_L, label_y3 = grid_layout(18, "L")
        positions_R, label_y3r = grid_layout(18, "R")
        self.left_expr3, e3L = expr_parts(["7", "+", "11", "=", "18"],
                                          ["TEAL", "INK", "TEAL", "INK", "GOLD"])
        for idx in (1, 2, 3, 4):
            e3L[idx].set_opacity(0)
        self.left_expr3.move_to([-GRID_CX, label_y3, 0])
        self.right_expr3 = VGroup(MathTex("18", font_size=46, color=INK))
        self.right_expr3.move_to([GRID_CX, label_y3r, 0])

        # -------- LEFT: 3^7 gives seven threes
        self._wait_to(SEG["S03_L2b"]["start"] + 0.04)
        self._move_power_down("L", 3, run_time=0.48)
        p3 = POWER[("L", 3)]
        self._play_at(
            self._cue("S03_L2b", ["3", "three"], 0.40) - 0.04,
            Indicate(p3["base_tile"], color=TEAL, scale_factor=1.14),
            run_time=0.28,
        )
        self._play_at(
            self._cue("S03_L2b", ["7th", "seventh"], 0.48) - 0.04,
            Indicate(p3["exp_tile"], color=GOLD, scale_factor=1.18),
            run_time=0.28,
        )
        self._wait_to(self._cue("S03_L2b", ["gives"], 0.62) - 0.06)
        left_tokens_group = self._emit_tokens(7, 0, p3["base_tile"].get_center(), "L",
                                             TEAL, "3", final_total=18,
                                             run_time=0.82, lag_ratio=0.20)
        self._play(
            FadeIn(self.left_expr3),
            e3L[0].animate.set_opacity(1),
            run_time=0.22,
        )
        self._return_power("L", 3, run_time=0.34)

        # -------- LEFT: 12^11 contributes eleven threes
        self._wait_to(SEG["S03_L2c"]["start"] + 0.02)
        self._move_power_down("L", 12, run_time=0.46)
        p12 = POWER[("L", 12)]
        chips12, chip3 = self._split_base("L", 12, 3, TEAL, run_time=0.34)
        self._play_at(
            self._cue("S03_L2c", ["3", "three"], 0.42) + 0.04,
            Indicate(chip3, color=TEAL, scale_factor=1.32),
            run_time=0.28,
        )
        self._play_at(
            self._cue("S03_L2c", ["so"], 0.50) - 0.04,
            Indicate(chip3, color=TEAL, scale_factor=1.16),
            run_time=0.24,
        )
        self._play_at(
            self._cue("S03_L2c", ["11th", "eleventh"], 0.48) - 0.04,
            Indicate(p12["exp_tile"], color=GOLD, scale_factor=1.20),
            run_time=0.26,
        )
        self._play(
            e3L[1].animate.set_opacity(1),
            e3L[2].animate.set_opacity(1),
            run_time=0.20,
        )
        self._wait_to(self._cue("S03_L2c", ["gives"], 0.64) - 0.06)
        more_L = self._emit_tokens(11, 7, chip3.get_center(), "L", TEAL, "3",
                                   final_total=18, run_time=0.95, lag_ratio=0.18)
        self._play(
            *[FadeOut(c) for c in chips12],
            p12["base_tile"].animate.set_opacity(1.0),
            run_time=0.20,
        )
        self._return_power("L", 12, run_time=0.28)
        self._play_at(
            self._cue("S03_L2c", ["18"], 0.94) - 0.06,
            e3L[3].animate.set_opacity(1),
            e3L[4].animate.set_opacity(1),
            Indicate(left_tokens_group, color=TEAL, scale_factor=1.025),
            run_time=0.32,
        )

        # -------- RIGHT: 6^18 gives eighteen threes
        self._wait_to(SEG["S03_L2d"]["start"] + 0.04)
        self._move_power_down("R", 6, run_time=0.44)
        p6 = POWER[("R", 6)]
        self._play_at(
            self._cue("S03_L2d", ["six"], 0.26) - 0.04,
            Indicate(p6["base_tile"], color=TEAL, scale_factor=1.08),
            run_time=0.24,
        )
        self._wait_to(self._cue("S03_L2d", ["18th", "eighteenth"], 0.50) - 0.42)
        chips6, chip3r = self._split_base("R", 6, 3, TEAL, run_time=0.36)
        self._play_at(
            self._cue("S03_L2d", ["18th", "eighteenth"], 0.50) - 0.02,
            Indicate(p6["exp_tile"], color=GOLD, scale_factor=1.18),
            run_time=0.24,
        )
        right_tokens_v = self._emit_tokens(18, 0, chip3r.get_center(), "R", TEAL, "3",
                                           final_total=18, run_time=0.92, lag_ratio=0.13)
        self._play(
            FadeIn(self.right_expr3, scale=0.8),
            run_time=0.22,
        )
        self.check3 = self._make_check([0, GRID_CY, 0])
        self._play(
            FadeIn(self.check3, scale=0.7),
            Indicate(left_tokens_group, color=TEAL, scale_factor=1.03),
            Indicate(right_tokens_v, color=TEAL, scale_factor=1.03),
            run_time=0.36,
        )
        self._play(
            *[FadeOut(c) for c in chips6],
            p6["base_tile"].animate.set_opacity(1.0),
            run_time=0.18,
        )
        self._return_power("R", 6, run_time=0.26)

        # collapse into the first tally row + restore equation
        self._wait_to(SEG["S03_L2d"]["end"] + 0.22)
        self.row_chip3 = self._collapse_to_summary_row(
            3, ROW3_Y, self.left_expr3, self.right_expr3, self.check3,
            [left_tokens_group, more_L, right_tokens_v], TEAL, run_time=0.46,
        )
        self._restore_equation_opacity(run_time=0.26)

    # ------------------------------------------------------------------ S03 L3: fives
    def _s03_fives(self):
        active = {("L", 10), ("R", 5), ("R", 20)}
        # Anticipation beat: dim non-fives and show two empty tally panels with "?".
        self.five_ghosts = []
        for side in ("L", "R"):
            cx = -GRID_CX if side == "L" else GRID_CX
            rect = DashedVMobject(
                RoundedRectangle(width=2.05, height=1.25, corner_radius=0.12,
                                 stroke_color=ORANGE, stroke_width=2.0,
                                 fill_opacity=0.0),
                num_dashes=14, dashed_ratio=0.5).move_to([cx, GRID_CY, 0])
            rect.set_stroke(opacity=0.55)
            q = MathTex("?", font_size=64, color=ORANGE).move_to([cx, GRID_CY, 0])
            self.five_ghosts.extend([rect, q])
        self._play_at(
            SEG["S03_L3a"]["start"] + 0.02,
            Transform(self.prime_chips[3],
                      FactorChip(3, MUTED, size=0.40, filled=False, text_color=MUTED)
                      .move_to(self.prime_pos[3])),
            Transform(self.prime_chips[5],
                      FactorChip(5, ORANGE, size=0.40).move_to(self.prime_pos[5])),
            *[t.animate.set_opacity(1.0 if (p["side"], p["base"]) in active else 0.30)
              for p in POWERS for t in (p["base_tile"], p["exp_tile"])],
            LaggedStart(*[FadeIn(g, scale=0.85) for g in self.five_ghosts], lag_ratio=0.2),
            run_time=0.52,
        )
        self._play(
            *[Indicate(VGroup(p["base_tile"], p["exp_tile"]), color=ORANGE, scale_factor=1.05)
              for p in POWERS if (p["side"], p["base"]) in active],
            run_time=0.22, lag_ratio=0.25,
        )
        self._play_at(SEG["S03_L3b"]["start"] - 0.24,
                      *[FadeOut(g) for g in self.five_ghosts], run_time=0.20)

        # -------- LEFT: 10^22 gives twenty-two fives
        self._wait_to(SEG["S03_L3b"]["start"] + 0.02)
        self._move_power_down("L", 10, run_time=0.42)
        p10 = POWER[("L", 10)]
        chips10, chip5 = self._split_base("L", 10, 5, ORANGE, run_time=0.32)
        self._play_at(
            self._cue("S03_L3b", ["22nd", "twenty-second"], 0.44) - 0.06,
            Indicate(p10["exp_tile"], color=GOLD, scale_factor=1.18),
            run_time=0.20,
        )
        positions_L5, label_y5 = grid_layout(22, "L")
        self.left_expr5 = VGroup(MathTex("22", font_size=46, color=INK))
        self.left_expr5.move_to([-GRID_CX, label_y5, 0])
        self._wait_to(self._cue("S03_L3b", ["22nd", "twenty-second"], 0.44) + 0.04)
        left_tokens_v = self._emit_tokens(22, 0, chip5.get_center(), "L", ORANGE, "5",
                                          final_total=22, run_time=0.95, lag_ratio=0.10)
        self._play(
            FadeIn(self.left_expr5, scale=0.8),
            run_time=0.22,
        )
        self._play(
            *[FadeOut(c) for c in chips10],
            p10["base_tile"].animate.set_opacity(1.0),
            run_time=0.18,
        )
        self._return_power("L", 10, run_time=0.32)

        # -------- RIGHT: 5^9 gives nine, then 20^13 gives thirteen
        self._wait_to(SEG["S03_L3c"]["start"] + 0.02)
        self._move_power_down("R", 5, run_time=0.40)
        p5 = POWER[("R", 5)]
        self._play_at(
            self._cue("S03_L3c", ["5", "five"], 0.24) - 0.04,
            Indicate(p5["base_tile"], color=ORANGE, scale_factor=1.12),
            run_time=0.22,
        )
        self._play_at(
            self._cue("S03_L3c", ["9th", "ninth"], 0.46) - 0.04,
            Indicate(p5["exp_tile"], color=GOLD, scale_factor=1.18),
            run_time=0.22,
        )
        self.right_expr5, e5R = expr_parts(["9", "+", "13", "=", "22"],
                                           ["ORANGE", "INK", "ORANGE", "INK", "GOLD"])
        for idx in (1, 2, 3, 4):
            e5R[idx].set_opacity(0)
        self.right_expr5.move_to([GRID_CX, label_y5, 0])
        right_tokens9 = self._emit_tokens(9, 0, p5["base_tile"].get_center(), "R",
                                          ORANGE, "5", final_total=22,
                                          run_time=0.55, lag_ratio=0.12)
        self._play(
            FadeIn(self.right_expr5),
            e5R[0].animate.set_opacity(1),
            run_time=0.20,
        )
        # return 5^9 and bring 20^13 down
        self._return_power("R", 5, run_time=0.26)
        self._move_power_down("R", 20, run_time=0.40)
        p20 = POWER[("R", 20)]
        chips20, chip5b = self._split_base("R", 20, 5, ORANGE, run_time=0.30)
        self._play(
            Indicate(p20["exp_tile"], color=GOLD, scale_factor=1.16),
            run_time=0.22,
        )
        right_tokens13 = self._emit_tokens(13, 9, chip5b.get_center(), "R",
                                           ORANGE, "5", final_total=22,
                                           run_time=0.62, lag_ratio=0.12)
        self._play(
            e5R[1].animate.set_opacity(1),
            e5R[2].animate.set_opacity(1),
            run_time=0.22,
        )
        self.check5 = self._make_check([0, GRID_CY, 0])
        self._play_at(
            self._cue("S03_L3c", ["22"], 0.72) - 0.06,
            e5R[3].animate.set_opacity(1),
            e5R[4].animate.set_opacity(1),
            FadeIn(self.check5, scale=0.7),
            Indicate(left_tokens_v, color=ORANGE, scale_factor=1.03),
            Indicate(right_tokens9, color=ORANGE, scale_factor=1.03),
            run_time=0.32,
        )
        self._play(
            *[FadeOut(c) for c in chips20],
            p20["base_tile"].animate.set_opacity(1.0),
            run_time=0.18,
        )
        self._return_power("R", 20, run_time=0.30)
        self._wait_to(SEG["S03_L3c"]["end"] + 0.05)
        self.row_chip5 = self._collapse_to_summary_row(
            5, ROW5_Y, self.left_expr5, self.right_expr5, self.check5,
            [left_tokens_v, right_tokens9, right_tokens13], ORANGE, run_time=0.46,
        )
        self._restore_equation_opacity(run_time=0.34)

    # ------------------------------------------------------------------ S03 L4: twos
    def _s03_twos(self):
        self._play_at(
            SEG["S03_L4a"]["start"] + 0.02,
            Transform(self.prime_chips[5],
                      FactorChip(5, MUTED, size=0.40, filled=False, text_color=MUTED)
                      .move_to(self.prime_pos[5])),
            Transform(self.prime_chips[2],
                      FactorChip(2, TWOS, size=0.40).move_to(self.prime_pos[2])),
            run_time=0.30,
        )
        # Faint glow around every even base (twos are everywhere).
        self.even_glows = []
        for p in POWERS:
            if p["base"] % 2 == 0:
                glow = SurroundingRectangle(
                    p["base_tile"], color=TWOS, buff=0.07, corner_radius=0.10,
                    stroke_width=2.8, stroke_opacity=0.95,
                )
                glow.set_z_index(Z_BACKDROP, family=True)  # behind base and exponent
                self.even_glows.append(glow)
        self._play(
            LaggedStart(*[Create(g) for g in self.even_glows], lag_ratio=0.08),
            run_time=0.68,
        )

        # "Twos are everywhere" — a small stream of 2s leaves the even bases.
        stream = []
        for side in ("L", "R"):
            cx = -3.45 if side == "L" else 3.45
            target = np.array([cx, 0.15, 0.0])
            bases = [p for p in POWERS if p["side"] == side and p["base"] % 2 == 0]
            for i, p in enumerate(bases):
                for k in range(3):
                    tok = FactorChip(2, TWOS, size=0.27, filled=True, text_color=INK)
                    tok.move_to(target + np.array([(-0.32 + 0.32 * k), 0.40, 0.0]))
                    stream.append((p["base_tile"].get_center(), tok))

        t_stream = self._cue("S03_L4b", ["everywhere"], 0.28) - 0.05
        anims = [FadeIn(tok, target_position=src, scale=0.45) for src, tok in stream]
        self._play_at(t_stream, LaggedStart(*anims, lag_ratio=0.045), run_time=1.35)
        self._play(FadeOut(VGroup(*[t for _, t in stream])), run_time=0.26)

        # ---- paired counters that count up to 137 (the scripted total)
        self.trackers = {s: ValueTracker(0) for s in ("L", "R")}
        self.counters = {}
        for side, cx in (("L", -3.45), ("R", 3.45)):
            num = Integer(0, font_size=112, color=TWOS, num_decimal_places=0)
            num.move_to([cx, -0.20, 0])
            num.add_updater(lambda m, tr=self.trackers[side]: m.set_value(int(round(tr.get_value()))))
            self.counters[side] = num
        t_total = self._cue("S03_L4b", ["total"], 0.34) - 0.06
        self._play_at(
            t_total,
            FadeIn(self.counters["L"], scale=0.85),
            FadeIn(self.counters["R"], scale=0.85),
            run_time=0.34,
        )
        t_137 = self._cue("S03_L4b", ["137"], 0.64) - 0.06
        self._play(
            self.trackers["L"].animate.set_value(137),
            self.trackers["R"].animate.set_value(137),
            run_time=max(0.65, t_137 - self._now() + 0.04),
        )
        self._play(
            Indicate(self.counters["L"], color=INK, scale_factor=1.08),
            Indicate(self.counters["R"], color=INK, scale_factor=1.08),
            run_time=0.40,
        )
        self.check2 = self._make_check([0, -0.20, 0], dimmed=True)
        self.twos_later = caption("we'll come back", size=28, color=MUTED).move_to([0, -0.74, 0])
        self._play_at(
            self._cue("S03_L4b", ["each"], 0.78) - 0.06,
            FadeIn(self.check2, scale=0.7),
            run_time=0.32,
        )
        self._play_at(
            SEG["S03_L4c"]["start"] + 0.04,
            FadeIn(self.twos_later, shift=UP * 0.06),
            run_time=0.34,
        )

        # "where the real difficulty lives" — the twos row becomes the dimmed third tally.
        t_fin = self._cue("S03_L4c", ["real"], 0.62) - 0.12
        self._play_at(
            t_fin,
            Indicate(self.counters["L"], color=TWOS, scale_factor=1.06),
            Indicate(self.counters["R"], color=TWOS, scale_factor=1.06),
            Indicate(self.check2, color=TWOS, scale_factor=1.10),
            run_time=0.50,
        )
        self._play(*[FadeOut(g) for g in self.even_glows], run_time=0.30)
        self._wait_to(SEG["S03_L4c"]["end"] + 0.05)
        for num in self.counters.values():
            num.clear_updaters()
        self.row_chip2 = self._collapse_twos()

    def _collapse_twos(self):
        chip = FactorChip(2, TWOS, size=0.32, filled=True, text_color=INK).move_to([-5.15, ROW2_Y, 0])
        self.play(
            self.counters["L"].animate.scale(0.42).move_to([-3.45, ROW2_Y, 0]),
            self.counters["R"].animate.scale(0.42).move_to([3.45, ROW2_Y, 0]),
            self.check2.animate.scale(0.62).move_to([0, ROW2_Y, 0]),
            FadeOut(self.twos_later, shift=UP * 0.12),
            FadeIn(chip, shift=RIGHT * 0.08),
            run_time=0.44,
        )
        self.clock = self._now()
        self.summary_objs.extend([self.counters["L"], self.counters["R"], self.check2, chip])
        return chip

    # ------------------------------------------------------------------ S03 L5: other primes
    def _s03_other_primes(self):
        self._wait_to(SEG["S03_L5a"]["start"] + 0.08)
        chips = [
            FactorChip(q, MUTED, size=0.44, filled=False, text_color=MUTED)
            for q in OTHER_PRIMES
        ]
        self.other_chips = VGroup(*chips).arrange(RIGHT, buff=0.30).move_to([0, -0.18, 0])
        self.other_caption = caption("no other prime divides any base", size=36, color=MUTED)
        self.other_caption.move_to([0, -0.92, 0])
        self._play_at(
            self._cue("S03_L5b", ["no"], 0.10) - 0.06,
            LaggedStart(*[FadeIn(c, scale=0.7) for c in chips], lag_ratio=0.14),
            FadeIn(self.other_caption, shift=UP * 0.06),
            run_time=0.70,
        )
        self._play_at(
            self._cue("S03_L5b", ["anywhere"], 0.52) - 0.05,
            Indicate(self.other_chips, color="#B5B5B5", scale_factor=1.05),
            run_time=0.36,
        )

    # ------------------------------------------------------------------ S03 L6: missing 7
    def _s03_mystery(self):
        self._play_at(
            SEG["S03_L6a"]["start"] + 0.05,
            FadeOut(self.other_caption),
            run_time=0.32,
        )
        # 7, 11, 13, 17, 19 are among the 22 number tiles in the bottom rack.
        self.rings = {}
        t7 = self._cue("S03_L6b", ["7", "seven"], 0.10) - 0.04
        self.ring7 = SurroundingRectangle(
            self.slots[7], color=GOLD, buff=0.075, corner_radius=0.11, stroke_width=3.2,
        )
        self._play_at(
            t7,
            Create(self.ring7),
            Indicate(self.slots[7], color=GOLD, scale_factor=1.28),
            run_time=0.50,
        )
        # pulse the remaining primes in the rack as they are spoken
        for q, tok in ((11, "11"), (13, "13"), (17, "17"), (19, "19")):
            when = self._cue("S03_L6c", [tok], 0.5) - 0.04
            ring = SurroundingRectangle(
                self.slots[q], color=GOLD, buff=0.075, corner_radius=0.11,
                stroke_width=2.2, stroke_opacity=0.85,
            )
            self.rings[q] = ring
            self._play_at(
                when,
                Create(ring),
                Indicate(self.slots[q], color=GOLD, scale_factor=1.22),
                run_time=0.36,
            )
        # "Where did seven go?" — dim everything except the 7 tile and ring.
        t_where = self._cue("S03_L6d", ["7", "seven"], 0.20) - 0.06
        self.qmark7 = MathTex("?", font_size=68, color=GOLD).move_to([-2.52, -2.86, 0])
        equation = [self.tiles[m] for m in range(1, N_NUMBERS + 1)] + \
                   list(self.dots) + [self.eq_sign, self.left_label, self.right_label,
                                      self.n11_badge]
        dim_objs = equation + self.summary_objs + [self.other_chips] + \
                   [self.rings[q] for q in (11, 13, 17, 19)] + \
                   [self.slots[m] for m in range(1, N_NUMBERS + 1) if m != 7]
        self._play_at(
            t_where,
            *[o.animate.set_opacity(0.24) for o in dim_objs],
            FadeIn(self.qmark7, scale=0.6),
            run_time=0.45,
        )
        # hold on the mystery for the scripted 4 s pause with a gentle pulse
        t_hold_start = self._now() + 0.15
        self._play_at(
            t_hold_start,
            self.ring7.animate(rate_func=there_and_back).scale(1.10),
            self.qmark7.animate(rate_func=there_and_back).scale(1.10),
            run_time=1.30,
        )
        self._play_at(
            t_hold_start + 1.55,
            self.ring7.animate(rate_func=there_and_back).scale(1.10),
            self.qmark7.animate(rate_func=there_and_back).scale(1.10),
            run_time=1.30,
        )
        self._wait_to(TOTAL - 0.85)

    def _finish(self):
        self._clear_except(run_time=0.82)
        self._wait_to(TOTAL)
