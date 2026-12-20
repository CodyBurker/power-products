#!/usr/bin/env python3
"""S20 preview: "Every n" (revised 22-scene script).

Rows of research/beautiful/EXPLAINER_SCRIPT.md implemented beat by beat:

  1. "So where does that leave the original puzzle?"  -> number line n = 3 .. inf
     (log axis with ticks at 3, 4096, 10^4, 10^5 and an arrow to infinity).
  2. "From four thousand ninety-six on ..."           -> [4096, inf) fills green
     with the label "the construction, proved for all n >= 4096".
  3. "Below that line ..."                            -> [3, 4095] fills blue with
     "4093 checked certificates (earlier method)"; a green check scans the
     certificates on "Lean checks each one"; the two segments join on "That
     closes the gap." with the banner "every n >= 3 [check]" and a 2 s pause.
  4. "And our board of eleven? ..."                   -> the two proof ranges stay
     visible.  Dot 11 and the n = 11 board (all 22 numbers once) appear; on
     "The rule already works there" the SAME 22 tokens physically move into
     their base (blue) and exponent (gold) roles.  4096's boundary pulse marks
     "where the guarantee kicks in".  On "Smaller boards can work beautifully
     too" the n = 48 board (all 96 numbers once) does the same, so the scene
     never implies the construction fails below the cutoff.

Every number 1..2n on each example board is one physical token tracked by the
shared video/tile_invariants.TileLedger (one ledger per board: n = 11 and
n = 48).  No token is ever duplicated: role changes are Transforms of the same
mobject.  All displayed integers come from video/s20/data/s20_data.json,
written by make_data.py from the verified research/beautiful/explainer files.
"""

from __future__ import annotations

import json
import math
import os
import sys
from collections import Counter
from pathlib import Path

import numpy as np
from manim import *  # noqa: F401,F403

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))

from components import (  # noqa: E402
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, TEAL, ORANGE, GREEN,
    SILVER, SLATE, TWOS, NumberTile, check_path, caption,
)
from tile_invariants import TileConservationError, TileLedger  # noqa: E402
import s20_labels as L  # noqa: E402

TIMING_PATH = Path(os.environ.get("S20_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s20/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s20_data.json"
DATA = json.loads(DATA_PATH.read_text())
RANGE = DATA["range"]
LO = int(RANGE["lo"])
CUTOFF = int(RANGE["cutoff"])
HI_LOW = int(RANGE["hi_low"])
CERT_COUNT = int(RANGE["cert_count"])
if HI_LOW != CUTOFF - 1:
    raise SystemExit("s20_data: hi_low != cutoff - 1")
if CERT_COUNT != HI_LOW - LO + 1:
    raise SystemExit("s20_data: cert_count != hi_low - lo + 1")
if len(DATA["examples"]) != 2:
    raise SystemExit("s20_data: expected exactly two checked examples (11 and 48)")
EX_A, EX_B = DATA["examples"]
for ex in (EX_A, EX_B):
    n, N = int(ex["n"]), int(ex["N"])
    if N != 2 * n:
        raise SystemExit(f"s20_data: example n={n} has N={N} != 2n")
    if ex["count_bases"] != n or ex["count_exps"] != n:
        raise SystemExit(f"s20_data: example n={n} is not n bases + n exponents")
    if sorted(ex["bases"] + ex["exponents"]) != list(range(1, N + 1)):
        raise SystemExit(f"s20_data: example n={n} is not a permutation of 1..{N}")
    if not (LO <= n < CUTOFF):
        raise SystemExit(f"s20_data: example n={n} is outside the lower range")
if EX_A["n"] >= EX_B["n"]:
    raise SystemExit("s20_data: examples are not in increasing order")

# ---- dynamic copy (integers from data, never typed) --------------------------
GREEN_TEXT = L.GREEN_LABEL_TEMPLATE.format(cutoff=CUTOFF)
BLUE_TEXT = L.BLUE_LABEL_TEMPLATE.format(cert_count=CERT_COUNT)
JOIN_TEXT = L.JOIN_LABEL_TEMPLATE.format(lo=LO)

# ---- geometry ----------------------------------------------------------------
AXIS_Y = 0.95
X_LO = -6.45
X_1E_TOP = 5.65
LOG_MIN = math.log10(LO)
LOG_MAX = float(math.ceil(math.log10(CUTOFF)) + 1)   # one decade past the cutoff
X_SCALE = (X_1E_TOP - X_LO) / (LOG_MAX - LOG_MIN)


def x_of(n: float) -> float:
    return X_LO + (math.log10(float(n)) - LOG_MIN) * X_SCALE


X_CUT = x_of(CUTOFF)
ARROW_TIP = 6.32
X_BANDS_RIGHT = 6.12
BAND_H = 0.48
BAND_Y = AXIS_Y
BAND_LEFT_GAP = 0.075

LABEL_Y = 2.02
BRACKET_Y = 2.52
BANNER_Y = 2.95

TICK_LABEL_Y = 0.30

CARD_CY = -2.08
CARD_H = 3.55
TITLE_Y = -0.665
FOOTER_Y = -3.55
BOARD_CY = -2.12
CARD_X = {}
CARD_W = {}
for _ex in (EX_A, EX_B):
    _n = int(_ex["n"])
    _small = _n <= 20
    CARD_W[_n] = 6.10 if _small else 6.80
# place the two cards side by side, centred as a pair with a 0.40 gap
_gap = 0.40
_total_w = CARD_W[EX_A["n"]] + _gap + CARD_W[EX_B["n"]]
_x_left = -_total_w / 2
CARD_X[EX_A["n"]] = _x_left + CARD_W[EX_A["n"]] / 2
CARD_X[EX_B["n"]] = CARD_X[EX_A["n"]] + CARD_W[EX_A["n"]] / 2 + _gap + CARD_W[EX_B["n"]] / 2

Z_BACK = -4.0
Z_GLOW = -3.5
Z_AXIS = -2.5
Z_BASE = 0.0
Z_EXP = 0.8
Z_ANNOT = 1.2
Z_BADGE = 1.7


def example_layout(ex: dict) -> dict:
    """Grid geometry for one example board (derived from its verified N, n)."""
    n = int(ex["n"])
    N = int(ex["N"])
    small = n <= 20
    card_w = CARD_W[n]
    rows_init = 2 if small else 6
    cols_init = math.ceil(N / rows_init)
    block_rows = 3 if small else 6
    block_cols = max(math.ceil(ex["count_bases"] / block_rows),
                     math.ceil(ex["count_exps"] / block_rows))
    pad = 0.22
    pitch = min(0.48, (card_w - 2 * pad) / (2 * block_cols + 0.25))
    tile = 0.875 * pitch
    cx = CARD_X[n]
    # initial: row-major grid of all N tokens, 1..N
    init_pos = []
    for i in range(N):
        r, c = divmod(i, cols_init)
        init_pos.append(np.array([
            cx + (c - (cols_init - 1) / 2) * pitch,
            BOARD_CY + ((rows_init - 1) / 2 - r) * pitch,
            0.0,
        ]))
    # solved: base block on the left, exponent block on the right
    block_outer = (block_cols - 0.125) * pitch
    sep = block_outer + 0.5 * pitch
    left_cx, right_cx = cx - sep / 2, cx + sep / 2

    def block_pos(i, bcx):
        r, c = divmod(i, block_cols)
        return np.array([
            bcx + (c - (block_cols - 1) / 2) * pitch,
            BOARD_CY + ((block_rows - 1) / 2 - r) * pitch,
            0.0,
        ])

    base_pos = {m: block_pos(i, left_cx) for i, m in enumerate(ex["bases"])}
    exp_pos = {m: block_pos(i, right_cx) for i, m in enumerate(ex["exponents"])}
    # every token must physically move when it takes its role
    for m in range(1, N + 1):
        tgt = base_pos[m] if m in base_pos else exp_pos[m]
        if np.linalg.norm(tgt - init_pos[m - 1]) < 1e-3:
            raise SystemExit(f"layout bug: token {m} of n={n} does not move")
    return {
        "n": n, "N": N, "cx": cx, "card_w": card_w,
        "pitch": pitch, "tile": tile, "cols_init": cols_init,
        "init_pos": init_pos, "base_pos": base_pos, "exp_pos": exp_pos,
    }


LAYOUT = {int(ex["n"]): example_layout(ex) for ex in (EX_A, EX_B)}
EXAMPLE_BY_N = {int(ex["n"]): ex for ex in (EX_A, EX_B)}


class S20Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.tokens = {}
        self.backdrops = []
        self.annots = []
        self.glows = []
        self.ledgers = {
            int(EX_A["n"]): TileLedger(range(1, int(EX_A["N"]) + 1)),
            int(EX_B["n"]): TileLedger(range(1, int(EX_B["N"]) + 1)),
        }
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._s_line()
        self._s_green()
        self._s_blue_join()
        self._s_examples()

        if abs(self.clock - TOTAL) > 0.15:
            print(f"[S20] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S20] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s")
        self._write_audit()
        print(f"[S20] tile conservation checks passed: {len(self.audit_log)}")

    # ------------------------------------------------------------ infrastructure
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

    def _cue(self, seg_id: str, tokens, frac: float = 0.7) -> float:
        if isinstance(tokens, str):
            tokens = [tokens]
        wanted = {self._norm(t) for t in tokens}
        seg = SEG[seg_id]
        for w in TIMING.get("word_times", {}).get(seg_id, []):
            if self._norm(w["w"]) in wanted:
                return float(seg["start"]) + float(w["start"])
        return float(seg["start"]) + frac * (float(seg["end"]) - float(seg["start"]))

    def _dur(self, seg_id: str) -> float:
        seg = SEG[seg_id]
        return float(seg["end"]) - float(seg["start"])

    def _wait_to(self, target: float):
        now = self._now()
        dt = target - now
        if dt > 1e-3:
            self.wait(dt)
            now = self._now()
        elif dt < -0.06:
            print(f"[S20] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
        self.clock = now

    def _play(self, *anims, run_time: float = 0.6, **kwargs):
        self._enforce_paint_order()
        self.play(*anims, run_time=run_time, **kwargs)
        self._enforce_paint_order()
        self.clock = self._now()

    def _play_at(self, when: float, *anims, run_time: float = 0.6, **kwargs):
        self._wait_to(when)
        self._play(*anims, run_time=run_time, **kwargs)

    def _bump(self, mobj, scale: float = 1.06):
        return mobj.animate(rate_func=there_and_back).scale(scale)

    def _pulse_band(self, band, color: str, peak: float = 0.46, run_time: float = 0.42):
        return band.animate(rate_func=there_and_back).set_fill(color=color, opacity=peak)

    def _reg(self, obj, layer: str = "annot"):
        if layer == "backdrop":
            lst = self.backdrops
        elif layer == "glow":
            lst = self.glows
        else:
            lst = self.annots
        if all(x is not obj for x in lst):
            lst.append(obj)
        return obj

    def _enforce_paint_order(self):
        for m in self.backdrops:
            m.set_z_index(Z_BACK, family=True)
        for m in self.glows:
            m.set_z_index(Z_GLOW, family=True)
        for m in self.annots:
            m.set_z_index(Z_ANNOT, family=True)
        for mob in self.mobjects:
            if getattr(mob, "is_axis", False):
                mob.set_z_index(Z_AXIS, family=True)
            num = getattr(mob, "token_num", None)
            if num is None:
                continue
            board = getattr(mob, "token_board", None)
            kind = self.layer.get((board, int(num)), "base")
            mob.set_z_index(Z_EXP if kind == "exp" else Z_BASE, family=True)

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption(L.CHAPTER, size=25, color=MUTED, weight="BOLD")
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.head_n = MathTex("n", r"\geq", str(LO), font_size=42)
        self.head_n[0].set_color(BLUE)
        self.head_n[1].set_color(MUTED)
        self.head_n[2].set_color(GOLD)
        self.head_n.move_to([6.02, 3.62, 0])
        self._reg(self.head_n)
        self.add(self.chapter, self.head_n)

    # ------------------------------------------------- 1. number line n = 3..inf
    def _s_line(self):
        self.axis = Arrow(
            [X_LO, AXIS_Y, 0], [ARROW_TIP, AXIS_Y, 0], buff=0,
            stroke_color=INK, stroke_width=2.6, tip_length=0.24,
            max_tip_length_to_length_ratio=0.05,
        )
        self.axis.is_axis = True
        self.axis.set_z_index(Z_AXIS, family=True)
        self._audit("open (number line only)", boards=[])

        # bands (created early, hidden until their narration beat)
        self.green_band_full = RoundedRectangle(
            width=X_BANDS_RIGHT - X_CUT, height=BAND_H, corner_radius=0.09,
            stroke_color=GREEN, stroke_width=2.2,
            fill_color=GREEN, fill_opacity=0.26,
        ).move_to([(X_CUT + X_BANDS_RIGHT) / 2, BAND_Y, 0])
        self._reg(self.green_band_full, "backdrop")

        self.blue_band_hi = X_CUT - BAND_LEFT_GAP
        self.blue_band = RoundedRectangle(
            width=self.blue_band_hi - X_LO, height=BAND_H, corner_radius=0.09,
            stroke_color=BLUE, stroke_width=2.2,
            fill_color=BLUE, fill_opacity=0.26,
        ).move_to([(X_LO + self.blue_band_hi) / 2, BAND_Y, 0])
        self._reg(self.blue_band, "backdrop")
        self.blue_band_full = RoundedRectangle(
            width=X_CUT - X_LO, height=BAND_H, corner_radius=0.09,
            stroke_color=BLUE, stroke_width=2.2,
            fill_color=BLUE, fill_opacity=0.26,
        ).move_to([(X_LO + X_CUT) / 2, BAND_Y, 0])
        self._reg(self.blue_band_full, "backdrop")

        # boundary line at the cutoff
        self.cut_glow = Rectangle(
            width=0.20, height=1.18, stroke_width=0,
            fill_color=GOLD, fill_opacity=0.0,
        ).move_to([X_CUT, 1.02, 0])
        self._reg(self.cut_glow, "glow")
        self.cut_line = DashedLine(
            [X_CUT, 0.47, 0], [X_CUT, 1.58, 0], dash_length=0.10,
            stroke_color=GOLD, stroke_width=2.4, stroke_opacity=0.85,
        )
        self._reg(self.cut_line)

        # ticks + labels
        decade_ks = list(range(int(math.floor(math.log10(CUTOFF))) + 1, int(LOG_MAX) + 1))
        tick_vals = [LO, CUTOFF] + [10 ** k for k in decade_ks]
        self.ticks = VGroup()
        self.tick_labels = {}
        for val in tick_vals:
            x = x_of(val)
            is_cut = val == CUTOFF
            t = Line([x, AXIS_Y - 0.26, 0], [x, 0.55 if not is_cut else 0.48, 0],
                     stroke_color=INK, stroke_width=2.2, stroke_opacity=0.85)
            self.ticks.add(t)
            if val == LO:
                lab = MathTex(str(LO), font_size=30, color=INK)
            elif is_cut:
                lab = MathTex(str(CUTOFF), font_size=30, color=INK)
            else:
                k = int(round(math.log10(val)))
                lab = MathTex(f"10^{{{k}}}", font_size=30, color=INK)
            lab.move_to([x, TICK_LABEL_Y, 0])
            self._reg(lab)
            self.tick_labels[val] = lab
            self.ticks.add(lab)
        self.inf_label = MathTex(r"\infty", font_size=34, color=INK)
        self.inf_label.move_to([6.30, TICK_LABEL_Y, 0])
        self._reg(self.inf_label)
        self.ticks.add(self.inf_label)
        self.log_cap = caption("log scale", size=21, color=MUTED)
        self.log_cap.move_to([X_LO + 0.10, 1.42, 0], aligned_edge=LEFT)
        self._reg(self.log_cap)

        # L1: draw the line, then ticks and labels
        t0 = SEG["S20_L1"]["start"]
        self._play_at(t0 + 0.08, Create(self.axis), run_time=1.35)
        self._play_at(max(self._now() + 0.02, t0 + 1.45),
                      FadeIn(self.ticks),
                      FadeIn(self.log_cap),
                      run_time=0.62)
        self._wait_to(SEG["S20_L2a"]["start"] - 0.02)

    # --------------------------------------------- 2. green [4096, inf) + label
    def _s_green(self):
        t2a = SEG["S20_L2a"]["start"]
        # boundary line and green range fill
        self._play_at(max(self._now() + 0.02, t2a + 0.06),
                      FadeIn(self.cut_line), run_time=0.30)
        self._play_at(max(self._now() + 0.02, t2a + 0.40),
                      Create(self.green_band_full),
                      self._bump(self.tick_labels[CUTOFF], 1.10),
                      run_time=1.10)

        self.green_label = VGroup(
            caption(L.GREEN_LABEL_LINES[0], size=32, color=GREEN),
            caption(L.GREEN_LABEL_LINES[1].format(cutoff=CUTOFF), size=32, color=GREEN),
        ).arrange(DOWN, buff=0.08)
        self.green_label.label_text = GREEN_TEXT
        self._assert_label_text(self.green_label, GREEN_TEXT)
        self.green_label.move_to([(X_CUT + X_BANDS_RIGHT) / 2, LABEL_Y, 0])
        self._reg(self.green_label)

        t2b = SEG["S20_L2b"]["start"]
        self._play_at(max(self._now() + 0.02, t2b + 0.05),
                      FadeIn(self.green_label, shift=UP * 0.04), run_time=0.40)

        t_inf = self._cue("S20_L2b", ["infinitely"], 0.38)
        self._play_at(max(self._now() + 0.02, t_inf - 0.06),
                      self._pulse_band(self.green_band_full, GREEN, 0.44),
                      self._bump(self.green_label, 1.05),
                      run_time=0.42)
        t_boards = self._cue("S20_L2b", ["boards"], 0.74)
        self._play_at(max(self._now() + 0.02, t_boards - 0.06),
                      self._pulse_band(self.green_band_full, GREEN, 0.42),
                      self._bump(self.green_label, 1.04),
                      run_time=0.38)

        # "It proves there's room, every number gets used once, and the final
        # balance is exact.": the green construction pulses on each claim.
        for seg, word, frac, peak in (
            ("S20_L2c1", "room", 0.60, 0.42),
            ("S20_L2c2", "once", 0.62, 0.42),
            ("S20_L2c3", "exact", 0.63, 0.48),
        ):
            t = self._cue(seg, [word], frac)
            self._play_at(max(self._now() + 0.02, t - 0.08),
                          self._pulse_band(self.green_band_full, GREEN, peak),
                          self._bump(self.green_label, 1.05),
                          run_time=0.40)
        self._wait_to(SEG["S20_L3a"]["start"] - 0.02)

    # ------------------------------------------ 3. blue [3, 4095], Lean checks, join
    def _s_blue_join(self):
        t3a = SEG["S20_L3a"]["start"]
        # "Below that line," -> soft glow behind the cutoff line
        self._play_at(max(self._now() + 0.02, t3a + 0.06),
                      self.cut_glow.animate.set_fill(color=GOLD, opacity=0.22),
                      self._bump(self.tick_labels[CUTOFF], 1.10),
                      run_time=0.34)
        self._play_at(max(self._now() + 0.02, SEG["S20_L3a"]["end"] - 0.12),
                      self.cut_glow.animate.set_fill(color=GOLD, opacity=0.0),
                      run_time=0.26)

        # L3b: blue range fills from 3 towards 4095
        self.blue_label = VGroup(
            caption(L.BLUE_LABEL_LINES[0].format(cert_count=CERT_COUNT), size=32, color=BLUE),
            caption(L.BLUE_LABEL_LINES[1], size=32, color=BLUE),
        ).arrange(DOWN, buff=0.08)
        self.blue_label.label_text = BLUE_TEXT
        self._assert_label_text(self.blue_label, BLUE_TEXT)
        self.blue_label.move_to([(X_LO + X_CUT) / 2, LABEL_Y, 0])
        self._reg(self.blue_label)

        t_fill = self._cue("S20_L3b", ["size"], 0.34)
        self._play_at(max(self._now() + 0.02, t_fill - 0.05),
                      GrowFromEdge(self.blue_band, LEFT),
                      run_time=1.50)
        self._play_at(max(self._now() + 0.02, t_fill + 1.55),
                      FadeIn(self.blue_label, shift=UP * 0.04),
                      run_time=0.38)

        # L3c: "Lean checks each one." -> a green check scans the blue range
        seg = "S20_L3c"
        t_check = SEG[seg]["start"] + 0.06
        self.scan_badge = VGroup(
            Circle(radius=0.155, stroke_color=GREEN, stroke_width=2.4,
                   fill_color="#17251B", fill_opacity=1.0),
            check_path(center=ORIGIN, scale=0.095, color=GREEN, stroke_width=3.0),
        )
        self.scan_badge.move_to([X_LO + 0.34, AXIS_Y, 0])
        self._reg(self.scan_badge)
        self._play_at(max(self._now() + 0.02, t_check),
                      FadeIn(self.scan_badge, scale=0.75),
                      self._bump(self.blue_label, 1.05),
                      run_time=0.22)
        end_x = self.blue_band_hi - 0.34
        dur_move = max(0.6, self._dur(seg) - 0.45)
        self._play_at(max(self._now() + 0.02, t_check + 0.22),
                      self.scan_badge.animate.move_to([end_x, AXIS_Y, 0]),
                      run_time=dur_move, rate_func=smooth)
        self._play_at(max(self._now() + 0.02, self._now() + 0.03),
                      FadeOut(self.scan_badge), run_time=0.20)

        # L3d: "That closes the gap." -> blue reaches the cutoff, segments join
        t3d = SEG["S20_L3d"]["start"]
        self._play_at(max(self._now() + 0.02, t3d + 0.05),
                      Transform(self.blue_band, self.blue_band_full),
                      run_time=0.30)

        self.bracket = VGroup(
            Line([X_LO, BRACKET_Y, 0], [X_BANDS_RIGHT, BRACKET_Y, 0],
                 stroke_color=GREEN, stroke_width=2.2, stroke_opacity=0.85),
            Line([X_LO, BRACKET_Y, 0], [X_LO, BRACKET_Y - 0.12, 0],
                 stroke_color=GREEN, stroke_width=2.2, stroke_opacity=0.85),
            Line([X_BANDS_RIGHT, BRACKET_Y, 0], [X_BANDS_RIGHT, BRACKET_Y - 0.12, 0],
                 stroke_color=GREEN, stroke_width=2.2, stroke_opacity=0.85),
        )
        self._reg(self.bracket)
        self.join_txt = caption(JOIN_TEXT, size=44, color=GREEN, weight="BOLD")
        self.join_pill = RoundedRectangle(
            width=self.join_txt.width + 0.85, height=0.80, corner_radius=0.40,
            stroke_color=GREEN, stroke_width=2.4,
            fill_color="#18251C", fill_opacity=0.95,
        ).move_to([0.0, BANNER_Y, 0])
        self.join_txt.move_to([0.0, BANNER_Y, 0])
        self._reg(self.join_pill, "backdrop")
        self._reg(self.join_txt)

        t_closes = self._cue("S20_L3d", ["closes"], 0.13)
        self._play_at(max(self._now() + 0.02, t_closes - 0.04),
                      Create(self.bracket),
                      FadeIn(self.join_pill, scale=0.92),
                      FadeIn(self.join_txt, scale=0.92),
                      run_time=0.38)
        self._play_at(max(self._now() + 0.02, self._now() + 0.03),
                      self._pulse_band(self.blue_band, BLUE, 0.50),
                      self._pulse_band(self.green_band_full, GREEN, 0.50),
                      self._bump(self.blue_label, 1.05),
                      self._bump(self.green_label, 1.05),
                      self._bump(self.join_txt, 1.06),
                      run_time=0.42)
        # Script: PAUSE 2 s (exact silence after "That closes the gap.").
        self._wait_to(SEG["S20_L4a"]["start"] - 0.02)

    # ---------------------------------------------- 4. checked examples 11 and 48
    def _assert_label_text(self, group, expected: str):
        got = getattr(group, "label_text", None)
        if got != expected:
            raise SystemExit(f"on-screen label mismatch: {got!r} != {expected!r}")

    def _make_card(self, ex: dict) -> dict:
        n = int(ex["n"])
        N = int(ex["N"])
        lay = LAYOUT[n]
        cx, w = lay["cx"], lay["card_w"]
        frame = RoundedRectangle(
            width=w, height=CARD_H, corner_radius=0.20,
            stroke_color="#B8B8B8", stroke_width=2.2,
            fill_color="#1F1F1F", fill_opacity=0.94,
        ).move_to([cx, CARD_CY, 0])
        self._reg(frame, "backdrop")

        mtex = MathTex("n", "=", str(n), font_size=30)
        mtex[0].set_color(BLUE)
        mtex[1].set_color(MUTED)
        mtex[2].set_color(GOLD)
        chk = caption("✓", size=24, color=GREEN, weight="BOLD")
        tag = caption(L.CHECK_TAG, size=24, color=INK)
        title = VGroup(mtex, chk, tag).arrange(RIGHT, buff=0.16)
        title.move_to([cx, TITLE_Y, 0])
        self._reg(title)

        tokens = {}
        for m in range(1, N + 1):
            tok = NumberTile(m, size=lay["tile"], state="neutral").move_to(
                lay["init_pos"][m - 1])
            tok.token_num = m
            tok.token_board = n
            tok.is_badge = False
            self.layer[(n, m)] = "base"
            self.tokens[(n, m)] = tok
            tokens[m] = tok

        footer = VGroup(
            caption("rule works", size=22, color=GREEN, weight="BOLD"),
            caption("·", size=22, color=MUTED),
            caption(f"{ex['count_bases']} bases", size=22, color=BLUE, weight="BOLD"),
            caption("·", size=22, color=MUTED),
            caption(f"{ex['count_exps']} exponents", size=22, color=GOLD, weight="BOLD"),
        ).arrange(RIGHT, buff=0.10).move_to([cx, FOOTER_Y, 0])
        self._reg(footer)

        return {
            "ex": ex, "n": n, "N": N, "lay": lay, "cx": cx,
            "frame": frame, "title": title, "tokens": tokens, "footer": footer,
        }

    def _solve_card(self, card: dict, when: float, run_time: float = 0.85):
        ex = card["ex"]
        n = card["n"]
        N = card["N"]
        lay = card["lay"]
        tile = lay["tile"]
        transforms = []
        for m in range(1, N + 1):
            tok = card["tokens"][m]
            if m in lay["base_pos"]:
                target = NumberTile(m, size=tile, state="base").move_to(lay["base_pos"][m])
            else:
                target = NumberTile(m, size=tile, state="exponent").move_to(lay["exp_pos"][m])
                self.layer[(n, m)] = "exp"
            transforms.append(Transform(tok, target))
        self._play_at(max(self._now() + 0.02, when), *transforms, run_time=run_time)
        ledger = self.ledgers[n]
        for m in ex["exponents"]:
            ledger.move(m, "pool")
        self._audit_solution(f"n={n} solved: {len(ex['exponents'])} exponents physically moved",
                             ex, ledger)

    def _s_examples(self):
        # ----- L4a: "And our board of eleven?" ---------------------------------
        t4a = SEG["S20_L4a"]["start"]
        card11 = self._make_card(EX_A)
        n_a = card11["n"]
        self._play_at(max(self._now() + 0.02, t4a + 0.08),
                      FadeIn(card11["frame"]),
                      FadeIn(card11["title"]),
                      *[FadeIn(t) for t in card11["tokens"].values()],
                      run_time=0.45)
        self._audit(f"n={n_a} board unsolved", boards=[n_a])

        x_a = x_of(card11["n"])
        self.dot_a = Dot([x_a, AXIS_Y, 0], radius=0.10, color=GOLD,
                         fill_opacity=1.0, stroke_width=0)
        self.dot_a.set_stroke(BG, width=1.5)
        self._reg(self.dot_a)
        self.axis_lab_a = MathTex(str(card11["n"]), font_size=30, color=GOLD)
        self.axis_lab_a.move_to([x_a, TICK_LABEL_Y, 0])
        self._reg(self.axis_lab_a)
        t_eleven = self._cue("S20_L4a", ["eleven", "eleventh", "11"], 0.55)
        self._play_at(max(self._now() + 0.02, t_eleven - 0.05),
                      FadeIn(self.dot_a, scale=0.6),
                      FadeIn(self.axis_lab_a, scale=0.8),
                      run_time=0.34)

        # ----- L4b: "The rule already works there." ----------------------------
        t4b = SEG["S20_L4b"]["start"]
        t_rule = self._cue("S20_L4b", ["rule"], 0.08)
        self._solve_card(card11, max(self._now() + 0.02, t_rule + 0.02), run_time=0.82)
        self._audit(f"n={n_a} solved", boards=[n_a])

        self._play_at(max(self._now() + 0.02, self._now() + 0.03),
                      FadeIn(card11["footer"], shift=UP * 0.04),
                      card11["frame"].animate.set_stroke(GOLD, width=2.6),
                      self._bump(card11["title"], 1.04),
                      run_time=0.34)
        self._play_at(max(self._now() + 0.02, self._now() + 0.03),
                      self._bump(card11["footer"], 1.06),
                      self._bump(self.dot_a, 1.15),
                      self._bump(self.axis_lab_a, 1.08),
                      run_time=0.30)

        # ----- L4c: "Four thousand ninety-six is where the guarantee kicks in."
        t4c = SEG["S20_L4c"]["start"]
        t_where = self._cue("S20_L4c", ["where"], 0.55)
        self._play_at(max(self._now() + 0.02, t4c + 0.08),
                      self.cut_glow.animate.set_fill(color=GOLD, opacity=0.22),
                      self._bump(self.tick_labels[CUTOFF], 1.10),
                      run_time=0.34)
        t_guar = self._cue("S20_L4c", ["guarantee"], 0.64)
        self._play_at(max(self._now() + 0.02, max(t_where, t_guar) - 0.10),
                      self._pulse_band(self.green_band_full, GREEN, 0.52),
                      self._bump(self.green_label, 1.06),
                      self._bump(self.tick_labels[CUTOFF], 1.08),
                      run_time=0.48)
        self._play_at(max(self._now() + 0.02, self._now() + 0.04),
                      self.cut_glow.animate.set_fill(color=GOLD, opacity=0.0),
                      run_time=0.28)

        # ----- L4d: "Smaller boards can work beautifully too." ------------------
        t4d = SEG["S20_L4d"]["start"]
        card48 = self._make_card(EX_B)
        n_b = card48["n"]
        x_b = x_of(n_b)
        self.dot_b = Dot([x_b, AXIS_Y, 0], radius=0.10, color=GOLD,
                         fill_opacity=1.0, stroke_width=0)
        self.dot_b.set_stroke(BG, width=1.5)
        self._reg(self.dot_b)
        self.axis_lab_b = MathTex(str(n_b), font_size=30, color=GOLD)
        self.axis_lab_b.move_to([x_b, TICK_LABEL_Y, 0])
        self._reg(self.axis_lab_b)
        self._play_at(max(self._now() + 0.02, t4d + 0.05),
                      FadeIn(card48["frame"]),
                      FadeIn(card48["title"]),
                      FadeIn(self.dot_b, scale=0.6),
                      FadeIn(self.axis_lab_b, scale=0.8),
                      *[FadeIn(t) for t in card48["tokens"].values()],
                      run_time=0.50)
        self._audit(f"n={n_b} board unsolved", boards=[n_a, n_b])

        self._solve_card(card48, max(self._now() + 0.02, t4d + 0.62), run_time=0.78)
        self._audit(f"n={n_b} solved", boards=[n_a, n_b])

        self._play_at(max(self._now() + 0.02, self._now() + 0.03),
                      FadeIn(card48["footer"], shift=UP * 0.04),
                      card48["frame"].animate.set_stroke(GOLD, width=2.6),
                      self._bump(card48["title"], 1.04),
                      self._bump(self.dot_b, 1.15),
                      run_time=0.32)
        self._play_at(max(self._now() + 0.02, self._now() + 0.03),
                      self._bump(card48["footer"], 1.06),
                      self._bump(card11["footer"], 1.05),
                      self._bump(self.dot_a, 1.10),
                      self._bump(self.dot_b, 1.10),
                      run_time=0.30)
        self._audit("final tableau", boards=[n_a, n_b])

        # hold, then gentle fade after the last word
        self._wait_to(max(self._now() + 0.02, SEG["S20_L4d"]["end"] + 0.05))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.55)
        self._wait_to(TOTAL)

    # ------------------------------------------------------------------- audits
    def _live_counts(self):
        counts = Counter()
        seen = set()

        def walk(mob):
            if id(mob) in seen:
                return
            seen.add(id(mob))
            num = getattr(mob, "token_num", None)
            if num is not None:
                counts[(getattr(mob, "token_board", None), int(num))] += 1
            for sm in getattr(mob, "submobjects", ()):
                walk(sm)

        for mob in self.mobjects:
            walk(mob)
        return counts

    def _audit(self, tag: str, boards=()):
        for b, ledger in self.ledgers.items():
            try:
                ledger.check()
            except TileConservationError as exc:
                raise AssertionError(f"ledger conservation failed at {tag} (n={b}):\n{exc}") from exc
        counts = self._live_counts()
        active = set(boards)
        expected = {}
        for ex in (EX_A, EX_B):
            b = int(ex["n"])
            if b in active:
                expected[b] = set(range(1, int(ex["N"]) + 1))
        problems = []
        for (b, m), c in counts.items():
            if b not in expected:
                problems.append(f"unexpected token {m} for inactive board {b}")
            elif c != 1:
                problems.append(f"token {m} of board {b} appears {c}x")
        for b, nums in expected.items():
            for m in nums:
                if counts.get((b, m), 0) != 1:
                    problems.append(f"missing token {m} of board {b}")
        if problems:
            raise AssertionError(f"live tile conservation failed at {tag}: " + "; ".join(problems))
        total = sum(len(v) for v in expected.values())
        self.audit_log.append({
            "tag": tag, "ok": True, "boards": sorted(active),
            "expected_tokens": total, "live_tokens": int(sum(counts.values())),
        })
        summary = " | ".join(
            f"n={b}: {ledger.summary()}" for b, ledger in self.ledgers.items()
        )
        print(f"[S20] tile OK ({tag}): {total} unique tokens | {summary}")

    def _audit_solution(self, tag: str, ex: dict, ledger: TileLedger):
        locs = ledger.locations()
        board = sorted(m for m, loc in locs.items() if loc == "board")
        pool = sorted(m for m, loc in locs.items() if loc == "pool")
        if board != sorted(ex["bases"]):
            raise AssertionError(f"{tag}: board tokens are not the bases")
        if pool != sorted(ex["exponents"]):
            raise AssertionError(f"{tag}: pool tokens are not the exponents")
        if any(loc not in ("board", "pool") for loc in locs.values()):
            raise AssertionError(f"{tag}: unexpected tile locations")
        self.audit_log.append({
            "tag": tag, "ok": True, "board_bases": len(board), "pool_exponents": len(pool),
        })
        print(f"[S20] roles OK ({tag}): board={len(board)} bases, pool={len(pool)} exponents")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S20",
            "range": RANGE,
            "examples": [{"n": int(ex["n"]), "N": int(ex["N"]),
                          "bases": ex["bases"], "exponents": ex["exponents"]}
                         for ex in (EX_A, EX_B)],
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "ledgers": {
                f"n{int(ex['n'])}": {
                    "n": int(ex["n"]),
                    "by_location": self.ledgers[int(ex["n"])].by_location(),
                    "summary": self.ledgers[int(ex["n"])].summary(),
                }
                for ex in (EX_A, EX_B)
            },
            "labels": {"green": GREEN_TEXT, "blue": BLUE_TEXT, "join": JOIN_TEXT},
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")
