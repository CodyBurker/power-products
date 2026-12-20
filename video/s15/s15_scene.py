#!/usr/bin/env python3
"""S15 preview: "Is there room?" (revised 22-scene script).

ILLUSTRATION, not the verified example: at n = 4096 the shorter ladder V is a
horizontal bar of 1024 rungs (4098, 4102, ..., 8190, step 4).  Following the
revised S15 rows of research/beautiful/EXPLAINER_SCRIPT.md:

  1. the ILLUSTRATION label and ladder V drawn as a bar of 1024 thin rungs;
  2. the bar fills left to right -- sixes' V-dominoes 136 (gold), free 137,
     triples' w 546 (green), fives' w 136 (purple), free 69 (white) -- then the
     camera zooms ~4x onto the last 69 rungs;
  3. a log-scale number line of n with a marker at 4096, everything left of it
     faded, caption "the tightest place";
  4. check mark next to "n >= 4096", then the scripted 2 s pause.

Every number is loaded from data/s15_data.json (exact integer arithmetic from
research/beautiful/explainer/data_room_n4096.json, the ILLUSTRATION record) or
computed from its n.  The 1024 rungs are physical tokens tracked by the shared
video/tile_invariants.TileLedger: the ledger carries every number 1..8192 once
(off-ladder numbers stay on "board", off-screen), each rung keeps one mobject
and changes strip role only by filling its own place in the bar.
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
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))

from components import (  # noqa: E402
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, TEAL, ORANGE, GREEN,
    PURPLE, SILVER, SLATE, TWOS, FactorChip, check_path, caption, side_label,
)
from tile_invariants import TileConservationError, TileLedger, check_tile_conservation  # noqa: E402

TIMING_PATH = Path(os.environ.get("S15_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s15/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s15_data.json"
DATA = json.loads(DATA_PATH.read_text())
if not DATA.get("illustration"):
    raise SystemExit("S15 expects the ILLUSTRATION n = 4096 record")
N_VAL = int(DATA["n"])
N_BOARD = int(DATA["N"])
V_META = DATA["ladder_V"]
RUNG_BOTTOM = int(V_META["bottom"])
RUNG_TOP = int(V_META["top"])
RUNG_STEP = int(V_META["step"])
V_MEMBERS = [int(m) for m in range(RUNG_BOTTOM, RUNG_TOP + 1, RUNG_STEP)]
SEGMENTS = DATA["segments"]
if len(V_MEMBERS) != int(V_META["members"]):
    raise SystemExit("ladder V member count mismatch")
if (N_VAL, N_BOARD) != (4096, 8192):
    raise SystemExit(f"unexpected n/N: {N_VAL}/{N_BOARD}")
if sum(s["count"] for s in SEGMENTS) != len(V_MEMBERS):
    raise SystemExit("strip counts do not sum to the number of rungs")
if [s["count"] for s in SEGMENTS] != [136, 137, 546, 136, 69]:
    raise SystemExit(f"unexpected strip counts: {[s['count'] for s in SEGMENTS]}")
if int(DATA["spare_rungs"]) != SEGMENTS[-1]["count"]:
    raise SystemExit("spare rungs disagree with the last free strip")

# ---- geometry ---------------------------------------------------------------
BAR_X0, BAR_X1 = -6.50, 6.50
BAR_W = BAR_X1 - BAR_X0
BAR_Y = 1.05
BAR_H = 0.56
FILL_H = 0.50
RUNG_H = 0.44
LABEL_Y = 1.70          # strip name line
COUNT_Y = 1.47          # strip count line
HEAD_Y = 2.12           # "ladder V · 1024 rungs"
RUNG_PITCH = BAR_W / len(V_MEMBERS)

AXIS_Y = -1.55
AXIS_X0, AXIS_X1 = -6.00, 6.20
K0 = int(round(np.log2(N_VAL))) - 3
K1 = int(round(np.log2(N_VAL))) + 4

ZOOM_W = 3.4
ZOOM_CENTER = np.array([6.15, 0.95, 0.0])

FINAL_Y = -2.88

# ---- explicit paint order (z_index, never creation order) -------------------
Z_BACK = -4.0
Z_FILL = -3.0
Z_GLOW = -2.5
Z_RUNG = -1.5
Z_ANNOT = 1.2
Z_TOP = 1.5

COLORS = {
    "gold": GOLD,
    "green": GREEN,
    "purple": PURPLE,
    "white": INK,
}
ROLE_LOC = {
    "sixes_v_dominoes": "ladder:V_six",
    "free_after_sixes": "ladder:V_free_1",
    "triples_w": "ladder:V_triples",
    "fives_w": "ladder:V_fives",
    "free_top": "ladder:V_free_top",
}


def rung_x(i: int) -> float:
    """Center x of rung index i (0 .. 1023)."""
    return BAR_X0 + (i + 0.5) * RUNG_PITCH


def seg_range(seg: dict) -> tuple[float, float]:
    x0 = BAR_X0 + seg["start_rung"] * RUNG_PITCH
    x1 = BAR_X0 + (seg["start_rung"] + seg["count"]) * RUNG_PITCH
    return x0, x1


def axis_x(k: int) -> float:
    return AXIS_X0 + (k - K0) * (AXIS_X1 - AXIS_X0) / (K1 - K0)


class S15Preview(MovingCameraScene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.backdrops = []
        self.fills = []
        self.rungs = []
        self.annots = []
        self.v_members = list(V_MEMBERS)
        self.v_set = set(self.v_members)

        self._header()
        self._s_bar()
        self._s_fill()
        self._s_line()
        self._s_check()

        if abs(self.clock - TOTAL) > 0.15:
            print(f"[S15] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S15] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s")
        self._write_audit()
        print(f"[S15] tile conservation checks passed: {len(self.audit_log)}")

    # ------------------------------------------------------------ infrastructure
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

    def _word_times(self, seg_id: str, token: str) -> list[float]:
        seg = SEG[seg_id]
        out = []
        for w in TIMING.get("word_times", {}).get(seg_id, []):
            if self._norm(w["w"]) == self._norm(token):
                out.append(float(seg["start"]) + float(w["start"]))
        return out

    def _cue(self, seg_id: str, tokens, frac: float = 0.7) -> float:
        """Absolute time of the first spoken token in a segment."""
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
            print(f"[S15] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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
        return mobj.animate(rate_func=there_and_back).scale(scale)

    def _reg(self, *objs):
        for o in objs:
            if all(x is not o for x in self.annots):
                self.annots.append(o)
        return objs[0] if len(objs) == 1 else objs

    def _enforce_paint_order(self):
        for m in self.backdrops:
            m.set_z_index(Z_BACK, family=True)
        for m in self.fills:
            m.set_z_index(Z_FILL, family=True)
        for m in self.rungs:
            m.set_z_index(Z_RUNG, family=True)
        for m in self.annots:
            m.set_z_index(Z_ANNOT, family=True)
        for m in getattr(self, "top_layer", []):
            m.set_z_index(Z_TOP, family=True)

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("15  ·  IS THERE ROOM?", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)

        self.illus_tag = caption("ILLUSTRATION", size=22, color=GOLD, weight="BOLD")
        self.illus_text = caption(
            f"n = {N_VAL}  (computed, not the verified example)",
            size=23, color=INK,
        )
        self.illus_sep = caption("·", size=23, color=DIM)
        self.illus_grp = VGroup(self.illus_tag, self.illus_sep, self.illus_text)
        self.illus_grp.arrange(RIGHT, buff=0.28)
        self.illus_grp.move_to([6.72, 3.63, 0.0], aligned_edge=RIGHT)
        self._reg(self.illus_grp)

        self.add(self.chapter)
        self._enforce_paint_order()

    # ----------------------------------------------------------- 1. rungs & L1
    def _s_bar(self):
        # Track of ladder V.
        self.track = Rectangle(
            width=BAR_W, height=BAR_H, stroke_color=DIM, stroke_width=2.2,
            fill_color="#1F1F1F", fill_opacity=0.95,
        ).move_to([(BAR_X0 + BAR_X1) / 2, BAR_Y, 0.0])
        self.backdrops.append(self.track)

        # 1024 rung tokens: one physical Line per member of ladder V.
        self.rung_tokens = {}
        for i, m in enumerate(self.v_members):
            x = rung_x(i)
            ln = Line([x, BAR_Y - RUNG_H / 2, 0.0], [x, BAR_Y + RUNG_H / 2, 0.0],
                      stroke_color=INK, stroke_width=1.0, stroke_opacity=0.66)
            ln.token_num = int(m)
            ln.rung_index = i
            self.rungs.append(ln)
            self.rung_tokens[int(m)] = ln

        # Heading (stays above the bar; TWOS is ladder V's colour from S05).
        self.head = caption(f"ladder V  ·  {len(self.v_members)} rungs",
                            size=27, color=TWOS, weight="BOLD")
        self.head.move_to([BAR_X0, HEAD_Y, 0.0], aligned_edge=LEFT)
        self._reg(self.head)
        self.short_tag = caption("the shorter ladder", size=22, color=MUTED)
        self.short_tag.next_to(self.head, RIGHT, buff=0.42)
        self.short_tag.align_to(self.head, DOWN)
        self._reg(self.short_tag)

        # Shared tile ledger: every number 1..2n exists once; off-ladder -> board.
        self.ledger = TileLedger(range(1, N_BOARD + 1), initial="board")
        self.bar_drawn = False

        # L1a: track + 1024 rungs draw left-to-right + ILLUSTRATION label.
        seg = "S15_L1a"
        t0 = SEG[seg]["start"]
        chunks = [VGroup(*[self.rung_tokens[m] for m in self.v_members[i:i + 32]])
                  for i in range(0, len(self.v_members), 32)]
        rt = max(0.9, min(2.1, self._dur(seg) - 0.15))
        self._play_at(max(self._now() + 0.02, t0 + 0.02),
                      Create(self.track),
                      FadeIn(self.illus_grp, shift=UP * 0.04),
                      LaggedStart(*[FadeIn(c) for c in chunks], lag_ratio=0.055),
                      run_time=rt)
        for m in self.v_members:
            self.ledger.move(m, "ladder:V")
        self.bar_drawn = True
        self._audit(f"bar of {len(self.v_members)} rungs drawn")

        # L1b: heading appears under the bar as the question is asked.
        t1b = SEG["S15_L1b"]["start"]
        self._play_at(max(self._now() + 0.02, t1b + 0.02),
                      FadeIn(self.head, shift=UP * 0.04),
                      run_time=0.40)

        # L1c: "The shorter ladder is where I'd worry."
        t1c = SEG["S15_L1c"]["start"]
        self._play_at(max(self._now() + 0.02, t1c + 0.02),
                      FadeIn(self.short_tag, shift=UP * 0.04),
                      self._bump(self.head, 1.06),
                      self.track.animate(rate_func=there_and_back)
                      .set_stroke(TWOS, width=3.2),
                      run_time=0.55)
        self._wait_to(SEG["S15_L2a"]["start"] - 0.04)

    # --------------------------------------------------------------- 2. fill L2
    def _make_strip_label(self, seg: dict, color: str):
        name = caption(seg["label"], size=18, color=color, weight="BOLD")
        count = caption(f"{seg['count']} rungs" if seg["kind"] == "filled"
                        else f"{seg['count']}", size=21, color=color, weight="BOLD")
        x0, x1 = seg_range(seg)
        cx = (x0 + x1) / 2
        name.move_to([cx, LABEL_Y + 0.03, 0])
        count.move_to([cx, COUNT_Y - 0.02, 0])
        # keep the outer labels comfortable inside their segments
        if seg["start_rung"] == 0:
            name.shift(LEFT * 0.10)
            count.shift(LEFT * 0.10)
        if x1 > BAR_X1 - 0.12:
            name.shift(LEFT * 0.10)
            count.shift(LEFT * 0.10)
        self._reg(name, count)
        return name, count

    def _s_fill(self):
        # L2a: "At four thousand ninety-six powers,"
        t2a = SEG["S15_L2a"]["start"]
        self._play_at(max(self._now() + 0.02, t2a + 0.02),
                      self._bump(self.illus_grp, 1.04),
                      self._bump(self.head, 1.04),
                      run_time=0.40)

        # Build the five strip fills (thin -> full wipe, left to right) + labels.
        self.strip_fills = []
        self.strip_labels = []
        for seg in SEGMENTS:
            color = COLORS[seg["color"]]
            x0, x1 = seg_range(seg)
            op = {"gold": 0.74, "green": 0.68, "purple": 0.80, "white": 0.30}[seg["color"]]
            full = Rectangle(
                width=x1 - x0, height=FILL_H, stroke_width=0,
                fill_color=color, fill_opacity=op,
            ).move_to([(x0 + x1) / 2, BAR_Y, 0.0])
            thin = Rectangle(
                width=1e-3, height=FILL_H, stroke_width=0,
                fill_color=color, fill_opacity=op,
            ).move_to([x0, BAR_Y, 0.0], aligned_edge=LEFT)
            self.fills.append(thin)
            name, count = self._make_strip_label(seg, color)
            self.strip_fills.append({
                "seg": seg, "mob": thin, "target": full, "op": op,
                "name": name, "count": count, "color": color,
            })
            self.strip_labels.append((name, count))

        # L2b: "watch the strips fill it up."  Segments in order, left to right.
        seg_start = SEG["S15_L2b"]["start"]
        w = max(self._now() + 0.02, seg_start + 0.03)
        plan = [
            (0.00, 0.40),
            (0.37, 0.28),
            (0.60, 0.70),
            (1.20, 0.38),
            (1.56, 0.30),
        ]
        for idx, (offset, rt) in enumerate(plan):
            item = self.strip_fills[idx]
            when = max(self._now() + 0.01, w + offset + (0.0 if idx else 0.02))
            self._play_at(when,
                          Transform(item["mob"], item["target"]),
                          FadeIn(item["name"], shift=UP * 0.03),
                          FadeIn(item["count"], shift=UP * 0.03),
                          run_time=rt)
            seg = item["seg"]
            loc = ROLE_LOC[seg["name"]]
            i0 = seg["start_rung"]
            i1 = i0 + seg["count"]
            for i in range(i0, i1):
                self.ledger.move(self.v_members[i], loc)
            self._audit(f"fill {seg['name']} {seg['count']}")
        self._audit("bar filled 136/137/546/136/69 = 1024")
        # snapshot fills list (Transform keeps the same mobject in `fills`)

        # L2c: "At the top we have sixty-nine rungs to spare."
        t_69 = self._cue("S15_L2c", ["sixty-nine", "69"], 0.33)
        t_spare = self._cue("S15_L2c", ["spare"], 0.80)
        x_last0 = BAR_X0 + SEGMENTS[-1]["start_rung"] * RUNG_PITCH
        self.zoom_bracket = VGroup(
            Line([x_last0, 0.66, 0], [BAR_X1, 0.66, 0], stroke_color=INK, stroke_width=2.2),
            Line([x_last0, 0.66, 0], [x_last0, 0.77, 0], stroke_color=INK, stroke_width=2.2),
            Line([BAR_X1, 0.66, 0], [BAR_X1, 0.77, 0], stroke_color=INK, stroke_width=2.2),
        )
        self.spare_txt = caption(
            f"{SEGMENTS[-1]['count']} rungs to spare", size=21, color=INK, weight="BOLD")
        self.spare_txt.move_to([5.80, 0.34, 0.0])
        self._reg(self.zoom_bracket, self.spare_txt)

        hide_at_zoom = ([o for i in (0, 1, 2, 3) for o in self.strip_labels[i]]
                        + [self.head, self.short_tag])
        self._play_at(max(self._now() + 0.02, t_69 - 0.36),
                      *[FadeOut(o) for o in hide_at_zoom],
                      run_time=0.24)
        self._play_at(max(self._now() + 0.02, t_69 - 0.05),
                      self.camera.frame.animate.set(width=ZOOM_W).move_to(ZOOM_CENTER),
                      run_time=0.85)
        self._play_at(max(self._now() + 0.02, t_69 + 0.66),
                      Create(self.zoom_bracket),
                      FadeIn(self.spare_txt, shift=UP * 0.04),
                      run_time=0.36)
        self._play_at(max(self._now() + 0.02, t_spare - 0.10),
                      self._bump(self.strip_labels[-1][1], 1.22),
                      self._bump(self.spare_txt, 1.10),
                      run_time=0.36)
        self._audit(f"zoomed last {SEGMENTS[-1]['count']} rungs")
        self._wait_to(SEG["S15_L3a"]["start"] - 0.05)

    # -------------------------------------------------------- 3. number line L3
    def _make_number_line(self):
        k_mark = int(round(np.log2(N_VAL)))
        xm = axis_x(k_mark)
        # left of 4096: faded; right of it: bright, with an arrow head.
        self.axis_left = Line([AXIS_X0, AXIS_Y, 0], [xm, AXIS_Y, 0],
                              stroke_color=MUTED, stroke_width=2.2, stroke_opacity=0.35)
        self.axis_right = Arrow(
            [xm, AXIS_Y, 0], [AXIS_X1 + 0.28, AXIS_Y, 0], buff=0.0,
            stroke_color=INK, stroke_width=2.6, tip_length=0.17,
            max_tip_length_to_length_ratio=0.07,
        ).set_stroke(opacity=0.92)

        self.tick_left, self.tick_right = VGroup(), VGroup()
        self.lab_left, self.lab_right = VGroup(), VGroup()
        self.tick_all = {}
        self.lab_all = {}
        for k in range(K0, K1 + 1):
            x = axis_x(k)
            horizontal = k != k_mark
            tl = Line([x, AXIS_Y - 0.08, 0], [x, AXIS_Y + 0.08, 0],
                      stroke_color=MUTED if k < k_mark else INK,
                      stroke_width=1.8, stroke_opacity=0.35 if k < k_mark else 0.85)
            value = 2 ** k
            col = GOLD if k == k_mark else (MUTED if k < k_mark else INK)
            fs = 27 if k == k_mark else 20
            lab = MathTex(str(value), font_size=fs, color=col)
            lab.move_to([x, AXIS_Y - 0.36, 0])
            if k < k_mark:
                lab.set_opacity(0.42)
            (self.tick_left if k < k_mark else self.tick_right).add(tl)
            (self.lab_left if k < k_mark else self.lab_right).add(lab)
            self.tick_all[k] = tl
            self.lab_all[k] = lab
        self.marker_line = Line([xm, AXIS_Y - 0.32, 0], [xm, AXIS_Y + 0.34, 0],
                                stroke_color=GOLD, stroke_width=4.2)
        self.marker_dot = Circle(radius=0.075, stroke_color=GOLD, stroke_width=3.0,
                                 fill_color=GOLD, fill_opacity=1.0).move_to([xm, AXIS_Y, 0])
        self.axis_n = MathTex("n", font_size=40, color=INK)
        self.axis_n.move_to([AXIS_X1 + 0.30, AXIS_Y + 0.40, 0])
        self.log_lab = caption("log scale", size=19, color=DIM)
        self.log_lab.move_to([AXIS_X0 + 0.44, AXIS_Y + 0.36, 0])
        self.tightest = caption("the tightest place", size=30, color=GOLD, weight="BOLD")
        self.tightest.move_to([-1.25, -0.35, 0])
        for o in (self.axis_left, self.axis_right, self.tick_left, self.lab_left,
                  self.tick_right, self.lab_right, self.marker_line, self.marker_dot,
                  self.axis_n, self.log_lab, self.tightest):
            self._reg(o)

        # gold glow under the right-hand part (from 4096 on)
        self.range_glow = Line([xm + 0.05, AXIS_Y, 0], [AXIS_X1 - 0.04, AXIS_Y, 0],
                               stroke_color=GOLD, stroke_width=11, stroke_opacity=0.0)
        self.backdrops.append(self.range_glow)

    def _s_line(self):
        # restore the camera from the 4x zoom as L3 starts
        t3a = SEG["S15_L3a"]["start"]
        self._play_at(max(self._now() + 0.02, t3a - 0.02),
                      self.camera.frame.animate.set(width=config.frame_width)
                      .move_to(ORIGIN),
                      *[FadeIn(o) for i in (0, 1, 2, 3)
                        for o in self.strip_labels[i]],
                      run_time=0.60)

        self._make_number_line()
        self._play_at(max(self._now() + 0.02, t3a + 0.62),
                      Create(self.axis_left),
                      GrowArrow(self.axis_right),
                      FadeIn(self.tick_left), FadeIn(self.tick_right),
                      FadeIn(self.lab_left), FadeIn(self.lab_right),
                      FadeIn(self.log_lab), FadeIn(self.axis_n),
                      Create(self.marker_line), FadeIn(self.marker_dot),
                      FadeIn(self.head), FadeIn(self.short_tag),
                      run_time=0.82)
        self._play_at(max(self._now() + 0.02, t3a + 1.55),
                      FadeIn(self.tightest, shift=UP * 0.05),
                      self._bump(self.marker_dot, 1.25),
                      run_time=0.42)
        self._audit(f"number line marker at {N_VAL}")

        # L3b: "The proof bounds how fast each strip grows"
        # pulse the three filled strips in turn.
        t_b = self._cue("S15_L3b", ["bounds"], 0.28)
        t_s = self._cue("S15_L3b", ["strip"], 0.58)
        t_g = self._cue("S15_L3b", ["grows"], 0.74)
        filled_idx = [i for i, s in enumerate(SEGMENTS) if s["kind"] == "filled"]
        for when, idx in zip((t_b, t_s, t_g), filled_idx):
            item = self.strip_fills[idx]
            self._play_at(max(self._now() + 0.02, when - 0.06),
                          self._bump(item["name"], 1.16),
                          self._bump(item["count"], 1.16),
                          item["mob"].animate.set_fill(opacity=min(0.92, item["op"] + 0.22)),
                          run_time=0.24)
            self._play(item["mob"].animate.set_fill(opacity=item["op"]), run_time=0.22)

        # L3c: "and allows for the extra rungs we might need when we round."
        t_extra = self._cue("S15_L3c", ["extra"], 0.24)
        t_round = self._cue("S15_L3c", ["round"], 0.86)
        free_idx = [i for i, s in enumerate(SEGMENTS) if s["kind"] == "free"]
        self._play_at(max(self._now() + 0.02, t_extra - 0.06),
                      *[self._bump(self.strip_labels[i][1], 1.18) for i in free_idx],
                      self._bump(self.spare_txt, 1.08),
                      run_time=0.36)
        self._play_at(max(self._now() + 0.02, t_round - 0.08),
                      self.range_glow.animate.set_stroke(opacity=0.34),
                      self._bump(self.marker_dot, 1.30),
                      self._bump(self.marker_line, 1.10),
                      self._bump(self.lab_all[int(round(np.log2(N_VAL)))], 1.15),
                      run_time=0.42)
        self._wait_to(SEG["S15_L4a"]["start"] - 0.04)

    # ------------------------------------------------------------ 4. check L4
    def _s_check(self):
        self.final_txt = MathTex("n", r"\ge", str(N_VAL), font_size=68)
        self.final_txt[0].set_color(BLUE)
        self.final_txt[1].set_color(MUTED)
        self.final_txt[2].set_color(GOLD)
        self.final_txt.move_to([0.35, FINAL_Y, 0.0])
        self.final_tick = check_path(
            center=self.final_txt.get_left() + LEFT * 0.62 + UP * 0.02,
            scale=0.74, color=GREEN, stroke_width=7.5,
        )
        self._reg(self.final_txt)
        self.top_layer = [self.final_tick]

        t4a = SEG["S15_L4a"]["start"]
        self._play_at(max(self._now() + 0.02, t4a + 0.02),
                      FadeIn(self.final_txt, shift=UP * 0.05),
                      run_time=0.45)
        t_fit = self._cue("S15_L4b", ["fit"], 0.70)
        self._play_at(max(self._now() + 0.02, t_fit - 0.10),
                      Create(self.final_tick),
                      self._bump(self.final_txt, 1.06),
                      self._bump(self.marker_dot, 1.18),
                      run_time=0.42)
        self._audit(f"final tableau n >= {N_VAL}")

        self._wait_to(max(self._now() + 0.02, TOTAL - 0.65))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.55)
        self._wait_to(TOTAL)

    # ------------------------------------------------------------------- audit
    def _audit(self, tag: str):
        # 1) Shared ledger: every 1..2n in exactly one allowed location.
        try:
            locs = self.ledger.check()
        except TileConservationError as exc:
            raise AssertionError(f"ledger conservation failed at {tag}:\n{exc}") from exc
        for m in range(1, N_BOARD + 1):
            loc = locs[m]
            if m in self.v_set:
                if not loc.startswith("ladder:V"):
                    raise AssertionError(f"{m} should be on ladder V, found {loc}")
            elif loc != "board":
                raise AssertionError(f"off-ladder {m} should stay on board, found {loc}")
        # 2) Live scene audit: the 1024 visible rung tokens are exactly ladder V.
        counts = Counter()
        seen = set()

        def walk(mob):
            if id(mob) in seen:
                return
            seen.add(id(mob))
            n = getattr(mob, "token_num", None)
            if n is not None:
                counts[int(n)] += 1
            for sm in getattr(mob, "submobjects", ()):
                walk(sm)

        for mob in self.mobjects:
            walk(mob)
        missing = sorted(n for n in self.v_members if counts.get(n, 0) == 0)
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in self.v_set)
        if missing or dup or extra:
            raise AssertionError(
                f"live rung conservation failed at {tag}: missing={missing[:8]}"
                f"({len(missing)}), duplicated={dup}, unexpected={extra[:8]}"
            )
        self.audit_log.append({
            "tag": tag, "visible": len(self.v_members), "total": N_BOARD, "ok": True,
        })
        print(f"[S15] rung/tile OK ({tag}): {len(self.v_members)} visible rungs, "
              f"{N_BOARD} tokens conserved")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S15",
            "illustration": True,
            "n": N_VAL,
            "N": N_BOARD,
            "ladder_V": {
                "bottom": RUNG_BOTTOM, "top": RUNG_TOP, "step": RUNG_STEP,
                "members": len(self.v_members),
                "members_sha1": __import__("hashlib").sha1(
                    ",".join(str(m) for m in self.v_members).encode()).hexdigest(),
            },
            "segments": [
                {
                    "name": s["name"], "count": s["count"], "color": s["color"],
                    "start_rung": s["start_rung"], "lo": s["lo"], "hi": s["hi"],
                    "location": ROLE_LOC[s["name"]],
                }
                for s in SEGMENTS
            ],
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")
