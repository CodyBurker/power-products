#!/usr/bin/env python3
"""S14 preview: "Everything exactly once" (revised 22-scene script).

Follows the S14 rows of research/beautiful/EXPLAINER_SCRIPT.md beat by beat:

  L1  Trace 37 from the odd ladder into 25 + 37 = 62, then to its exponent
      slot (base 52, column 13, level 2, side R).  Zoom out to all 96 numbers.
  L2  Sweep: each base tile pulses then lands in its cell; each exponent
      pulses and flies into its tile.  A counter runs 1 ... 96.
  L3  Trace strip endpoints and highlight the leftover runs.  The conditional
      publication badge "Exact coverage · Lean proof in the description" is
      only shown when S14_LEAN_LINK=1 (no publication link exists yet).

All numbers come from video/s14/data/s14_data.json, derived by make_data.py
from the verified Lean literal data_n48.json.  Every number 1..96 is exactly
one physical token tracked by the shared video/tile_invariants.TileLedger; no
tile or badge is ever FadeIn'd as a duplicate and every role change is a
physical move of the same token.  Paint order is set explicitly by z_index on
every frame: backdrops/glows < bases < ladder exponents < badges < annotations
< pinned UI.
"""

from __future__ import annotations

import bisect
import json
import math
import os
import sys
from collections import Counter
from pathlib import Path

import numpy as np
from manim import *  # noqa: F401,F403
from manim import MovingCameraScene

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "video"))

from components import (  # noqa: E402
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, TEAL, ORANGE, GREEN,
    SILVER, SLATE, PURPLE, TWOS, NumberTile, FactorChip, ExpBadge, check_path,
    caption, side_label,
)
from tile_invariants import (  # noqa: E402
    TileConservationError, TileLedger, check_tile_conservation,
)

TIMING_PATH = Path(os.environ.get("S14_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s14/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s14_data.json"
DATA = json.loads(DATA_PATH.read_text())
N = int(DATA["n"])
N_NUMBERS = int(DATA["N"])
if N != 48 or N_NUMBERS != 96:
    raise SystemExit("S14 expects the n = 48 board")
if DATA["count_bases"] != 48 or DATA["count_exps"] != 48:
    raise SystemExit("n = 48 count check failed")
if sorted(DATA["bases"] + DATA["exponents"]) != list(range(1, 97)):
    raise SystemExit("n = 48 board is not a permutation of 1..96")
if sorted(DATA["ladder_O"] + DATA["ladder_V"]) != sorted(DATA["exponents"]):
    raise SystemExit("ladders do not partition the exponents")

CELLS = DATA["cells"]
CELL_BY_BASE = {int(c["base"]): c for c in CELLS}
CELL_BY_EXP = {int(c["exp"]): c for c in CELLS}
BASE_OF_EXP = {int(k): int(v) for k, v in DATA["base_of_exp"].items()}
SIDE_OF_EXP = {int(k): v for k, v in DATA["side_of_exp"].items()}
LADDER_O = [int(m) for m in DATA["ladder_O"]]
LADDER_V = [int(m) for m in DATA["ladder_V"]]
LADDER_OF = {m: "O" for m in LADDER_O}
LADDER_OF.update({m: "V" for m in LADDER_V})
STRIPS = DATA["strips"]
LEFTOVER = DATA["leftover_runs"]
TRACE = DATA["trace"]

X_VAL, Y_VAL, W_VAL = int(TRACE["x"]), int(TRACE["y"]), int(TRACE["w"])
EXAMPLE = int(TRACE["number"])
EX_BASE = int(TRACE["base"])
EX_SIDE = TRACE["side"]
EX_COL = int(TRACE["column"])
EX_LEVEL = int(TRACE["level"])
if not (X_VAL + Y_VAL == W_VAL == 62):
    raise SystemExit("trace relation is not 25 + 37 = 62")
if EXAMPLE != 37 or EX_BASE != 52 or (EX_COL, EX_LEVEL) != (13, 2):
    raise SystemExit(f"unexpected trace target: {TRACE}")
if BASE_OF_EXP[EXAMPLE] != EX_BASE or SIDE_OF_EXP[EXAMPLE] != EX_SIDE:
    raise SystemExit("data disagrees with the trace target")

SHOW_LEAN_BADGE = os.environ.get("S14_LEAN_LINK", "0") == "1"
LEAN_BADGE_TEXT = "Exact coverage · Lean proof in the description"

# ---- geometry ---------------------------------------------------------------
COL_KEYS = sorted({int(c["column"]) for c in CELLS})   # 1, 3, ..., 23
if COL_KEYS != list(range(1, 24, 2)):
    raise SystemExit(f"unexpected columns: {COL_KEYS}")
LEVELS = list(range(7))
TILE = 0.60
BADGE_S = 0.34
BADGE_DX, BADGE_DY = 0.34, 0.28
LIFT = 0.12                       # bases start this far above their cell
X0 = -6.30
PITCH = 0.82
COL_X = {k: X0 + i * PITCH for i, k in enumerate(COL_KEYS)}
Y0 = -2.55
DY = 0.86
LEVEL_Y = [Y0 + j * DY for j in LEVELS]
LABEL_Y = -3.05

RUNG = 0.18
LAD_O_X = 4.55
LAD_V_X = 6.05
LAD_Y0 = -3.60
LAD_STEP = 0.20
LAD_O_Y = {m: LAD_Y0 + i * LAD_STEP for i, m in enumerate(LADDER_O)}
LAD_V_Y = {m: LAD_O_Y[m // 2] for m in LADDER_V}   # V aligns with O's odd part

ZOOM_W = 7.5
ZOOM_C = np.array([1.93, -1.63, 0.0])
FRAME_W = 14.222222222222221

# z-order (explicit on every frame)
Z_BACK = -4.4
Z_PANEL_BAND = -4.0
Z_PANEL_SEG = -3.5
Z_PANEL_RUNG = -3.0
Z_FRAME = -2.6
Z_BASE = -1.0
Z_EXP = 0.5
Z_BADGE = 1.1
Z_ANNOT = 1.8
Z_UI = 3.0

BROWN = "#A0703C"
KIND_COLOR = {
    "triple": GREEN, "five": PURPLE, "six": GOLD,
    "domino_quad": SLATE, "coin": SILVER, "crumb": BROWN,
}


def cell_pos(column: int, level: int):
    return np.array([COL_X[column], LEVEL_Y[level], 0.0])


def badge_pos(column: int, level: int):
    return cell_pos(column, level) + np.array([BADGE_DX, BADGE_DY, 0.0])


class S14Preview(MovingCameraScene):
    def construct(self):
        self.camera.background_color = BG
        self.camera.frame.set(width=ZOOM_W).move_to(ZOOM_C)

        self.clock = 0.0
        self.late_cues = []
        self.audit_log = []
        self.layer = {}
        self.is_badge = {}
        self.role = {}
        self.tokens = {}
        self.backdrops = []
        self.annots = []
        self.ui_items = []          # [mobject, virtual_x, virtual_y, last_k]
        self.fixed_z = []           # (mobject, z)
        self._seen_ids = set()

        # ---- sweep schedule (from measured timing) --------------------------
        self.sweep_start = SEG["S14_L2a"]["start"] + 0.10
        self.sweep_end = SEG["S14_L2c"]["start"] - 0.10
        self.waves = [(1, 24), (25, 40), (41, 64), (65, 96)]
        self.anim_d = 0.42
        T = self.sweep_end - self.sweep_start
        self.interval = (T - len(self.waves) * self.anim_d) / (96 - len(self.waves))
        if self.interval <= 0.018:
            raise SystemExit(f"sweep interval too small: {self.interval:.4f}s (T={T:.2f}s)")
        self.token_start = {}
        self.wave_info = []
        cursor = self.sweep_start
        for a, b in self.waves:
            dr = self.anim_d + (b - a) * self.interval
            self.wave_info.append({"a": a, "b": b, "start": cursor, "dur": dr})
            for i, k in enumerate(range(a, b + 1)):
                self.token_start[k] = cursor + i * self.interval
            cursor += dr
        if abs(cursor - self.sweep_end) > 1e-4:
            raise SystemExit(f"sweep schedule drift: {cursor:.4f} vs {self.sweep_end:.4f}")
        self._start_times = [self.token_start[k] for k in range(1, 97)]
        self.counter_last = 0
        self._wave_of = {}
        for wi, (a, b) in enumerate(self.waves):
            for k in range(a, b + 1):
                self._wave_of[k] = wi
        for c in CELLS:
            e, b = int(c["exp"]), int(c["base"])
            if e < b and self._wave_of[e] == self._wave_of[b]:
                raise SystemExit(f"coupled base/badge pair shares a sweep wave: {e}->{b}")

        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._build_ui()
        self._build_world()
        self._build_panel()
        self._s_open_trace()
        self._s_zoom_out()
        self._s_sweep()
        self._s_picture()

        self._wait_to(TOTAL)
        drift = float(self._now()) - TOTAL
        self.final_clock = float(self._now())
        if abs(drift) > 0.12:
            print(f"[S14] TIMING DRIFT: clock={self.final_clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S14] timing check OK: scene {self.final_clock:.3f}s, "
                  f"timeline={TOTAL:.3f}s, drift={drift:+.3f}s")
        if self.late_cues:
            print(f"[S14] max cue lateness: {max(self.late_cues):.3f}s "
                  f"({len(self.late_cues)} cues > 0.06s)")
        self._write_audit(drift)
        print(f"[S14] tile conservation checks passed: {len(self.audit_log)}")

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
            self.late_cues.append(-dt)
            print(f"[S14] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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

    def _reg(self, obj, layer: str = "annot"):
        lst = self.backdrops if layer == "backdrop" else self.annots
        if all(x is not obj for x in lst):
            lst.append(obj)
        return obj

    def _ui(self, obj, x: float, y: float):
        """Register a camera-pinned UI object at full-frame coordinates (x, y)."""
        obj.move_to([x, y, 0.0])
        self.ui_items.append([obj, float(x), float(y), 1.0])
        self.fixed_z.append((obj, Z_UI))
        return obj

    def _update_ui(self):
        W = float(self.camera.frame.width)
        k = W / FRAME_W
        c = self.camera.frame.get_center()
        for item in self.ui_items:
            mob, u, v, last_k = item
            if abs(k - last_k) > 1e-7:
                mob.scale(k / last_k)
                item[3] = k
            mob.move_to([c[0] + u * k, c[1] + v * k, 0.0])

    def _enforce_paint_order(self):
        self._update_ui()
        for m in self.backdrops:
            m.set_z_index(Z_BACK, family=True)
        for m in self.annots:
            m.set_z_index(Z_ANNOT, family=True)
        for m, z in self.fixed_z:
            m.set_z_index(z, family=True)
        for n, tok in self.tokens.items():
            if self.layer.get(n) == "base":
                tot = Z_BASE
            elif self.is_badge.get(n):
                tot = Z_BADGE
            else:
                tot = Z_EXP
            tok.set_z_index(tot, family=True)

    # --------------------------------------------------------------- build world
    def _build_ui(self):
        # Chapter heading and n label (pinned).
        self.chapter = caption("14  ·  EVERYTHING EXACTLY ONCE", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._ui(self.chapter, float(self.chapter.get_center()[0]), 3.68)

        self.n_label = MathTex("n", "=", str(N), font_size=44)
        self.n_label[0].set_color(BLUE)
        self.n_label[1].set_color(MUTED)
        self.n_label[2].set_color(GOLD)
        self._ui(self.n_label, 6.05, 3.62)
        self.add(self.chapter, self.n_label)

        # Counter "0 / 96" (hidden until zoom-out).
        self.counter_label = caption("placed", size=20, color=MUTED)
        self.counter_label.move_to([5.85, 3.26, 0.0])
        self.counter = DecimalNumber(0, num_decimal_places=0, font_size=44, color=INK)
        self.counter.move_to([5.55, 2.80, 0.0])
        self.counter_den = MathTex(f"/\\,{N_NUMBERS}", font_size=30, color=MUTED)
        self.counter_den.move_to([6.30, 2.73, 0.0])
        self.counter_ring = Circle(radius=0.24, stroke_color=GREEN, stroke_width=3.0,
                                   fill_color="#17251B", fill_opacity=1.0)
        self.counter_ring.move_to([6.42, 2.86, 0.0])
        self.counter_tick = check_path(center=self.counter_ring.get_center(), scale=0.15,
                                       color=GREEN, stroke_width=4.4)
        for o in (self.counter_label, self.counter, self.counter_den,
                  self.counter_ring, self.counter_tick):
            self._ui(o, o.get_center()[0], o.get_center()[1])
        self.counter_ui = [self.counter_label, self.counter, self.counter_den]
        self.counter_check = [self.counter_ring, self.counter_tick]

        # Legend (hidden until zoom-out).
        self.legend = VGroup()
        sw_b = RoundedRectangle(width=0.30, height=0.30, corner_radius=0.06,
                                stroke_color="#8FD8EA", stroke_width=2.2,
                                fill_color="#20313A", fill_opacity=1.0)
        sw_e = RoundedRectangle(width=0.24, height=0.24, corner_radius=0.05,
                                stroke_color=GOLD, stroke_width=2.2,
                                fill_color="#3A2C1D", fill_opacity=1.0)
        tb = caption("base", size=22, color=INK)
        te = caption("exponent", size=22, color=INK)
        row_b = VGroup(sw_b, tb).arrange(RIGHT, buff=0.14)
        row_e = VGroup(sw_e, te).arrange(RIGHT, buff=0.14)
        self.legend = VGroup(row_b, row_e).arrange(DOWN, aligned_edge=LEFT, buff=0.18)
        self._ui(self.legend, 5.70, 1.79)
        self.legend_swatch_base, self.legend_swatch_exp = sw_b, sw_e
        self.legend.set_opacity(0.0, family=True)

        # Bottom caption used at zoom-out / sweep.
        self.bottom_cap = caption(
            f"{len(DATA['bases'])} bases · {len(DATA['exponents'])} exponents = {N_NUMBERS} numbers",
            size=24, color=MUTED)
        self.bottom_cap.move_to([-1.75, -3.62, 0.0])
        self._ui(self.bottom_cap, -1.75, -3.62)
        self.job_cap = caption("every number has one job ✓", size=26, color=GREEN,
                               weight="BOLD")
        self.job_cap.move_to([-1.75, -3.62, 0.0])
        self._ui(self.job_cap, -1.75, -3.62)

    def _build_world(self):
        # Rails and ladder titles (world objects).
        self.rail_o = Line([LAD_O_X, LAD_Y0 - 0.16, 0], [LAD_O_X, LAD_O_Y[95] + 0.12, 0],
                           stroke_color=INK, stroke_width=2.0, stroke_opacity=0.30)
        self.rail_v = Line([LAD_V_X, LAD_Y0 - 0.16, 0], [LAD_V_X, LAD_O_Y[47] + 0.12, 0],
                           stroke_color=TWOS, stroke_width=2.0, stroke_opacity=0.45)
        self.title_o = caption("odd ladder", size=17, color=INK).rotate(PI / 2)
        self.title_o.move_to([3.78, -0.60, 0.0])
        self.title_v = caption("even ladder", size=17, color=TWOS).rotate(PI / 2)
        self.title_v.move_to([6.55, -2.40, 0.0])
        for o in (self.rail_o, self.rail_v, self.title_o, self.title_v):
            self._reg(o, "backdrop")
            self.add(o)

        # Cell ghost outlines (showing where bases land).
        self.cell_ghosts = []
        for c in CELLS:
            col, lev = int(c["column"]), int(c["level"])
            g = RoundedRectangle(width=TILE * 0.94, height=TILE * 0.94,
                                 corner_radius=0.17 * TILE, stroke_color=DIM,
                                 stroke_width=1.4, fill_opacity=0.0)
            g.move_to(cell_pos(col, lev))
            g.set_stroke(opacity=0.30)
            self._reg(g, "backdrop")
            self.cell_ghosts.append(g)
        self.add(*self.cell_ghosts)

        # Column labels.
        self.col_labels = []
        for k in COL_KEYS:
            lab = MathTex(str(k), font_size=24, color=INK)
            lab.move_to([COL_X[k], LABEL_Y, 0.0])
            self._reg(lab)
            self.col_labels.append(lab)
        self.add(*self.col_labels)

        # Base tokens: start LIFT above their cell.
        self.ledger = TileLedger(range(1, N_NUMBERS + 1), initial="board")
        for c in CELLS:
            b, col, lev = int(c["base"]), int(c["column"]), int(c["level"])
            t = NumberTile(b, size=TILE, state="base")
            t.token_num = b
            t.move_to(cell_pos(col, lev) + UP * LIFT)
            self.tokens[b] = t
            self.layer[b] = "base"
            self.is_badge[b] = False
            self.role[b] = "base"
            self.add(t)

        # Exponent tokens on the two ladders.
        for m in LADDER_O:
            t = self._make_exp_token(m, [LAD_O_X, LAD_O_Y[m], 0.0])
            self.ledger.move(m, "ladder:O")
        for m in LADDER_V:
            t = self._make_exp_token(m, [LAD_V_X, LAD_V_Y[m], 0.0])
            self.ledger.move(m, "ladder:V")

        # Audit the initial 96-token lattice.
        self._audit("open (n=48 lattice)")

        # L1 trace objects (created now, animated later).
        self.ring37 = Circle(radius=0.105, stroke_color=GOLD, stroke_width=3.0,
                             fill_opacity=0.0).move_to(self.tokens[EXAMPLE].get_center())
        self.glow37 = Circle(radius=0.16, stroke_width=0, fill_color=GOLD,
                             fill_opacity=0.18).move_to(self.tokens[EXAMPLE].get_center())
        self._reg(self.glow37, "backdrop")
        self._reg(self.ring37)

        self.cap_start = caption("start", size=21, color=GOLD, weight="BOLD")
        self.cap_start.move_to([3.56, LAD_O_Y[EXAMPLE], 0.0])
        eq_terms = [str(X_VAL), "+", str(Y_VAL), "=", str(W_VAL)]
        self.equation = MathTex(*eq_terms, font_size=42)
        self.equation[0].set_color(GOLD)
        self.equation[1].set_color(MUTED)
        self.equation[2].set_color(GOLD)
        self.equation[3].set_color(MUTED)
        self.equation[4].set_color(TWOS)
        self.equation.move_to([1.75, -0.02, 0.0])
        self.cap_end = caption(f"end · exponent slot of {EX_BASE}", size=20,
                               color=GREEN, weight="BOLD")
        self.cap_end.move_to([0.75, -3.34, 0.0])
        for o in (self.cap_start, self.equation, self.cap_end):
            self._reg(o)

        self.slot_target = badge_pos(EX_COL, EX_LEVEL) + UP * LIFT
        ghost = RoundedRectangle(width=BADGE_S, height=BADGE_S,
                                 corner_radius=0.19 * BADGE_S, stroke_color=GOLD,
                                 stroke_width=2.4, fill_opacity=0.0)
        ghost.move_to(self.slot_target)
        self.slot_ghost = DashedVMobject(ghost, num_dashes=8, dashed_ratio=0.55)
        self._reg(self.slot_ghost, "backdrop")

        p37 = self.tokens[EXAMPLE].get_center()
        self.trace1 = self._dashed_curve(p37 + UP * 0.10 + RIGHT * 0.04,
                                         self.equation.get_right() + UP * 0.02,
                                         angle=-0.35, color=GOLD)
        self.trace2 = self._dashed_curve(self.equation.get_left() + UP * 0.02,
                                         self.slot_target + RIGHT * 0.12 + UP * 0.02,
                                         angle=-0.55, color=GREEN)
        for o in (self.trace1, self.trace2):
            self._reg(o)

    def _make_exp_token(self, m: int, pos):
        t = NumberTile(m, size=BADGE_S, state="exponent")
        t.token_num = int(m)
        t.scale(RUNG / BADGE_S)
        t.move_to(pos)
        self.tokens[int(m)] = t
        self.layer[int(m)] = "exp"
        self.is_badge[int(m)] = False
        self.role[int(m)] = "exp"
        self.add(t)
        return t

    @staticmethod
    def _dashed_curve(p0, p1, angle: float = -0.4, color: str = GOLD):
        arc = ArcBetweenPoints(np.array(p0, dtype=float), np.array(p1, dtype=float),
                               angle=angle)
        return DashedVMobject(arc, num_dashes=18, dashed_ratio=0.55).set_stroke(
            color=color, width=2.4, opacity=0.8)

    # --------------------------------------------------------------- build panel
    def _build_panel(self):
        self.panel = {}
        px_o, px_v = 4.35, 5.85
        y_bot, y_top = -2.98, 1.42
        self.px_o, self.px_v, self.py_bot, self.py_top = px_o, px_v, y_bot, y_top
        self.panel_y = {}
        for lad, vals, x in (("O", LADDER_O, px_o), ("V", LADDER_V, px_v)):
            ys = {}
            for i, m in enumerate(vals):
                ys[m] = y_bot + i * (y_top - y_bot) / (len(vals) - 1)
            self.panel_y[lad] = ys
        sx = {"O": (y_top - y_bot) / (len(LADDER_O) - 1),
              "V": (y_top - y_bot) / (len(LADDER_V) - 1)}
        self.panel_step = sx
        x_for = {"O": px_o, "V": px_v}

        # Board frame (picture of the 96 numbers).
        self.board_frame = RoundedRectangle(width=10.02, height=6.44, corner_radius=0.16,
                                            stroke_color=GOLD, stroke_width=2.0,
                                            fill_opacity=0.0)
        self.board_frame.move_to([-1.72, -0.02, 0.0]).set_stroke(opacity=0.55)
        self.board_frame.set_z_index(Z_FRAME, family=True)
        self.fixed_z.append((self.board_frame, Z_FRAME))

        self.panel_rungs = VGroup()
        for lad, vals in (("O", LADDER_O), ("V", LADDER_V)):
            for m in vals:
                y = self.panel_y[lad][m]
                ln = Line([x_for[lad] - 0.11, y, 0], [x_for[lad] + 0.11, y, 0],
                          stroke_color=MUTED, stroke_width=1.2, stroke_opacity=0.55)
                self.panel_rungs.add(ln)
        self.panel_rungs.set_z_index(Z_PANEL_RUNG, family=True)

        self.panel_segs = []
        self.panel_seg_by_strip = {}
        for s in STRIPS:
            lad = s["ladder"]
            x = x_for[lad]
            ys = self.panel_y[lad]
            y1, y2 = ys[int(s["start"])], ys[int(s["end"])]
            step = self.panel_step[lad]
            h = max(0.10, (y2 - y1) + 0.45 * step)
            col = KIND_COLOR[s["kind"]]
            seg = RoundedRectangle(width=0.24, height=h, corner_radius=0.08,
                                   stroke_color=col, stroke_width=1.2,
                                   fill_color=col, fill_opacity=0.86)
            seg.move_to([x, (y1 + y2) / 2.0, 0.0])
            seg.set_z_index(Z_PANEL_SEG, family=True)
            self.fixed_z.append((seg, Z_PANEL_SEG))
            self.panel_segs.append(seg)
            self.panel_seg_by_strip[id(s)] = seg

        self.panel_ticks = []
        for s in STRIPS:
            lad = s["ladder"]
            x = x_for[lad]
            ys = self.panel_y[lad]
            for val in (int(s["start"]), int(s["end"])):
                y = ys[val]
                tick = Line([x - 0.26, y, 0], [x + 0.26, y, 0],
                            stroke_color=INK, stroke_width=2.4, stroke_opacity=0.90)
                tick.set_z_index(Z_ANNOT, family=True)
                self.fixed_z.append((tick, Z_ANNOT))
                self.panel_ticks.append(tick)

        self.panel_bands = []
        for lad in ("O", "V"):
            x = x_for[lad]
            ys = self.panel_y[lad]
            step = self.panel_step[lad]
            for r in LEFTOVER[lad]:
                y1, y2 = ys[int(r["start"])], ys[int(r["end"])]
                h = max(0.14, (y2 - y1) + 0.55 * step)
                band = RoundedRectangle(width=0.46, height=h, corner_radius=0.10,
                                        stroke_color=ORANGE, stroke_width=2.0,
                                        fill_color=ORANGE, fill_opacity=0.16)
                band.move_to([x, (y1 + y2) / 2.0, 0.0])
                band.set_stroke(opacity=0.75)
                band.set_z_index(Z_PANEL_BAND, family=True)
                band.set_opacity(0.0)
                self.fixed_z.append((band, Z_PANEL_BAND))
                self.panel_bands.append(band)

        self.panel_title = caption("strip endpoints", size=24, color=INK, weight="BOLD")
        self.panel_title.move_to([5.10, 2.36, 0.0])
        self.panel_labels = VGroup(
            MathTex("O", font_size=24, color=INK).move_to([px_o, -3.24, 0.0]),
            MathTex("V", font_size=24, color=TWOS).move_to([px_v, -3.24, 0.0]),
        )
        for o in (self.panel_title, self.panel_labels):
            o.set_z_index(Z_ANNOT, family=True)
            self.fixed_z.append((o, Z_ANNOT))

        # Readout labels for the traced strips.
        key_specs = [("x", "O"), ("y", "O"), ("w", "V"), ("five", "O"), ("six", "O")]
        self.readouts = []
        for name, lad in key_specs:
            cands = [s for s in STRIPS if s["name"] == name and s["ladder"] == lad]
            cands = sorted(cands, key=lambda s: (-int(s["count"]), int(s["start"])))
            if not cands:
                raise SystemExit(f"cannot pick one strip for {name}/{lad}: {cands}")
            s = cands[0]
            col = KIND_COLOR[s["kind"]]
            txt = caption(f"{name}: {s['start']} → {s['end']}", size=24, color=col,
                          weight="BOLD")
            txt.move_to([5.10, 1.98, 0.0])
            txt.set_z_index(Z_ANNOT, family=True)
            self.fixed_z.append((txt, Z_ANNOT))
            self.readouts.append({"label": txt, "strip": s, "color": col})

        self.leftover_label = caption("leftover runs", size=21, color=ORANGE,
                                      weight="BOLD")
        self.leftover_label.move_to([5.10, 1.69, 0.0])
        self.checks = caption("no gaps · no overlaps ✓", size=30, color=GREEN,
                              weight="BOLD")
        self.checks.move_to([0.0, -3.62, 0.0])
        for o in (self.leftover_label, self.checks):
            o.set_z_index(Z_ANNOT, family=True)
            self.fixed_z.append((o, Z_ANNOT))
        self.checks.set_opacity(0.0)
        self.leftover_label.set_opacity(0.0)

        # Tracing dots for the two ladder maps (move during L3b).
        self.trace_dots = VGroup(
            Circle(radius=0.075, stroke_width=0, fill_color=GOLD, fill_opacity=1.0)
            .move_to([self.px_o, self.py_bot, 0.0]),
            Circle(radius=0.075, stroke_width=0, fill_color=GOLD, fill_opacity=1.0)
            .move_to([self.px_v, self.py_bot, 0.0]),
        )
        self.trace_dots.set_opacity(0.0)
        self.trace_dots.set_z_index(Z_ANNOT, family=True)
        self.fixed_z.append((self.trace_dots, Z_ANNOT))
        self.book_cap = caption("the bookkeeping, for every larger board", size=24,
                                color=MUTED)
        self.book_cap.move_to([-1.75, -3.62, 0.0])
        self.book_cap.set_z_index(Z_ANNOT, family=True)
        self.fixed_z.append((self.book_cap, Z_ANNOT))
        self.book_cap.set_opacity(0.0)

        self.lean_badge = None
        if SHOW_LEAN_BADGE:
            pill = RoundedRectangle(width=7.2, height=0.84, corner_radius=0.42,
                                    stroke_color="#4C8DFF", stroke_width=2.2,
                                    fill_color="#141E2B", fill_opacity=1.0)
            ring = Circle(radius=0.24, stroke_color=GREEN, stroke_width=3.0,
                          fill_color="#17251B", fill_opacity=1.0).move_to([-3.05, 0.0, 0.0])
            tick = check_path(center=ring.get_center(), scale=0.15, color=GREEN,
                              stroke_width=4.4)
            txt = caption(LEAN_BADGE_TEXT, size=30, color=INK)
            txt.move_to([0.22, 0.0, 0.0])
            self.lean_badge = VGroup(pill, ring, tick, txt)
            self.lean_badge.move_to([-1.75, -3.60, 0.0])
            self.lean_badge.set_z_index(Z_ANNOT, family=True)
            self.fixed_z.append((self.lean_badge, Z_ANNOT))

    # --------------------------------------------------------------------- audit
    @staticmethod
    def _short_summary(by_loc: dict) -> str:
        parts = []
        for loc, nums in sorted(by_loc.items()):
            if loc.startswith("badge:"):
                continue
            parts.append(f"{loc}:{len(nums)}")
        badges = sum(len(v) for k, v in by_loc.items() if k.startswith("badge:"))
        parts.append(f"badge:{badges}")
        return " ".join(parts)

    def _audit(self, tag: str):
        try:
            self.ledger.check()
        except TileConservationError as exc:
            raise AssertionError(f"ledger conservation failed at {tag}:\n{exc}") from exc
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
        exp = list(range(1, N_NUMBERS + 1))
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": N_NUMBERS, "ok": True})
        print(f"[S14] tile OK ({tag}): {N_NUMBERS} unique tokens | "
              f"{self._short_summary(self.ledger.by_location())}")

    def _audit_roles(self, tag: str):
        b = sorted(n for n, r in self.role.items() if r == "base")
        e = sorted(n for n, r in self.role.items() if r == "exp")
        if b != sorted(DATA["bases"]) or e != sorted(DATA["exponents"]):
            raise AssertionError(f"role mismatch at {tag}")

    def _count_at(self, t: float) -> int:
        return bisect.bisect_right(self._start_times, t + 1e-9)

    def _write_audit(self, drift: float):
        out = {
            "ok": True,
            "scene": "S14",
            "n": N,
            "N": N_NUMBERS,
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self._short_summary(self.ledger.by_location()),
            "roles": {
                "base": sorted(n for n, r in self.role.items() if r == "base"),
                "exp": sorted(n for n, r in self.role.items() if r == "exp"),
            },
            "timing": {
                "scene_duration": round(self.final_clock, 4),
                "total_duration": round(TOTAL, 4),
                "drift": round(drift, 4),
                "late_cues": [round(x, 4) for x in self.late_cues],
                "sweep_start": round(self.sweep_start, 4),
                "sweep_end": round(self.sweep_end, 4),
                "interval": round(self.interval, 5),
                "waves": self.wave_info,
                "counter_final": int(self._count_at(self.sweep_end + 1.0)),
            },
            "lean_badge": {
                "shown": bool(SHOW_LEAN_BADGE),
                "text": LEAN_BADGE_TEXT if SHOW_LEAN_BADGE else None,
            },
            "example": {
                "number": EXAMPLE, "x": X_VAL, "y": Y_VAL, "w": W_VAL,
                "base": EX_BASE, "column": EX_COL, "level": EX_LEVEL, "side": EX_SIDE,
            },
            "counts": {
                "bases": len(DATA["bases"]), "exponents": len(DATA["exponents"]),
                "strips": len(STRIPS), "leftover_runs": sum(len(v) for v in LEFTOVER.values()),
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # --------------------------------------------------------- L1: trace 37
    def _s_open_trace(self):
        t_single = self._cue("S14_L1a", ["single"], 0.55)
        t_where = self._cue("S14_L1b", ["where"], 0.10)
        t_start = self._cue("S14_L1b", ["start"], 0.18)
        t_end = self._cue("S14_L1b", ["end"], 0.70)

        # Other tokens recede slightly while we follow one number; column 13
        # (the slot's column) stays bright.
        col13_bases = {int(c["base"]) for c in CELLS if int(c["column"]) == EX_COL}
        others = [self.tokens[m] for m in range(1, N_NUMBERS + 1)
                  if m != EXAMPLE and m not in col13_bases]
        self._play_at(max(0.02, t_single - 0.08),
                      FadeIn(self.glow37), FadeIn(self.ring37),
                      self._bump(self.tokens[EXAMPLE], 1.35),
                      *[tok.animate.set_opacity(0.45) for tok in others],
                      run_time=0.34)

        # Equation 25 + 37 = 62 writes on; 25 on the ladder pulses.
        self._play_at(max(self._now() + 0.02, t_where + 0.02),
                      FadeIn(self.cap_start, shift=UP * 0.03),
                      Write(self.equation),
                      run_time=0.55)
        self._play_at(max(self._now() + 0.02, t_start - 0.05),
                      Create(self.trace1),
                      self._bump(self.tokens[X_VAL], 1.35),
                      run_time=0.45)

        # 37 leaves the odd ladder and lands in its exponent slot.
        self._play_at(max(self._now() + 0.01, t_end - 0.27),
                      FadeIn(self.slot_ghost),
                      Create(self.trace2),
                      run_time=0.26)
        target = ExpBadge(str(EXAMPLE), EX_SIDE, BADGE_S)
        target.move_to(self.slot_target)
        t_fly = max(self._now() + 0.01, t_end + 0.01)
        self._play_at(t_fly,
                      Transform(self.tokens[EXAMPLE], target, path_arc=-0.55),
                      run_time=0.62)
        self.is_badge[EXAMPLE] = True
        self.ledger.move(EXAMPLE, f"badge:{EX_BASE}")
        self._audit("37 traced to exponent slot")
        self._play_at(max(self._now() + 0.01, t_fly + 0.70),
                      FadeIn(self.cap_end, shift=UP * 0.03),
                      self._bump(self.tokens[EXAMPLE], 1.16),
                      self._bump(self.tokens[EX_BASE], 1.10),
                      FadeOut(self.ring37), FadeOut(self.glow37),
                      run_time=0.22)

        # Cleanup before the zoom-out.
        cleanup_at = max(self._now() + 0.01, t_fly + 0.96)
        self._play_at(cleanup_at,
                      FadeOut(self.equation), FadeOut(self.cap_start),
                      FadeOut(self.cap_end), FadeOut(self.trace1),
                      FadeOut(self.trace2), FadeOut(self.slot_ghost),
                      *[tok.animate.set_opacity(1.0) for tok in others],
                      run_time=0.20)

    def _s_zoom_out(self):
        # Zoom out to the full frame; UI counter/legend/caption arrive.
        t0 = max(self._now() + 0.01, SEG["S14_L1b"]["end"] + 0.14)
        self._play_at(t0,
                      self.camera.frame.animate.set(width=FRAME_W).move_to(ORIGIN),
                      FadeIn(self.counter_label), FadeIn(self.counter),
                      FadeIn(self.counter_den),
                      self.legend.animate.set_opacity(1.0),
                      FadeIn(self.bottom_cap),
                      run_time=0.52)
        for o in self.counter_ui:
            o.set_opacity(1.0)
        self.bottom_cap.set_opacity(1.0)
        self._count_display = 0
        def _upd_counter(m):
            val = self._count_at(self._now())
            if val != self._count_display:
                self._count_display = val
                m.set_value(val)
        self.counter.add_updater(_upd_counter)
        self._audit("zoom out to 96 numbers")
        self._audit_roles("zoom out")

    # ------------------------------------------------------------------ L2 sweep
    def _base_anim(self, b: int):
        tok = self.tokens[b]
        c = CELL_BY_BASE[b]
        target = NumberTile(b, size=TILE, state="base").move_to(
            cell_pos(int(c["column"]), int(c["level"])))
        attached = None
        e = int(c["exp"])
        if e < b:
            # the exponent on this base landed earlier (while the base was lifted)
            attached = self.tokens[e]
            et = ExpBadge(str(e), SIDE_OF_EXP[e], BADGE_S)
            et.move_to(badge_pos(int(c["column"]), int(c["level"])))
            et_target = et
        pulse_t = round(self.anim_d * 0.34, 4)
        drop_t = self.anim_d - pulse_t
        pulse = ApplyMethod(tok.scale, 1.12, rate_func=there_and_back, run_time=pulse_t)
        drop = Transform(tok, target, run_time=drop_t)
        if attached is not None:
            drop = AnimationGroup(drop,
                                  Transform(attached, et_target, run_time=drop_t),
                                  run_time=drop_t)
        return Succession(pulse, drop, run_time=self.anim_d)

    def _exp_anim(self, e: int):
        tok = self.tokens[e]
        if e == EXAMPLE:
            return ApplyMethod(tok.scale, 1.22, rate_func=there_and_back,
                           run_time=self.anim_d)
        base = BASE_OF_EXP[e]
        c = CELL_BY_BASE[base]
        col, lev = int(c["column"]), int(c["level"])
        pos = badge_pos(col, lev)
        if e < base:
            pos = pos + UP * LIFT        # base has not landed yet
        target = ExpBadge(str(e), SIDE_OF_EXP[e], BADGE_S)
        target.move_to(pos)
        pulse_t = round(self.anim_d * 0.30, 4)
        fly_t = self.anim_d - pulse_t
        arc = -0.16 if e % 2 == 0 else 0.16
        return Succession(
            ApplyMethod(tok.scale, 1.55, rate_func=there_and_back, run_time=pulse_t),
            Transform(tok, target, path_arc=arc, run_time=fly_t),
            run_time=self.anim_d,
        )

    def _s_sweep(self):
        # Sweep starts right at L2a. 4 waves so we can audit mid-flight.
        for wi, info in enumerate(self.wave_info):
            a, b = info["a"], info["b"]
            anims = []
            for k in range(a, b + 1):
                if self.role[k] == "base":
                    anims.append(self._base_anim(k))
                else:
                    anims.append(self._exp_anim(k))
            lag = self.interval / self.anim_d
            group = AnimationGroup(*anims, lag_ratio=lag)
            self._play_at(info["start"], group, run_time=info["dur"])
            for k in range(a, b + 1):
                if self.role[k] == "exp":
                    if k != EXAMPLE:
                        self.ledger.move(k, f"badge:{BASE_OF_EXP[k]}")
                    self.is_badge[k] = True
            self._audit(f"sweep {a}..{b}")

        self._audit("sweep complete 96/96")
        self._audit_roles("sweep complete")

        t_c = SEG["S14_L2c"]["start"]
        self._play_at(max(self._now() + 0.02, t_c + 0.04),
                      FadeOut(self.bottom_cap),
                      FadeIn(self.job_cap, shift=UP * 0.03),
                      FadeIn(self.counter_ring, scale=0.8),
                      Create(self.counter_tick),
                      self.counter.animate.set_color(GREEN).scale(1.10),
                      self.counter_den.animate.set_color(GREEN),
                      run_time=0.36)
        self.counter.set_opacity(1.0)
        self.counter_den.set_opacity(1.0)
        self.job_cap.set_opacity(1.0)
        self.counter_ring.set_stroke(opacity=1.0).set_fill(opacity=1.0)
        self.counter_tick.set_stroke(opacity=1.0)
        self._play_at(max(self._now() + 0.02, t_c + 0.42),
                      self._bump(self.tokens[96], 1.10),
                      run_time=0.30)

        # cleanup ladders + cell ghosts in the gap before L3
        t_clean = SEG["S14_L2c"]["end"] + 0.10
        self._play_at(t_clean,
                      FadeOut(self.job_cap),
                      FadeOut(self.rail_o), FadeOut(self.rail_v),
                      FadeOut(self.title_o), FadeOut(self.title_v),
                      *[FadeOut(g) for g in self.cell_ghosts],
                      FadeOut(self.legend),
                      run_time=0.42)
        self.legend.set_opacity(0.0)
        if self.legend in self.mobjects:
            self.remove(self.legend)

    def _update_trace_dots(self):
        t0, t1 = self._dot_t0, self._dot_t1
        p = 0.0 if self._now() <= t0 else (1.0 if self._now() >= t1 else (self._now() - t0) / (t1 - t0))
        y = self.py_bot + p * (self.py_top - self.py_bot)
        self.trace_dots[0].set_y(y)
        self.trace_dots[1].set_y(y)

    # -------------------------------------------------------- L3: endpoints/map
    def _s_picture(self):
        t_a = SEG["S14_L3a"]["start"]
        t_b = SEG["S14_L3b"]["start"]
        t_c = SEG["S14_L3c"]["start"]
        t_tracks = self._cue("S14_L3b", ["tracks"], 0.50)
        t_96 = self._cue("S14_L3a", ["96"], 0.48)
        t_begin = self._cue("S14_L3b", ["begins"], 0.78)
        t_ends = self._cue("S14_L3b", ["ends"], 0.92)
        t_overlaps = self._cue("S14_L3c", ["overlaps"], 0.70)
        self._dot_t0 = t_b + 0.15
        self._dot_t1 = t_ends + 0.30
        self._update_trace_dots()

        # Invisible zero-opacity objects that appear later in L3c.
        self.add(*self.panel_bands, self.leftover_label, self.checks,
                 self.trace_dots, self.book_cap)
        self.trace_dots.add_updater(lambda _m: self._update_trace_dots())

        # Panel appears with "A picture can show..."
        self._play_at(max(self._now() + 0.02, t_a + 0.05),
                      FadeIn(self.board_frame),
                      FadeIn(self.panel_title, shift=UP * 0.03),
                      FadeIn(self.panel_labels),
                      FadeIn(self.panel_rungs),
                      run_time=0.45)
        seg_anims = [FadeIn(s, scale=0.92) for s in self.panel_segs]
        self._play_at(max(self._now() + 0.02, t_a + 0.25),
                      LaggedStart(*seg_anims, lag_ratio=0.35),
                      run_time=1.05)
        self._play_at(max(self._now() + 0.02, t_96 - 0.05),
                      self._bump(self.counter, 1.10),
                      self._bump(self.panel_title, 1.05),
                      run_time=0.34)
        self.counter.set_opacity(1.0)

        # Bookkeeping caption and tracer dots during L3b's opening clause.
        self._play_at(max(self._now() + 0.02, t_b + 0.10),
                      self.book_cap.animate.set_opacity(1.0),
                      self.trace_dots.animate.set_opacity(1.0),
                      run_time=0.36)
        self.book_cap.set_opacity(1.0)
        self.trace_dots.set_opacity(1.0)
        self._play_at(max(self._now() + 0.02, t_tracks - 0.34),
                      FadeOut(self.book_cap),
                      run_time=0.25)

        # Endpoint ticks + traced strip readouts.
        self._play_at(max(self._now() + 0.02, t_tracks - 0.12),
                      LaggedStart(*[FadeIn(t) for t in self.panel_ticks], lag_ratio=0.02),
                      run_time=0.42)
        step = (t_ends - t_tracks + 0.40) / len(self.readouts)
        prev = None
        for i, item in enumerate(self.readouts):
            when = t_tracks + i * step
            s = item["strip"]
            seg = self.panel_seg_by_strip[id(s)]
            anims = [FadeIn(item["label"], shift=UP * 0.03),
                     seg.animate.set_stroke(width=3.0).set_fill(opacity=1.0)]
            if prev is not None:
                anims.append(FadeOut(prev))
            self._play_at(max(self._now() + 0.01, when), *anims, run_time=0.24)
            self._play_at(max(self._now() + 0.01, when + 0.10),
                          seg.animate.set_stroke(width=1.2).set_fill(opacity=0.86),
                          run_time=0.18)
            prev = item["label"]
        if prev is not None:
            self._play_at(max(self._now() + 0.02, max(t_ends + 0.35, self._now() + 0.05)),
                          FadeOut(prev), run_time=0.25)

        self.leftover_label.set_opacity(1.0)
        # L3c: highlight the leftover runs, then no gaps / no overlaps.
        self._play_at(max(self._now() + 0.02, t_c + 0.02),
                      FadeOut(self.trace_dots),
                      run_time=0.22)
        self._play_at(max(self._now() + 0.02, t_c + 0.08),
                      *[band.animate.set_stroke(opacity=0.75).set_fill(opacity=0.16)
                        for band in self.panel_bands],
                      self.leftover_label.animate.set_opacity(1.0),
                      *[self._bump(self.panel_seg_by_strip[id(s)], 1.05)
                        for s in STRIPS if s["kind"] in ("coin", "domino_quad", "crumb")],
                      run_time=0.42)
        self.leftover_label.set_opacity(1.0)
        self._play_at(max(self._now() + 0.02, t_overlaps - 0.05),
                      self.checks.animate.set_opacity(1.0),
                      *[self._bump(b, 1.04) for b in self.panel_bands],
                      run_time=0.34)
        self.checks.set_opacity(1.0)
        if self.lean_badge is not None:
            self._play_at(max(self._now() + 0.02, t_overlaps + 0.28),
                          FadeIn(self.lean_badge, shift=UP * 0.03),
                          run_time=0.34)
            self.checks.move_to([5.05, -3.60, 0.0])
        self._audit("strip endpoints and leftover runs")
        self._audit_roles("final")

        # Hold, then gentle fade.
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.82))
        self._play(*[FadeOut(m) for m in list(self.mobjects)],
                   run_time=0.72)
        self._wait_to(TOTAL)
