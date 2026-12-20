#!/usr/bin/env python3
"""S10 preview: "Which tiles do the columns need?" (revised 22-scene script).

Follows the revised S10 rows of research/beautiful/EXPLAINER_SCRIPT.md:

  1. tile shapes (triple 3 cells, quad 4 cells); the n = 11 tile of four
     neighbouring exponents 15, 17, 19, 21 with 15 + 21 = 17 + 19 = 36;
  2. ILLUSTRATION columns of heights 7, 5, 6, 4: quads fill from the top, the
     remaining head slot is a triple / a five / a six / nothing;
  3. n = 48 (verified close-up): the board of 96 numbers settles into columns
     1, 3, ..., 23 (48 base cells) and ladders O (25 ... 95) and V (50 ... 94)
     (48 exponent rungs); head slots are coloured GREEN triples (cols 13-23),
     PURPLE five (col 5), GOLD six (col 3), GREY quads (cols 7, 9, 11 and
     column 1 cells 8-64), BROWN tray (column 1 cells 1, 2, 4);
  4. the column silhouettes are grouped by colour; heights 3/5/6/4 are shown
     and the six green triple outlines move beside the ladders.

Every displayed integer comes from video/s10/data/s10_data.json (built by
make_data.py from the verified Lean literals data_n48.json / data_n11.json and
re-checked in qa_check.py).  Every number 1..96 is a single physical token
tracked by the shared video/tile_invariants.TileLedger: the four n = 11
illustration tokens 15, 17, 19, 21 are the SAME tokens that later become bases
in columns 15, 17, 19, 21; no duplicate is ever FadeIn'd.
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
    SILVER, SLATE, TWOS, NumberTile, FactorChip, ExpBadge, check_path, caption,
    side_label,
)
from tile_invariants import TileConservationError, TileLedger, check_tile_conservation  # noqa: E402

BROWN = "#A0703C"

TIMING_PATH = Path(os.environ.get("S10_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s10/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s10_data.json"
DATA = json.loads(DATA_PATH.read_text())

N = int(DATA["n"])
N_NUMBERS = int(DATA["N"])
if (N, N_NUMBERS) != (48, 96):
    raise SystemExit("S10 expects the n = 48 board (N = 96)")

COL_META = {int(c["column"]): c for c in DATA["columns"]}
COL_KEYS = sorted(COL_META)
if COL_KEYS != list(range(1, 24, 2)):
    raise SystemExit(f"unexpected n = 48 columns: {COL_KEYS}")

N11Q = DATA["n11_quad"]
QN = [int(x) for x in N11Q["numbers"]]
if QN != [15, 17, 19, 21]:
    raise SystemExit(f"unexpected n = 11 quad: {QN}")
if int(N11Q["outside_sum"]) != int(N11Q["inside_sum"]):
    raise SystemExit("n = 11 arithmetic does not balance")
QSUM = int(N11Q["outside_sum"])
if QN[0] + QN[3] != QSUM or QN[1] + QN[2] != QSUM:
    raise SystemExit("n = 11 outside/inside sums disagree")
QSTEP = QN[1] - QN[0]
if [QN[i + 1] - QN[i] for i in range(3)] != [QSTEP] * 3:
    raise SystemExit("n = 11 quad is not evenly spaced")

TRIPLE_COLS = [int(t["column"]) for t in DATA["triples"]]
FIVE_COLS = [int(f["column"]) for f in DATA["fives"]]
SIX_COLS = [int(s["column"]) for s in DATA["sixes"]]
QUAD_META = DATA["quads"]
TRAY_CELLS = [int(x) for x in DATA["tray_cells"]]
if TRIPLE_COLS != [13, 15, 17, 19, 21, 23]:
    raise SystemExit(f"unexpected triple columns: {TRIPLE_COLS}")
if FIVE_COLS != [5] or SIX_COLS != [3]:
    raise SystemExit(f"unexpected five/six columns: {FIVE_COLS}/{SIX_COLS}")
if [int(q["column"]) for q in QUAD_META] != [1, 7, 9, 11]:
    raise SystemExit("unexpected quad columns")
if TRAY_CELLS != [1, 2, 4]:
    raise SystemExit(f"unexpected tray cells: {TRAY_CELLS}")

LADDER_O = [int(x) for x in DATA["ladder_O"]]
LADDER_V = [int(x) for x in DATA["ladder_V"]]
if LADDER_O != list(range(25, 96, 2)) or LADDER_V != list(range(50, 95, 4)):
    raise SystemExit("unexpected ladder rungs")

# exact n = 48 board partition of 1..96
BASE_LEVEL: dict[int, tuple[int, int]] = {}
for k, meta in COL_META.items():
    for j, m in enumerate(meta["cells"]):
        BASE_LEVEL[int(m)] = (k, j)
if sorted(BASE_LEVEL) != sorted(m for m in range(1, 97) if m not in LADDER_O and m not in LADDER_V):
    raise SystemExit("base cells are not the complement of the ladders")
if sorted(set(BASE_LEVEL) | set(LADDER_O) | set(LADDER_V)) != list(range(1, 97)):
    raise SystemExit("n = 48 board is not 1..96")
if set(BASE_LEVEL) & set(LADDER_O) or set(BASE_LEVEL) & set(LADDER_V) or set(LADDER_O) & set(LADDER_V):
    raise SystemExit("n = 48 board overlaps")
for m in QN:
    if BASE_LEVEL.get(m) != (m, 0):
        raise SystemExit(f"n = 11 quad token {m} is not a level-0 n = 48 base")

# ---- geometry ----------------------------------------------------------------
# Stage A: tile shapes and the n = 11 example
SHAPE_CELL = 0.62
SHAPE_PITCH = 0.68
SHAPE_Y0 = -1.25
SHAPE_X_TRIPLE = -5.85
SHAPE_X_QUAD = -4.45
QTILE = 0.62
QPITCH = 0.68
QX = -2.05
QY0 = SHAPE_Y0
PARK_X = 6.52
PARK_TILE = 0.32
PARK_PITCH = 0.38
PARK_Y0 = 1.32

# Stage B: illustration columns
ILL_X = [-4.30, -1.45, 1.40, 4.25]
ILL_H = [7, 5, 6, 4]
ILL_CELL = 0.58
ILL_PITCH = 0.60
ILL_Y0 = -2.15

# Stage C/D: n = 48 board
TILE_C = 0.46
PITCH = 0.56
X0 = -6.10
COL_X = {k: X0 + i * PITCH for i, k in enumerate(COL_KEYS)}
COL_Y0 = -2.15
DY = 0.52
COL_LABEL_Y = -2.72

GRID_TILE = 0.42
GRID_Y0 = -1.85
GRID_DY = 0.45

RUNG_SIZE = 0.14
LAD_STEP = 0.1420
LAD_Y0 = -2.50
LAD_XO = 2.60
LAD_XV = 4.82

FRAME_PAD = 0.025
GROUP_SCALE = 0.62
GROUP_BOTTOM = -2.05
GROUP_LABEL_Y = -2.60

Z_BACK = -4.0
Z_RAIL = -2.5
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2
Z_BADGE = 1.6

STYLE_SW = {"neutral": 2.4, "ghost": 2.0, "ticked": 2.2, "base": 2.8, "exponent": 2.6}


def grid_pos(m: int):
    idx = int(m) - 1
    col = idx % len(COL_KEYS)
    row = idx // len(COL_KEYS)
    return np.array([X0 + col * PITCH, GRID_Y0 + row * GRID_DY, 0.0])


def col_pos(k: int, level: int):
    return np.array([COL_X[k], COL_Y0 + level * DY, 0.0])


def base_pos(m: int):
    k, j = BASE_LEVEL[m]
    return col_pos(k, j)


def ladder_pos(m: int):
    if m in LADDER_O:
        return np.array([LAD_XO, LAD_Y0 + ((m - 25) // 2) * LAD_STEP, 0.0])
    idx = (m - 50) // 4
    return np.array([LAD_XV, LAD_Y0 + idx * LAD_STEP, 0.0])


class S10Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.tokens = {}
        self.backdrops = []
        self.annots = []
        self.ledger = TileLedger(range(1, N_NUMBERS + 1), initial=None)
        self._example_placed = False
        self._board_placed = False
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._s_l1()
        self._s_l2()
        self._s_l3()
        self._s_l4()

        if abs(self.clock - TOTAL) > 0.15:
            print(f"[S10] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S10] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s")
        self._write_audit()
        print(f"[S10] tile conservation checks passed: {len(self.audit_log)}")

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

    def _cue(self, seg_id: str, tokens, frac: float = 0.7,
             occurrence: int = 0) -> float:
        """Absolute time of a spoken token (or fallback fraction of the segment)."""
        if isinstance(tokens, str):
            tokens = [tokens]
        wanted = {self._norm(t) for t in tokens}
        seg = SEG[seg_id]
        hits = []
        for w in TIMING.get("word_times", {}).get(seg_id, []):
            if self._norm(w["w"]) in wanted:
                hits.append(float(seg["start"]) + float(w["start"]))
        if hits:
            try:
                return hits[occurrence]
            except IndexError:
                return hits[0]
        return float(seg["start"]) + frac * (float(seg["end"]) - float(seg["start"]))

    def _frac(self, seg_id: str, frac: float) -> float:
        seg = SEG[seg_id]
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
            print(f"[S10] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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

    def _enforce_paint_order(self):
        for m in self.backdrops:
            m.set_z_index(Z_BACK, family=True)
        for m in self.annots:
            m.set_z_index(Z_ANNOT, family=True)
        for mob in self.mobjects:
            num = getattr(mob, "token_num", None)
            if num is None:
                continue
            kind = self.layer.get(num, "exp")
            if kind == "base":
                mob.set_z_index(Z_BASE, family=True)
            else:
                mob.set_z_index(Z_EXP, family=True)

    def _mk_tile(self, m: int, state: str, size: float, pos):
        t = NumberTile(m, size=size, state=state)
        t.token_num = int(m)
        t.is_badge = False
        sw = STYLE_SW[state] * max(0.22, min(1.0, size / 0.86))
        t.box.set_stroke(width=max(0.6, sw))
        t.move_to(pos)
        return t

    def _new_token(self, m: int, state: str, size: float, pos, layer: str):
        t = self._mk_tile(m, state, size, pos)
        self.layer[int(m)] = layer
        self.tokens[int(m)] = t
        return t

    # --------------------------------------------------------------- tile audits
    def _audit(self, tag: str, expected=None):
        expected = list(range(1, N_NUMBERS + 1)) if expected is None else list(expected)
        try:
            self.ledger.check(expected=expected)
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
        exp = set(expected)
        missing = [n for n in expected if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in exp)
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": len(expected), "ok": True})
        print(f"[S10] tile OK ({tag}): {len(expected)} unique tokens")

    def _write_audit(self):
        locs = self.ledger.check(expected=range(1, N_NUMBERS + 1))
        out = {
            "ok": True,
            "scene": "S10",
            "n": N,
            "N": N_NUMBERS,
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": sorted(int(m) for m, loc in locs.items() if loc == "board"),
                "ladder_O": sorted(int(m) for m, loc in locs.items() if loc == "ladder:O"),
                "ladder_V": sorted(int(m) for m, loc in locs.items() if loc == "ladder:V"),
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("10  ·  WHICH TILES DO THE COLUMNS NEED?", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.add(self.chapter)

    def _pill(self, text: str, color: str, width: float, pos, size: float = 24):
        pill = RoundedRectangle(
            width=width, height=0.52, corner_radius=0.26,
            stroke_color=color, stroke_width=2.0,
            fill_color="#1F1F1F", fill_opacity=0.92,
        ).move_to(pos)
        txt = caption(text, size=size, color=color, weight="BOLD").move_to(pill)
        g = VGroup(pill, txt)
        self._reg(pill)
        self._reg(txt)
        return g

    # ---------------------------------------------- 1. shapes + 15+21 = 17+19
    def _shape_column(self, n_cells: int, x: float, color: str):
        cells = VGroup()
        for j in range(n_cells):
            cell = RoundedRectangle(
                width=SHAPE_CELL, height=SHAPE_CELL, corner_radius=0.12,
                stroke_color=color, stroke_width=2.4,
                fill_color="#202020", fill_opacity=0.9,
            ).move_to([x, SHAPE_Y0 + j * SHAPE_PITCH, 0.0])
            cells.add(cell)
        self._reg(cells)
        return cells

    def _s_l1(self):
        # tile shapes: triple (3 cells) and quad (4 cells)
        self.shape_triple = self._shape_column(3, SHAPE_X_TRIPLE, GREEN)
        self.shape_quad = self._shape_column(4, SHAPE_X_QUAD, SILVER)
        self.lab_triple = caption("triple", size=27, color=GREEN, weight="BOLD")
        self.lab_triple.move_to([SHAPE_X_TRIPLE, -1.88, 0])
        self.lab_triple2 = caption("3 cells", size=21, color=MUTED)
        self.lab_triple2.move_to([SHAPE_X_TRIPLE, -2.24, 0])
        self.lab_quad = caption("quad", size=27, color=SILVER, weight="BOLD")
        self.lab_quad.move_to([SHAPE_X_QUAD, -1.88, 0])
        self.lab_quad2 = caption("4 cells", size=21, color=MUTED)
        self.lab_quad2.move_to([SHAPE_X_QUAD, -2.24, 0])
        self.shapes_title = caption("tile shapes", size=22, color=MUTED)
        self.shapes_title.move_to([(SHAPE_X_TRIPLE + SHAPE_X_QUAD) / 2, 1.72, 0])
        for o in (self.lab_triple, self.lab_triple2, self.lab_quad, self.lab_quad2,
                  self.shapes_title):
            self._reg(o)

        t = SEG["S10_L1a"]["start"]
        self._play_at(max(self._now() + 0.02, t + 0.03),
                      FadeIn(self.shapes_title),
                      FadeIn(self.shape_triple, shift=UP * 0.08),
                      FadeIn(self.shape_quad, shift=UP * 0.08),
                      FadeIn(self.lab_triple), FadeIn(self.lab_triple2),
                      FadeIn(self.lab_quad), FadeIn(self.lab_quad2),
                      run_time=0.55)

        # n = 11 tile: four neighbouring exponents 15, 17, 19, 21
        self.n11_frame = RoundedRectangle(
            width=QTILE + 0.16,
            height=3 * QPITCH + QTILE + 0.16,
            corner_radius=0.14, stroke_color=GOLD, stroke_width=2.6,
            fill_color=GOLD, fill_opacity=0.07,
        ).move_to([QX, QY0 + 1.5 * QPITCH, 0])
        self._reg(self.n11_frame, "backdrop")

        self.n11_label = MathTex("n", "=", "11", font_size=40)
        self.n11_label[0].set_color(BLUE)
        self.n11_label[1].set_color(MUTED)
        self.n11_label[2].set_color(GOLD)
        self.n11_label.move_to([QX, 1.46, 0])
        self.n11_cap = caption("four neighbours", size=22, color=MUTED)
        self.n11_cap.move_to([QX, -1.90, 0])
        self._reg(self.n11_label)
        self._reg(self.n11_cap)

        q_tokens = []
        for j, m in enumerate(QN):
            tok = self._new_token(m, "exponent", QTILE,
                                  [QX, QY0 + j * QPITCH, 0], "exp")
            q_tokens.append(tok)
            self.ledger.place(m, "board")
        self._example_placed = True
        self.q_tokens = q_tokens

        t = SEG["S10_L1b"]["start"]
        self._play_at(max(self._now() + 0.02, t + 0.04),
                      Create(self.n11_frame),
                      FadeIn(self.n11_label, shift=UP * 0.04),
                      FadeIn(self.n11_cap),
                      *[FadeIn(tk, scale=0.82) for tk in q_tokens],
                      run_time=0.55)
        self._audit("example n=11 quad", expected=QN)

        # evenly spaced: +2 between neighbours
        self.step_labels = VGroup()
        for j in range(3):
            lab = MathTex(f"+{QSTEP}", font_size=22, color=GOLD)
            lab.move_to([QX + 0.58, QY0 + (j + 0.5) * QPITCH, 0])
            self._reg(lab)
            self.step_labels.add(lab)
        t_even = self._cue("S10_L1b", ["evenly"], 0.45)
        self._play_at(max(self._now() + 0.02, t_even - 0.04),
                      *[FadeIn(o, scale=0.85) for o in self.step_labels],
                      run_time=0.34)

        # Take four neighbours.
        t_take = SEG["S10_L1c"]["start"]
        self._play_at(max(self._now() + 0.02, t_take + 0.02),
                      self._bump(self.n11_frame, 1.045),
                      *[self._bump(tk, 1.09) for tk in q_tokens],
                      self._bump(self.n11_cap, 1.08),
                      run_time=0.45)

        # The outside pair always adds up to the same as the inside pair.
        seg = "S10_L1d"
        nums_tex = [MathTex(str(x), font_size=54,
                            color=(BLUE if i in (0, 2) else GOLD))
                    for i, x in enumerate(QN)]
        op_tex = [MathTex(s, font_size=54, color=INK) for s in ("+", "=", "+")]
        # order: 15 + 21 = 17 + 19
        parts = [nums_tex[0], op_tex[0], nums_tex[3], op_tex[1],
                 nums_tex[1], op_tex[2], nums_tex[2]]
        self.eq = VGroup(*parts).arrange(RIGHT, buff=0.18).move_to([3.35, 0.80, 0])
        self.out_group = VGroup(parts[0], parts[1], parts[2])
        self.in_group = VGroup(parts[4], parts[5], parts[6])
        self.out_lab = caption("outside pair", size=22, color=BLUE, weight="BOLD")
        self.out_lab.next_to(self.out_group, DOWN, buff=0.30)
        self.in_lab = caption("inside pair", size=22, color=GOLD, weight="BOLD")
        self.in_lab.next_to(self.in_group, DOWN, buff=0.30)
        self.sum_tex = MathTex(rf"{QSUM} = {QSUM}", font_size=44, color=GREEN)
        self.sum_tex.move_to([3.35, -0.62, 0])
        for o in (self.eq, self.out_lab, self.in_lab, self.sum_tex):
            self._reg(o)

        t = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t + 0.02),
                      FadeIn(self.eq, scale=0.92),
                      FadeIn(self.out_lab), FadeIn(self.in_lab),
                      run_time=0.50)
        t_out = self._cue(seg, ["outside"], 0.10)
        self._play_at(max(self._now() + 0.02, t_out - 0.05),
                      *[self._bump(tk, 1.12) for tk in (q_tokens[0], q_tokens[3])],
                      self._bump(self.out_lab, 1.12),
                      run_time=0.40)
        t_same = self._cue(seg, ["same"], 0.62)
        self._play_at(max(self._now() + 0.02, t_same - 0.05),
                      FadeIn(self.sum_tex, scale=0.85),
                      run_time=0.36)
        t_in = self._cue(seg, ["inside"], 0.78)
        self._play_at(max(self._now() + 0.02, t_in - 0.05),
                      *[self._bump(tk, 1.12) for tk in (q_tokens[1], q_tokens[2])],
                      self._bump(self.in_lab, 1.12),
                      self._bump(self.sum_tex, 1.08),
                      run_time=0.40)

    # ------------------------------------------ 2. illustration: quads + heads
    def _ill_frame(self, levels, color: str, x: float, pad: float = 0.012):
        lo, hi = min(levels), max(levels)
        yb = ILL_Y0 + lo * ILL_PITCH - ILL_CELL / 2 - pad
        yt = ILL_Y0 + hi * ILL_PITCH + ILL_CELL / 2 + pad
        fr = RoundedRectangle(
            width=ILL_CELL + 2 * pad, height=yt - yb, corner_radius=0.11,
            stroke_color=color, stroke_width=3.0,
            fill_color=color, fill_opacity=0.13,
        ).move_to([x, (yb + yt) / 2, 0])
        self._reg(fr, "backdrop")
        return fr

    def _s_l2(self):
        # ---- transition away from stage A (during the pause after L1d)
        t_tr = SEG["S10_L2a"]["start"] - 0.50
        park_targets = []
        for j, m in enumerate(QN):
            park_targets.append(
                Transform(self.tokens[m],
                          self._mk_tile(m, "exponent", PARK_TILE,
                                        [PARK_X, PARK_Y0 + j * PARK_PITCH, 0]),
                          path_arc=0.16 if j % 2 == 0 else -0.16))
        cleanup = [self.shape_triple, self.shape_quad, self.lab_triple,
                   self.lab_triple2, self.lab_quad, self.lab_quad2,
                   self.shapes_title, self.n11_frame, self.n11_label,
                   self.n11_cap, self.step_labels, self.eq, self.out_lab,
                   self.in_lab, self.sum_tex]
        self._play_at(max(self._now() + 0.02, t_tr),
                      *[FadeOut(o) for o in cleanup],
                      *park_targets,
                      run_time=0.42)
        self.park_label = caption("n = 11", size=22, color=MUTED)
        self.park_label.move_to([PARK_X, 2.90, 0])
        self._reg(self.park_label)
        self.add(self.park_label)
        self._audit("n=11 example parked", expected=QN)

        # ---- illustration badge
        self.ill_badge = self._pill("ILLUSTRATION", MUTED, 2.55, [0.10, 3.08, 0], size=23)
        t = SEG["S10_L2a"]["start"]
        self._play_at(max(self._now() + 0.02, t + 0.02),
                      FadeIn(self.ill_badge[0]), FadeIn(self.ill_badge[1]),
                      run_time=0.34)

        # ---- illustration columns (empty cell outlines)
        self.ill_cells = {}
        self.ill_heights = {}
        self.ill_quads = {}
        self.ill_status = {}
        for h, x in zip(ILL_H, ILL_X):
            cells = VGroup()
            for j in range(h):
                cell = RoundedRectangle(
                    width=ILL_CELL, height=ILL_CELL, corner_radius=0.11,
                    stroke_color=DIM, stroke_width=2.0,
                    fill_color="#202020", fill_opacity=0.0,
                ).move_to([x, ILL_Y0 + j * ILL_PITCH, 0])
                self._reg(cell, "backdrop")
                cells.add(cell)
            self.ill_cells[h] = cells
            hl = MathTex(str(h), font_size=34, color=INK).move_to([x, -2.76, 0])
            self._reg(hl)
            self.ill_heights[h] = hl
            self.add(*cells, hl)

        # ---- L2a: use fours wherever we can -> quads fill from the top
        t = SEG["S10_L2a"]["start"]
        t_fours = self._cue("S10_L2a", ["fours"], 0.35)
        for h, x in zip(ILL_H, ILL_X):
            fr = self._ill_frame(list(range(h - 4, h)), SILVER, x)
            self.ill_quads[h] = fr
        self._play_at(max(self._now() + 0.02, t_fours - 0.05),
                      *[FadeIn(self.ill_quads[h], shift=DOWN * 0.50)
                        for h in ILL_H],
                      *[self._bump(self.ill_cells[h], 1.015) for h in ILL_H],
                      run_time=0.55)

        # ---- L2b: Three cells left? Make a triple. -> h = 7 head triple
        seg = "S10_L2b"
        self.ill_triple = self._ill_frame([0, 1, 2], GREEN, ILL_X[0])
        self.ill_status[7] = caption("head: triple", size=22, color=GREEN, weight="BOLD")
        self.ill_status[7].move_to([ILL_X[0], -3.20, 0])
        self._reg(self.ill_triple, "backdrop")
        self._reg(self.ill_status[7])
        t = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t + 0.04),
                      FadeIn(self.ill_triple, scale=1.08),
                      *[self._bump(self.ill_cells[7][j], 1.06) for j in range(3)],
                      run_time=0.40)
        t_tri = self._cue(seg, ["triple"], 0.66)
        self._play_at(max(self._now() + 0.02, t_tri - 0.05),
                      FadeIn(self.ill_status[7], shift=UP * 0.04),
                      run_time=0.30)

        # ---- L2c: One lonely cell? Borrow back a four and make a five.
        seg = "S10_L2c"
        self.ill_five = self._ill_frame([0, 1, 2, 3, 4], PURPLE, ILL_X[1])
        self.ill_status[5] = caption("five", size=22, color=PURPLE, weight="BOLD")
        self.ill_status[5].move_to([ILL_X[1], -3.20, 0])
        self._reg(self.ill_five, "backdrop")
        self._reg(self.ill_status[5])
        t = SEG[seg]["start"]
        # highlight the one lonely bottom cell
        self._play_at(max(self._now() + 0.02, t + 0.04),
                      *[self._bump(self.ill_cells[5][j], 1.05) for j in (0,)],
                      run_time=0.34)
        t_borrow = self._cue(seg, ["borrow"], 0.34)
        self._play_at(max(self._now() + 0.02, t_borrow - 0.05),
                      FadeOut(self.ill_quads[5]),
                      FadeIn(self.ill_five, scale=1.06),
                      FadeIn(self.ill_status[5], shift=UP * 0.04),
                      *[self._bump(self.ill_cells[5][j], 1.05) for j in range(5)],
                      run_time=0.45)

        # ---- L2d: Two lonely cells give us a six.
        seg = "S10_L2d"
        self.ill_six = self._ill_frame([0, 1, 2, 3, 4, 5], GOLD, ILL_X[2])
        self.ill_status[6] = caption("six", size=22, color=GOLD, weight="BOLD")
        self.ill_status[6].move_to([ILL_X[2], -3.20, 0])
        self.ill_status[4] = caption("nothing", size=22, color=MUTED, weight="BOLD")
        self.ill_status[4].move_to([ILL_X[3], -3.20, 0])
        for o in (self.ill_status[6], self.ill_status[4]):
            self._reg(o)
        self._reg(self.ill_six, "backdrop")
        t = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t + 0.04),
                      *[self._bump(self.ill_cells[6][j], 1.06) for j in (0, 1)],
                      FadeIn(self.ill_status[4], shift=UP * 0.04),
                      run_time=0.34)
        t_six = self._cue(seg, ["6", "six"], 0.72)
        self._play_at(max(self._now() + 0.02, t_six - 0.05),
                      FadeOut(self.ill_quads[6]),
                      FadeIn(self.ill_six, scale=1.06),
                      FadeIn(self.ill_status[6], shift=UP * 0.04),
                      *[self._bump(self.ill_cells[6][j], 1.04) for j in range(6)],
                      run_time=0.45)
        self._play_at(max(self._now() + 0.02, t_six + 0.22),
                      self._bump(self.ill_quads[4], 1.05),
                      run_time=0.32)

    # ------------------------------------------------------- 3. n = 48 board
    def _board_frame(self, levels, color: str, x: float):
        lo, hi = min(levels), max(levels)
        yb = COL_Y0 + lo * DY - TILE_C / 2 - FRAME_PAD
        yt = COL_Y0 + hi * DY + TILE_C / 2 + FRAME_PAD
        fr = RoundedRectangle(
            width=TILE_C + 2 * FRAME_PAD, height=yt - yb, corner_radius=0.09,
            stroke_color=color, stroke_width=3.2,
            fill_color=color, fill_opacity=0.17,
        ).move_to([x, (yb + yt) / 2, 0])
        self._reg(fr, "backdrop")
        return fr

    def _legend_chip(self, text: str, color: str, x: float, width: float = 1.55):
        g = self._pill(text, color, width, [x, 2.34, 0], size=21)
        return g

    def _s_l3(self):
        seg_a, seg_b, seg_c = "S10_L3a", "S10_L3b", "S10_L3c"
        # ---- transition into n = 48: badge, 96-token board grid
        self.n48_badge = self._pill("n = 48 (verified close-up)", GOLD, 4.55,
                                    [4.35, 3.30, 0], size=24)

        # final column labels
        self.col_labels = {}
        for k in COL_KEYS:
            lab = MathTex(str(k), font_size=24, color=INK).move_to([COL_X[k], COL_LABEL_Y, 0])
            self._reg(lab)
            self.col_labels[k] = lab

        t = SEG[seg_a]["start"]
        # remove stage B elements and parked label: every current mobject except
        # the chapter title and the four live number tokens.
        keep_ids = {id(self.chapter)} | {id(tk) for tk in self.tokens.values()}
        cleanup = [m for m in list(self.mobjects) if id(m) not in keep_ids]
        grid_anims = []
        for m in QN:
            grid_anims.append(Transform(
                self.tokens[m],
                self._mk_tile(m, "neutral", GRID_TILE, grid_pos(m)),
                path_arc=0.10))
        new_tokens = []
        for m in range(1, N_NUMBERS + 1):
            if m in self.tokens or m == 0:
                continue
            tk = self._new_token(m, "neutral", GRID_TILE, grid_pos(m), "exp")
            new_tokens.append(tk)
            self.ledger.place(m, "board")
        if len(new_tokens) != 92:
            raise SystemExit(f"expected 92 new tokens, got {len(new_tokens)}")
        self._board_placed = True
        self._play_at(max(self._now() + 0.02, t + 0.02),
                      *[FadeOut(o) for o in cleanup],
                      FadeIn(self.n48_badge[0]),
                      FadeIn(self.n48_badge[1]),
                      *[FadeIn(tk, scale=0.72) for tk in new_tokens],
                      *grid_anims,
                      run_time=0.50)
        self._audit("n=48 board grid")
        for k in COL_KEYS:
            self.add(self.col_labels[k])

        # ---- settle: bases to columns, exponents to ladders O and V
        dur_a = self._dur(seg_a)
        t_bases = t + max(0.72, 0.43 * dur_a)
        t_exps = t + max(1.24, 0.68 * dur_a)
        base_anims = []
        for m in range(1, N_NUMBERS + 1):
            if m in LADDER_O or m in LADDER_V:
                continue
            target = self._mk_tile(m, "base", TILE_C, base_pos(m))
            base_anims.append(Transform(self.tokens[m], target, path_arc=0.06))
        self._play_at(max(self._now() + 0.02, t_bases),
                      *base_anims, run_time=0.50)
        for m, (k, j) in BASE_LEVEL.items():
            self.layer[m] = "base"

        exp_anims = []
        for m in LADDER_O + LADDER_V:
            target = self._mk_tile(m, "exponent", RUNG_SIZE, ladder_pos(m))
            exp_anims.append(Transform(self.tokens[m], target, path_arc=-0.05))
        self._play_at(max(self._now() + 0.02, t_exps),
                      *exp_anims, run_time=0.50)
        for m in LADDER_O:
            self.ledger.move(m, "ladder:O")
            self.layer[m] = "exp"
        for m in LADDER_V:
            self.ledger.move(m, "ladder:V")
            self.layer[m] = "exp"
        self._audit("n=48 columns and ladders")

        # ---- ladder rails and titles
        self.rail_o = Line([LAD_XO, LAD_Y0 - 0.12, 0],
                           [LAD_XO, LAD_Y0 + 35 * LAD_STEP + 0.12, 0],
                           stroke_color=INK, stroke_width=1.8, stroke_opacity=0.45)
        self.rail_v = Line([LAD_XV, LAD_Y0 - 0.12, 0],
                           [LAD_XV, LAD_Y0 + 11 * LAD_STEP + 0.12, 0],
                           stroke_color=TWOS, stroke_width=1.8, stroke_opacity=0.55)
        self.title_o = caption(f"O  ·  {LADDER_O[0]} … {LADDER_O[-1]}", size=25,
                               color=INK, weight="BOLD")
        self.title_o.move_to([LAD_XO, 2.78, 0])
        self.title_v = caption(f"V  ·  {LADDER_V[0]} … {LADDER_V[-1]}", size=25,
                               color=TWOS, weight="BOLD")
        self.title_v.move_to([4.70, LAD_Y0 + 11 * LAD_STEP + 0.42, 0])
        for o in (self.rail_o, self.rail_v):
            self._reg(o, "backdrop")
        for o in (self.title_o, self.title_v):
            self._reg(o)
        self.add(self.rail_o, self.rail_v, self.title_o, self.title_v)
        # rails behind rungs
        for o in (self.rail_o, self.rail_v):
            o.set_z_index(Z_RAIL, family=True)

        # ---- head frames and legend chips
        self.head_frames = {"triple": [], "five": [], "six": [], "quad": [], "tray": []}
        for k in COL_KEYS:
            meta = COL_META[k]
            kind = meta["head"]["kind"]
            if kind == "triple":
                fr = self._board_frame([0, 1, 2], GREEN, COL_X[k])
                self.head_frames["triple"].append(fr)
            elif kind == "five":
                fr = self._board_frame([0, 1, 2, 3, 4], PURPLE, COL_X[k])
                self.head_frames["five"].append(fr)
            elif kind == "six":
                fr = self._board_frame([0, 1, 2, 3, 4, 5], GOLD, COL_X[k])
                self.head_frames["six"].append(fr)
            elif kind == "quad":
                fr = self._board_frame([0, 1, 2, 3], SILVER, COL_X[k])
                self.head_frames["quad"].append(fr)
            elif kind == "tray":
                frq = self._board_frame([3, 4, 5, 6], SILVER, COL_X[k])
                self.head_frames["quad"].append(frq)
                frt = self._board_frame([0, 1, 2], BROWN, COL_X[k])
                self.head_frames["tray"].append(frt)
            else:
                raise SystemExit(f"unknown head kind {kind}")
        # quads ordering: put column 1's quad last for grouping
        if len(self.head_frames["quad"]) == 4:
            # currently [1, 7, 9, 11] from column iteration; rotate to [7, 9, 11, 1]
            self.head_frames["quad"] = self.head_frames["quad"][1:] + self.head_frames["quad"][:1]

        self.legend = {
            "triple": self._legend_chip("triples ×6", GREEN, -5.45),
            "five": self._legend_chip("five ×1", PURPLE, -3.78),
            "six": self._legend_chip("six ×1", GOLD, -2.20),
            "quad": self._legend_chip("quads ×4", SILVER, -0.42),
            "tray": self._legend_chip("tray", BROWN, 1.20, width=1.25),
        }

        # L3b: six triples, one five and one six
        t_six1 = self._cue(seg_b, ["six"], 0.12, occurrence=0)
        self._play_at(max(self._now() + 0.02, t_six1 - 0.04),
                      *[FadeIn(fr, scale=1.05) for fr in self.head_frames["triple"]],
                      FadeIn(self.legend["triple"][0]), FadeIn(self.legend["triple"][1]),
                      run_time=0.42)
        t_five = self._cue(seg_b, ["five"], 0.55)
        self._play_at(max(self._now() + 0.02, t_five - 0.04),
                      FadeIn(self.head_frames["five"][0], scale=1.05),
                      FadeIn(self.legend["five"][0]), FadeIn(self.legend["five"][1]),
                      *[self._bump(self.tokens[m], 1.06)
                        for m in COL_META[FIVE_COLS[0]]["cells"]],
                      run_time=0.40)
        t_six2 = self._cue(seg_b, ["six"], 0.78, occurrence=-1)
        self._play_at(max(self._now() + 0.02, t_six2 - 0.04),
                      FadeIn(self.head_frames["six"][0], scale=1.05),
                      FadeIn(self.legend["six"][0]), FadeIn(self.legend["six"][1]),
                      *[self._bump(self.tokens[m], 1.06)
                        for m in COL_META[SIX_COLS[0]]["cells"]],
                      run_time=0.40)
        self._audit("heads triples/five/six")

        # L3c: Everything else fits in fours or goes in the tray.
        t_fours = self._cue(seg_c, ["fours"], 0.35)
        self._play_at(max(self._now() + 0.02, t_fours - 0.04),
                      *[FadeIn(fr, scale=1.05) for fr in self.head_frames["quad"]],
                      FadeIn(self.legend["quad"][0]), FadeIn(self.legend["quad"][1]),
                      run_time=0.45)
        t_tray = self._cue(seg_c, ["tray"], 0.84)
        self._play_at(max(self._now() + 0.02, t_tray - 0.04),
                      FadeIn(self.head_frames["tray"][0], scale=1.05),
                      FadeIn(self.legend["tray"][0]), FadeIn(self.legend["tray"][1]),
                      *[self._bump(self.tokens[m], 1.07) for m in TRAY_CELLS],
                      run_time=0.42)
        self._audit("quads and tray")

    # ------------------------------------- 4. group silhouettes, heights, move triples
    def _s_l4(self):
        seg_a, seg_b, seg_c = "S10_L4a", "S10_L4b", "S10_L4c"
        # order of silhouettes in the grouped row
        frame_order = (
            [("triple", fr) for fr in self.head_frames["triple"]] +
            [("five", fr) for fr in self.head_frames["five"]] +
            [("six", fr) for fr in self.head_frames["six"]] +
            [("quad", fr) for fr in self.head_frames["quad"]] +
            [("tray", fr) for fr in self.head_frames["tray"]]
        )
        if len(frame_order) != 13:
            raise SystemExit(f"expected 13 silhouettes, got {len(frame_order)}")

        group_colors = {"triple": GREEN, "five": PURPLE, "six": GOLD,
                        "quad": SILVER, "tray": BROWN}
        group_counts = {"triple": len(self.head_frames["triple"]),
                        "five": len(self.head_frames["five"]),
                        "six": len(self.head_frames["six"]),
                        "quad": len(self.head_frames["quad"]),
                        "tray": len(self.head_frames["tray"])}
        group_bounds = {}
        cursor = -6.03
        prev_kind = None
        self.group_targets = []
        scaled_w = (TILE_C + 2 * FRAME_PAD) * GROUP_SCALE
        for kind, fr in frame_order:
            if prev_kind is not None and kind != prev_kind:
                cursor += 0.60
            cx = cursor + scaled_w / 2
            cursor += scaled_w + 0.08
            orig_h = fr.height
            new_h = orig_h * GROUP_SCALE
            cy = GROUP_BOTTOM + new_h / 2
            self.group_targets.append((kind, fr, np.array([cx, cy, 0.0])))
            gb = group_bounds.setdefault(kind, [cx, cx])
            gb[0] = min(gb[0], cx)
            gb[1] = max(gb[1], cx)
            prev_kind = kind

        # dim the board columns (bases) only; the ladders stay visible
        dim_anims = [self.tokens[m].animate.set_opacity(0.08)
                     for m in sorted(BASE_LEVEL)]
        chip_fade = []
        for g in self.legend.values():
            chip_fade += [FadeOut(g[0]), FadeOut(g[1])]
        col_fade = [FadeOut(lab) for lab in self.col_labels.values()]

        self.shop_title = caption("shopping list", size=29, color=GOLD, weight="BOLD")
        self.shop_title.move_to([-2.45, 0.68, 0])
        self._reg(self.shop_title)

        t = SEG[seg_a]["start"]
        move_anims = [fr.animate.move_to(tgt).scale(GROUP_SCALE)
                      for _, fr, tgt in self.group_targets]
        self._play_at(max(self._now() + 0.02, t + 0.06),
                      *dim_anims, *chip_fade, *col_fade,
                      *move_anims,
                      run_time=0.85)
        self._play_at(max(self._now() + 0.02, t + 0.96),
                      FadeIn(self.shop_title, shift=UP * 0.05),
                      run_time=0.35)

        # group count labels
        self.group_labels = {}
        label_fmt = {"triple": "triples", "five": "five", "six": "six",
                     "quad": "quads", "tray": "tray"}
        for kind, (x0, x1) in group_bounds.items():
            cx = (x0 + x1) / 2
            n = group_counts[kind]
            txt = label_fmt[kind] if kind == "tray" else f"{n} {label_fmt[kind]}"
            lab = caption(txt, size=22, color=group_colors[kind], weight="BOLD")
            lab.move_to([cx, GROUP_LABEL_Y, 0])
            self._reg(lab)
            self.group_labels[kind] = lab
        self._play_at(max(self._now() + 0.02, t + 1.32),
                      *[FadeIn(lab, shift=UP * 0.04)
                        for lab in self.group_labels.values()],
                      run_time=0.34)
        self._audit("grouped silhouettes by colour")

        # L4b: But we can count how many tiles we'll need
        t_count = self._cue(seg_b, ["count", "tiles"], 0.30)
        self._play_at(max(self._now() + 0.02, t_count - 0.04),
                      *[self._bump(lab, 1.14) for lab in self.group_labels.values()],
                      *[self._bump(fr, 1.03) for _, fr, _ in self.group_targets],
                      run_time=0.40)
        t_tiles = self._cue(seg_b, ["tiles", "need"], 0.60)
        self._play_at(max(self._now() + 0.02, t_tiles - 0.04),
                      *[self._bump(lab, 1.12) for lab in self.group_labels.values()],
                      run_time=0.36)

        # L4c: heights of the columns
        self.height_labels = []
        cell_counts = {"triple": 3, "five": 5, "six": 6, "quad": 4, "tray": 3}
        for kind, fr, tgt in self.group_targets:
            lab = MathTex(str(cell_counts[kind]), font_size=26,
                          color=group_colors[kind])
            lab.move_to(tgt)
            self._reg(lab)
            self.height_labels.append((kind, fr, lab))
        t_heights = self._cue(seg_c, ["heights"], 0.46)
        self._play_at(max(self._now() + 0.02, t_heights - 0.04),
                      *[FadeIn(lab, scale=0.85) for _, _, lab in self.height_labels],
                      *[self._bump(lab, 1.12) for lab in self.group_labels.values()],
                      run_time=0.34)

        # move the six triple outlines beside the ladders (right of ladder V)
        triple_items = [(fr, lab) for (kind, fr, lab) in self.height_labels
                        if kind == "triple"]
        if len(triple_items) != 6:
            raise SystemExit("expected six triple outlines")
        stack_xs = [6.05, 6.75]
        rows = 3
        tgt_ys = [-1.64, -0.37, 0.90]
        stack_targets = []
        for i, (fr, lab) in enumerate(triple_items):
            tx = stack_xs[i % 2]
            ty = tgt_ys[i // 2]
            stack_targets.append((fr, lab, np.array([tx, ty, 0.0])))
        t_move = min(self._cue(seg_c, ["columns"], 0.68),
                     TOTAL - 0.75 - 0.85)
        if t_move < t_heights + 0.18:
            t_move = t_heights + 0.18
        move_anims = []
        for fr, lab, tgt in stack_targets:
            delta = tgt - fr.get_center()
            move_anims.append(fr.animate.shift(delta))
            move_anims.append(lab.animate.shift(delta))
        # move the "6 triples" label above the stack as well
        lab_tri = self.group_labels["triple"]
        stack_lab_tgt = np.array([(stack_xs[0] + stack_xs[1]) / 2, 1.80, 0.0])
        move_anims.append(lab_tri.animate.shift(stack_lab_tgt - lab_tri.get_center()))
        self._play_at(max(self._now() + 0.02, t_move),
                      *move_anims, run_time=0.75)
        self._audit("six triple outlines beside ladders")

        self._audit("final")

        # hold, then gentle fade
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.75))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
