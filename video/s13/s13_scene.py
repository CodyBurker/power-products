#!/usr/bin/env python3
"""S13 preview: "Coins and crumbs" (revised 22-scene script, 14:10-15:27).

Follows the five S13 rows of research/beautiful/EXPLAINER_SCRIPT.md beat by
beat on the verified n = 48 board (1..96), with the n = 11 coin inset borrowed
from the same physical tokens:

  1. the two ladders O (25..95 odd) and V (50..94 step 4) with used rungs
     dimmed and the free runs bright: O 55-57, O 69-95; V 58, V 90-94; 3 s pause;
  2. the long O run 69-95 is lifted into a work strip and chopped from the
     bottom into coins 69-75, 77-83, 85-91 (each becomes a round coin icon),
     leaving 93, 95;
  3. the n = 11 coin 17R, 15L, 21L, 19R on cells 2,4,8,16 (tokens borrowed from
     their n = 48 base columns, then returned) with torque 0; a generic O-coin
     cycles orders with torques 0,6,8,10,-6,-8,-10; the three n = 48 coins are
     pocketed into a bank icon;
  4. dominoes {55,57} and {93,95} (equal gaps) join into the tile of four
     57R,55L,95L,93R; V lone 58 and the domino {90,94} crack into crumbs;
  5. tray cells 1..64 take 94L on 1, 90R on 2, 58L on 4 and the quad on
     8,16,32,64; caption "crumbs <= 10".

All integers come from data/s13_data.json (computed by video/s13/make_data.py
from the verified Lean literals data_n48.json / data_n11.json).  Every number
1..96 is one physical token tracked by video/tile_invariants.TileLedger; no
duplicate token is ever FadeIn'd and tokens changing role/stage physically move
with Transform.  Paint order is enforced explicitly with z_index every frame.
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
    SILVER, SLATE, TWOS, NumberTile, ExpBadge, CrumbDisc, CoinPiece,
    check_path, caption,
)
from tile_invariants import (  # noqa: E402
    TileConservationError, TileLedger, check_tile_conservation,
)

TIMING_PATH = Path(os.environ.get("S13_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s13/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s13_data.json"
DATA = json.loads(DATA_PATH.read_text())

N = int(DATA["n"])
N_NUM = int(DATA["N"])
if (N, N_NUM) != (48, 96):
    raise SystemExit("S13 expects the n = 48 board (1..96)")

LADDER_O = [int(x) for x in DATA["ladder_O"]]
LADDER_V = [int(x) for x in DATA["ladder_V"]]
LADDER_OF = {m: "ladder:O" for m in LADDER_O}
LADDER_OF.update({m: "ladder:V" for m in LADDER_V})
USED_O = set(int(x) for x in DATA["used_O"])
USED_V = set(int(x) for x in DATA["used_V"])
FREE_O = [int(x) for x in DATA["free_O"]]
FREE_V = [int(x) for x in DATA["free_V"]]

COLUMN_KEYS = [int(x) for x in DATA["column_keys"]]
BASE_CELLS = {int(k): v for k, v in DATA["base_cells"].items()}
BASES = sorted(BASE_CELLS)
if BASES != sorted(set(range(1, N_NUM + 1)) - set(LADDER_O) - set(LADDER_V)):
    raise SystemExit("base cells are not the complement of the ladders")
if sorted(set(LADDER_O) | set(LADDER_V) | set(BASES)) != list(range(1, N_NUM + 1)):
    raise SystemExit("n = 48 tokens are not a permutation of 1..96")

FREE_RUNS = DATA["free_runs"]
COINS = DATA["coins"]
COIN_MEMBERS = [list(c["members_sorted"]) for c in COINS]
LEFTOVER_TOP = [int(x) for x in DATA["leftover_top"]]
DOMINOES = DATA["dominoes"]
LONE_V = [int(x) for x in DATA["lone_V"]]
QUAD = DATA["quad"]
QUAD_MEMBERS = [dict(m) for m in QUAD["members_bottom_to_top"]]
QUAD_CELLS = [int(x) for x in QUAD["cells"]]
CRUMBS = DATA["crumbs"]
TRAY_CELLS = [int(x) for x in DATA["tray_cells"]]
ORDERS = DATA["coin_orders"]
N11_COIN = ORDERS["n11_coin"]
N11_CELLS = [int(x) for x in N11_COIN["cells"]]
N11_MEMBERS = N11_COIN["members_bottom_to_top"]
CYCLE = ORDERS["cycle"]
MAX_CRUMBS = int(DATA["max_crumbs"])
CAPTION_CRUMBS = str(DATA["caption_crumbs"])

# exact structural assertions from the computed data
if [c["range"] for c in COINS] != [[69, 75], [77, 83], [85, 91]]:
    raise SystemExit(f"unexpected coin ranges: {[c['range'] for c in COINS]}")
if LEFTOVER_TOP != [93, 95]:
    raise SystemExit(f"unexpected leftover: {LEFTOVER_TOP}")
if [c["exp"] for c in CRUMBS] != [94, 90, 58] or [c["cell"] for c in CRUMBS] != [1, 2, 4]:
    raise SystemExit(f"unexpected crumbs: {CRUMBS}")
if [m["exp"] for m in QUAD_MEMBERS] != [57, 55, 95, 93] or QUAD_CELLS != [8, 16, 32, 64]:
    raise SystemExit(f"unexpected quad: {QUAD_MEMBERS} / {QUAD_CELLS}")
if TRAY_CELLS != [1, 2, 4, 8, 16, 32, 64]:
    raise SystemExit(f"unexpected tray cells: {TRAY_CELLS}")
if (N11_CELLS, [(m["exp"], m["side"]) for m in N11_MEMBERS]) != (
        [2, 4, 8, 16], [(17, "R"), (15, "L"), (21, "L"), (19, "R")]):
    raise SystemExit("unexpected n = 11 coin data")
if [o["torque"] for o in CYCLE] != [0, 6, 8, 10, -6, -8, -10]:
    raise SystemExit(f"unexpected coin order cycle: {CYCLE}")
if CAPTION_CRUMBS != f"crumbs ≤ {MAX_CRUMBS}" or MAX_CRUMBS != 10:
    raise SystemExit("unexpected crumbs caption constant")

# derived strings computed from the data (never typed by hand)
COIN_LABELS = [f"{c['range'][0]}–{c['range'][1]}" for c in COINS]
LEFTOVER_LABEL = f"{LEFTOVER_TOP[0]}, {LEFTOVER_TOP[1]} left"
O_STEP = FREE_RUNS["O"][1][1] - FREE_RUNS["O"][1][0]
SPACING_CAPTION = f"evenly spaced · step {O_STEP}"
GAP_O = int(DOMINOES["gaps"]["O"][0])
GAP_V = int(DOMINOES["gaps"]["V"][0])
QUAD_LEFT = sorted(int(m["exp"]) for m in QUAD_MEMBERS if m["side"] == "L")
QUAD_RIGHT = sorted(int(m["exp"]) for m in QUAD_MEMBERS if m["side"] == "R")
QUAD_EQ_TEX = (f"{QUAD_LEFT[0]}+{QUAD_LEFT[1]}="
               f"{QUAD_RIGHT[0]}+{QUAD_RIGHT[1]}={int(QUAD['left_sum'])}")
if QUAD_EQ_TEX != "55+95=57+93=150":
    raise SystemExit(f"unexpected quad equation: {QUAD_EQ_TEX}")
CRUMB_SIDE = {int(c["exp"]): str(c["side"]) for c in CRUMBS}
CRUMB_CELL = {int(c["exp"]): int(c["cell"]) for c in CRUMBS}
N11_ORDER_TEXT = str(N11_COIN["order_caption"])

# ---- geometry ----------------------------------------------------------------
HEADER_Y = 3.68

# Wide horizontal ladders: O 25..95 step 2, V 50..94 step 4 aligned below O.
O_Y = 2.70
O_X0 = -6.30
O_PITCH = 0.36
LAD_TILE = 0.30
V_Y = 1.86


def o_x(m: int) -> float:
    return O_X0 + LADDER_O.index(int(m)) * O_PITCH


def v_x(m: int) -> float:
    step = LADDER_O[1] - LADDER_O[0]
    return O_X0 + ((int(m) - LADDER_O[0]) / step) * O_PITCH


def ladder_pos(m: int):
    if m in LADDER_OF and LADDER_OF[m] == "ladder:O":
        return np.array([o_x(m), O_Y, 0.0])
    return np.array([v_x(m), V_Y, 0.0])


# Dimmed base columns strip (bottom-left): all 48 bases are active tokens.
BOARD_X0 = -6.45
BOARD_PITCH = 0.33
BOARD_Y0 = -3.30
BOARD_DY = 0.29
BOARD_TILE = 0.26


def board_pos(m: int):
    cell = BASE_CELLS[int(m)]
    idx = COLUMN_KEYS.index(int(cell["column"]))
    return np.array([BOARD_X0 + idx * BOARD_PITCH,
                     BOARD_Y0 + int(cell["level"]) * BOARD_DY, 0.0])


# L2 work strip for the lifted long O run 69..95.
STRIP_Y = 0.38
STRIP_X0 = -1.70
STRIP_PITCH = 0.60
STRIP_TILE = 0.52
STRIP_RUN = [int(x) for x in FREE_RUNS["O"][1]]


def strip_pos(i: int):
    return np.array([STRIP_X0 + i * STRIP_PITCH, STRIP_Y, 0.0])


COIN_R = 0.60
COIN_TOKEN = 0.30
COIN_OFFSETS = [(-0.16, 0.16), (0.16, 0.16), (-0.16, -0.16), (0.16, -0.16)]
COIN_CENTERS = [np.array([
    STRIP_X0 + (4 * i + 1.5) * STRIP_PITCH, STRIP_Y, 0.0]) for i in range(len(COINS))]


def coin_slot_pos(i: int, slot: int):
    dx, dy = COIN_OFFSETS[slot]
    return COIN_CENTERS[i] + np.array([dx, dy, 0.0])


# n = 11 inset (left) and generic O-coin panel (right)
N11_X = 0.20
N11_TILE = 0.50
N11_Y = [-3.34, -2.72, -2.10, -1.48]  # cells 2, 4, 8, 16 bottom -> top
N11_BADGE_SIZE = 0.38
N11_BADGE_OFF = np.array([0.38, 0.14, 0.0])


def n11_cell_pos(cell: int):
    idx = N11_CELLS.index(int(cell))
    return np.array([N11_X, N11_Y[idx], 0.0])


def n11_badge_pos(cell: int):
    return n11_cell_pos(cell) + N11_BADGE_OFF


GEN_X = 3.10
GEN_TILE = 0.52
GEN_Y = N11_Y
GEN_FRAME = 0.58


def gen_pos(level: int):
    return np.array([GEN_X, GEN_Y[int(level)], 0.0])


# L4 dominoes / quad / V stragglers
DOM_Y = -0.45
DOM_TILE = 0.52
PAIR_A_X = [-1.45, -0.85]   # 55, 57
PAIR_B_X = [0.35, 0.95]     # 93, 95
QUAD_X = 2.40
QUAD_Y = [-2.45, -1.85, -1.25, -0.65]  # bottom -> top
QUAD_TILE = 0.50
V_WORK_Y = -1.25
V58_X = 4.55
V90_X = 5.65
V94_X = 6.25
V_TILE = 0.50

# Bank icon (bottom-right, stays to the end of the scene)
BANK_C = np.array([5.95, -3.05, 0.0])
BANK_W, BANK_H = 1.90, 0.95
BANK_SLOT_X = [5.45, 5.95, 6.45]
BANK_SLOT_R = 0.24
BANK_TOKEN = 0.14
BANK_TOKEN_OFF = [(-0.07, 0.07), (0.07, 0.07), (-0.07, -0.07), (0.07, -0.07)]

# Tray (column 1) for L5
TRAY_X = -1.50
TRAY_TILE = 0.50
TRAY_PITCH = 0.58
TRAY_Y = [-3.20 + j * TRAY_PITCH for j in range(len(TRAY_CELLS))]
TRAY_BADGE_SIZE = 0.34
TRAY_BADGE_OFF = np.array([0.42, 0.12, 0.0])


def tray_pos(cell: int):
    idx = TRAY_CELLS.index(int(cell))
    return np.array([TRAY_X, TRAY_Y[idx], 0.0])


def tray_badge_pos(cell: int):
    return tray_pos(cell) + TRAY_BADGE_OFF


# Explicit paint-order layers (never rely on creation order).
Z_BACK = -4.0
Z_RAIL = -2.5
Z_BASE = -1.0
Z_EXP = 0.5
Z_PROP = 1.0
Z_BADGE = 1.8
Z_ANNOT = 2.6


class S13Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.tokens = {}
        self.roles = {}
        self.default_opacity = {}
        self.backdrops = []
        self.annots = []
        self.coin_circles = []
        self.l2_helpers = []
        self.n11_helpers = []
        self.generic_helpers = []
        self.generic_tokens = []
        self.bank_helpers = []
        self.pair_helpers = []
        self.quad_helpers = []
        self.v_helpers = []
        self.tray_helpers = []
        self.crumb_caption_helpers = []
        self.add_updater(lambda _dt: self._enforce_paint_order())

        # Shared invariant starts at the exact n = 48 board state.
        self.ledger = TileLedger(range(1, N_NUM + 1))
        for m in LADDER_O:
            self.ledger.move(m, "ladder:O")
        for m in LADDER_V:
            self.ledger.move(m, "ladder:V")

        self._header()
        self._build_board()
        self._s_l1()
        self._s_l2()
        self._s_l3()
        self._s_l4()
        self._s_l5()

        drift = self.clock - TOTAL
        ok = abs(drift) <= 0.10
        if not ok:
            print(f"[S13] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s "
                  f"(drift {drift:+.3f}s)")
        else:
            print(f"[S13] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s "
                  f"(drift {drift:+.3f}s)")
        self.timing_check = {
            "clock": round(self.clock, 4), "timeline": round(TOTAL, 4),
            "drift": round(drift, 4), "ok": ok,
        }
        self._write_audit()
        print(f"[S13] tile conservation checks passed: {len(self.audit_log)}")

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
            print(f"[S13] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
        self.clock = now

    def _play(self, *anims, run_time: float = 0.6, **kwargs):
        self._enforce_paint_order()
        self.play(*anims, run_time=run_time, **kwargs)
        self._enforce_paint_order()
        self.clock = self._now()

    def _play_at(self, when: float, *anims, run_time: float = 0.6, **kwargs):
        self._wait_to(max(self._now() + 0.01, when))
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
            kind = self.layer.get(int(num), "exp")
            if kind == "base":
                mob.set_z_index(Z_BASE, family=True)
            elif getattr(mob, "is_badge", False):
                mob.set_z_index(Z_BADGE, family=True)
            else:
                mob.set_z_index(Z_EXP, family=True)

    def _tile(self, m: int, state: str, size: float, pos, kind: str):
        t = NumberTile(int(m), size=size, state=state)
        t.token_num = int(m)
        t.is_badge = False
        t.move_to(pos)
        self.tokens[int(m)] = t
        self.layer[int(m)] = kind
        self.roles[int(m)] = "base" if kind == "base" else "exp"
        return t

    def _audit(self, tag: str):
        try:
            locations = self.ledger.check()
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
        exp = list(range(1, N_NUM + 1))
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({
            "tag": tag, "count": N_NUM, "ok": True,
            "by_location": self.ledger.by_location(),
        })
        print(f"[S13] tile OK ({tag}): {N_NUM} unique tokens | {self.ledger.summary()}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S13",
            "n": N,
            "N": N_NUM,
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "timing_check": self.timing_check,
            "roles": {
                "base": sorted(n for n, r in self.roles.items() if r == "base"),
                "exp": sorted(n for n, r in self.roles.items() if r == "exp"),
            },
            "displayed": {
                "free_runs_O": FREE_RUNS["O"],
                "free_runs_V": FREE_RUNS["V"],
                "coin_ranges": [c["range"] for c in COINS],
                "leftover": LEFTOVER_TOP,
                "quad": [(m["exp"], m["side"]) for m in QUAD_MEMBERS],
                "quad_cells": QUAD_CELLS,
                "crumbs": [(c["exp"], c["cell"], c["side"]) for c in CRUMBS],
                "tray_cells": TRAY_CELLS,
                "n11_coin": [(m["exp"], m["side"]) for m in N11_MEMBERS],
                "n11_cells": N11_CELLS,
                "coin_cycle": [o["torque"] for o in CYCLE],
                "caption_crumbs": CAPTION_CRUMBS,
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("13  ·  COINS AND CRUMBS", size=25, color=MUTED)
        self.chapter.move_to([-6.55, HEADER_Y, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.n48_label = MathTex("n", "=", "48", font_size=44)
        self.n48_label[0].set_color(BLUE)
        self.n48_label[1].set_color(MUTED)
        self.n48_label[2].set_color(GOLD)
        self.n48_label.move_to([5.70, 3.62, 0.0])
        self._reg(self.n48_label)
        self.add(self.chapter, self.n48_label)

    # --------------------------------------------------------------- initial board
    def _build_board(self):
        # rails of the two horizontal ladders
        self.rail_o = VGroup(*[
            Line([-6.60, O_Y + dy, 0], [6.60, O_Y + dy, 0],
                 stroke_color=INK, stroke_width=2.0, stroke_opacity=0.28)
            for dy in (-0.23, 0.23)
        ])
        self.rail_v = VGroup(*[
            Line([-1.98, V_Y + dy, 0], [6.30, V_Y + dy, 0],
                 stroke_color=TWOS, stroke_width=2.0, stroke_opacity=0.34)
            for dy in (-0.23, 0.23)
        ])
        for r in (self.rail_o, self.rail_v):
            self._reg(r, "backdrop")
        self.add(self.rail_o, self.rail_v)

        self.lab_o = caption("O", size=30, color=INK, weight="BOLD").move_to(
            [-6.86, O_Y, 0.0])
        self.lab_v = caption("V", size=30, color=TWOS, weight="BOLD").move_to(
            [-2.18, V_Y, 0.0])
        self._reg(self.lab_o)
        self._reg(self.lab_v)
        self.add(self.lab_o, self.lab_v)

        # 48 base tokens in a dimmed columns strip (all active tokens)
        for m in BASES:
            t = self._tile(m, "base", BOARD_TILE, board_pos(m), "base")
            t.set_opacity(0.42)
            self.default_opacity[m] = 0.42
            self.add(t)
        self.board_label = caption("bases", size=22, color=MUTED).move_to(
            [-4.65, -1.25, 0.0])
        self._reg(self.board_label)
        self.add(self.board_label)

        # 48 exponent tokens on the ladders: used dimmed, free bright
        for m in LADDER_O + LADDER_V:
            t = self._tile(m, "exponent", LAD_TILE, ladder_pos(m), "exp")
            is_free = m in set(FREE_O) | set(FREE_V)
            op = 1.0 if is_free else 0.20
            t.set_opacity(op)
            self.default_opacity[m] = op
            self.add(t)

        # free-run range captions (appear at L1b)
        self.run_caps = [
            caption(f"O {FREE_RUNS['O'][0][0]}–{FREE_RUNS['O'][0][-1]}", size=24,
                    color=GOLD).move_to([-0.72, 3.16, 0.0]),
            caption(f"O {FREE_RUNS['O'][1][0]}–{FREE_RUNS['O'][1][-1]}", size=24,
                    color=GOLD).move_to([3.96, 3.16, 0.0]),
            caption(f"V {FREE_RUNS['V'][0][0]}", size=24, color=TWOS).move_to(
                [-0.36, 1.46, 0.0]),
            caption(f"V {FREE_RUNS['V'][1][0]}–{FREE_RUNS['V'][1][-1]}", size=24,
                    color=TWOS).move_to([5.76, 1.46, 0.0]),
        ]
        for c in self.run_caps:
            self._reg(c)

        # L2 work helpers (created early, revealed when needed)
        self.bottom_arrow = Arrow([-2.66, STRIP_Y, 0], [-2.00, STRIP_Y, 0],
                                  buff=0.03, stroke_color=GOLD, stroke_width=2.4,
                                  tip_length=0.15, max_tip_length_to_length_ratio=0.4)
        self.bottom_cap = caption("bottom", size=22, color=GOLD).move_to(
            [-2.33, STRIP_Y + 0.30, 0.0])
        self._reg(self.bottom_arrow)
        self._reg(self.bottom_cap)
        self.l2_helpers.extend([self.bottom_arrow, self.bottom_cap])

        self.group_brackets = []
        self.group_labels = []
        groups = [(COINS[i]["members_sorted"], COIN_CENTERS[i][0]) for i in range(3)]
        for members, _cx in groups:
            idx0 = STRIP_RUN.index(int(members[0]))
            idx1 = STRIP_RUN.index(int(members[-1]))
            x0 = STRIP_X0 + idx0 * STRIP_PITCH - STRIP_TILE / 2 - 0.04
            x1 = STRIP_X0 + idx1 * STRIP_PITCH + STRIP_TILE / 2 + 0.04
            br = VGroup(
                Line([x0, 0.02, 0], [x1, 0.02, 0], stroke_color=GOLD, stroke_width=1.8),
                Line([x0, 0.02, 0], [x0, 0.10, 0], stroke_color=GOLD, stroke_width=1.8),
                Line([x1, 0.02, 0], [x1, 0.10, 0], stroke_color=GOLD, stroke_width=1.8),
            )
            self._reg(br)
            lbl = caption(f"{members[0]}–{members[-1]}", size=24, color=INK).move_to(
                [(x0 + x1) / 2, -0.20, 0.0])
            self._reg(lbl)
            self.group_brackets.append(br)
            self.group_labels.append(lbl)
            self.l2_helpers.extend([br, lbl])
        idx0 = STRIP_RUN.index(LEFTOVER_TOP[0])
        idx1 = STRIP_RUN.index(LEFTOVER_TOP[-1])
        x0 = STRIP_X0 + idx0 * STRIP_PITCH - STRIP_TILE / 2 - 0.04
        x1 = STRIP_X0 + idx1 * STRIP_PITCH + STRIP_TILE / 2 + 0.04
        self.leftover_bracket = VGroup(
            Line([x0, 0.02, 0], [x1, 0.02, 0], stroke_color=MUTED, stroke_width=1.8),
            Line([x0, 0.02, 0], [x0, 0.10, 0], stroke_color=MUTED, stroke_width=1.8),
            Line([x1, 0.02, 0], [x1, 0.10, 0], stroke_color=MUTED, stroke_width=1.8),
        )
        self.leftover_label = caption(LEFTOVER_LABEL, size=24, color=MUTED).move_to(
            [(x0 + x1) / 2, -0.20, 0.0])
        self._reg(self.leftover_bracket)
        self._reg(self.leftover_label)
        self.l2_helpers.extend([self.leftover_bracket, self.leftover_label])

        self.spacing_cap = caption(SPACING_CAPTION, size=24, color=GOLD).move_to(
            [0.85, 0.90, 0.0])
        self.spacing_check = check_path(center=[2.75, 0.90, 0.0], scale=0.16,
                                        color=GREEN, stroke_width=4.2)
        self._reg(self.spacing_cap)
        self._reg(self.spacing_check)
        self.l2_helpers.extend([self.spacing_cap, self.spacing_check])

    # ------------------------------------------------------------------ 1. open
    def _s_l1(self):
        self._audit("open (n=48 board and ladders)")
        seg = "S13_L1b"
        t_caps = max(self._now() + 0.02, SEG[seg]["start"] + 0.02)
        self._play_at(t_caps,
                      *[FadeIn(c, shift=UP * 0.04) for c in self.run_caps],
                      *[self._bump(self.tokens[m], 1.10) for m in FREE_O + FREE_V],
                      run_time=0.45)
        self._audit("free runs highlighted")
        self._wait_to(SEG["S13_L2a"]["start"] - 0.05)

    # ------------------------------------------------------------- 2. chop coins
    def _s_l2(self):
        seg = "S13_L2a"
        t_lift = self._cue(seg, ["cut"], 0.10)
        moves = []
        for i, m in enumerate(STRIP_RUN):
            tgt = NumberTile(int(m), size=STRIP_TILE, state="exponent").move_to(strip_pos(i))
            moves.append(Transform(self.tokens[m], tgt,
                                   path_arc=0.16 if i % 2 == 0 else -0.16))
        self._play_at(t_lift - 0.02, *moves,
                      FadeOut(self.spacing_cap) if self.spacing_cap in self.mobjects else Wait(0.01),
                      run_time=0.65)
        for m in STRIP_RUN:
            self.layer[m] = "exp"
            self.tokens[m].is_badge = False
        self._audit("O free run lifted for chopping")

        # L2b: from the bottom
        t_bot = self._cue("S13_L2b", ["bottom"], 0.35)
        self._play_at(t_bot - 0.03,
                      FadeIn(self.bottom_arrow), FadeIn(self.bottom_cap),
                      run_time=0.32)

        # L2c: groups of four neighbours
        t_grp = self._cue("S13_L2c", ["groups"], 0.15)
        self._play_at(t_grp - 0.03,
                      *[Create(b) for b in self.group_brackets],
                      *[FadeIn(l, shift=UP * 0.03) for l in self.group_labels],
                      FadeIn(self.leftover_bracket),
                      FadeIn(self.leftover_label),
                      run_time=0.45)

        # L2d: four evenly spaced numbers
        t_even = self._cue("S13_L2d", ["evenly"], 0.25)
        self._play_at(t_even - 0.03,
                      FadeIn(self.spacing_cap, shift=UP * 0.03),
                      run_time=0.34)

        # L2e: so they always balance
        t_bal = self._cue("S13_L2e", ["balance"], 0.55)
        self._play_at(t_bal - 0.03,
                      Create(self.spacing_check),
                      *[self._bump(self.tokens[m], 1.07)
                        for members in COIN_MEMBERS for m in members],
                      run_time=0.34)

        # L2f: We'll call them coins -> each coin becomes a round Coin icon
        self._play_at(SEG["S13_L2f"]["start"] + 0.02,
                      *[FadeOut(o) for o in (
                          self.bottom_arrow, self.bottom_cap,
                          *self.group_brackets, self.leftover_bracket,
                          self.spacing_cap, self.spacing_check)
                        if o in self.mobjects],
                      run_time=0.24)
        t_coin = self._cue("S13_L2f", ["coins"], 0.55)
        circle_anims = []
        token_anims = []
        for i, members in enumerate(COIN_MEMBERS):
            outer = Circle(radius=COIN_R, stroke_color=SILVER, stroke_width=3.0,
                           fill_color="#232323", fill_opacity=0.88)
            outer.move_to(COIN_CENTERS[i])
            inner = Circle(radius=COIN_R - 0.08, stroke_color=SILVER,
                           stroke_width=1.2, stroke_opacity=0.45)
            inner.move_to(COIN_CENTERS[i])
            coin = VGroup(outer, inner)
            self._reg(coin, "backdrop")
            self.coin_circles.append(coin)
            circle_anims.append(FadeIn(coin, scale=0.9))
            for slot, m in enumerate(members):
                tgt = NumberTile(int(m), size=COIN_TOKEN, state="exponent").move_to(
                    coin_slot_pos(i, slot))
                token_anims.append(Transform(
                    self.tokens[m], tgt,
                    path_arc=0.20 if slot % 2 == 0 else -0.20))
        self._play_at(t_coin - 0.08,
                      *circle_anims, *token_anims,
                      *[lbl.animate.move_to([lbl.get_center()[0], -0.48, 0.0])
                        for lbl in (*self.group_labels, self.leftover_label)],
                      run_time=0.62)
        for members in COIN_MEMBERS:
            for m in members:
                self.layer[m] = "exp"
                self.tokens[m].is_badge = True
        self._audit("coins formed")
        self._wait_to(SEG["S13_L3a"]["start"] - 0.04)

    # -------------------------------------------- 3. n=11 inset, generic orders
    def _s_l3(self):
        # helpers for n = 11 inset (built now, faded in at L3a)
        self.n11_title = caption("n = 11", size=28, color=GOLD, weight="BOLD").move_to(
            [N11_X, -0.48, 0.0])
        self.n11_order = caption(N11_ORDER_TEXT, size=20, color=INK).move_to(
            [N11_X, -0.78, 0.0])
        self.n11_meter_box = RoundedRectangle(
            width=1.15, height=0.78, corner_radius=0.14,
            stroke_color=GOLD, stroke_width=2.0,
            fill_color="#2A2118", fill_opacity=0.85).move_to([1.65, -2.65, 0.0])
        self.n11_meter_lab = caption("torque", size=20, color=MUTED).move_to(
            [1.65, -2.49, 0.0])
        self.n11_meter_val = MathTex("0", font_size=44, color=GOLD).move_to(
            [1.65, -2.76, 0.0])
        self.n11_check = check_path(center=[2.40, -2.65, 0.0], scale=0.14,
                                    color=GREEN, stroke_width=4.0)
        self.n11_helpers = [self.n11_title, self.n11_order, self.n11_meter_box,
                            self.n11_meter_lab, self.n11_meter_val, self.n11_check]
        for o in self.n11_helpers:
            self._reg(o, "backdrop" if o is self.n11_meter_box else "annot")

        # generic O-coin helpers
        self.gen_frames = []
        for level in range(4):
            fr = RoundedRectangle(
                width=GEN_FRAME, height=GEN_FRAME, corner_radius=0.10,
                stroke_color=DIM, stroke_width=1.8, fill_opacity=0.0).move_to(
                gen_pos(level))
            self._reg(fr, "backdrop")
            self.gen_frames.append(fr)
        self.gen_cap = caption("generic O-coin", size=24, color=INK, weight="BOLD").move_to(
            [GEN_X, -0.78, 0.0])
        self.gen_meter_box = RoundedRectangle(
            width=1.35, height=0.82, corner_radius=0.14,
            stroke_color=GOLD, stroke_width=2.0,
            fill_color="#2A2118", fill_opacity=0.85).move_to([4.65, -1.85, 0.0])
        self.gen_meter_lab = caption("torque", size=20, color=MUTED).move_to(
            [4.65, -1.66, 0.0])
        self.gen_tracker = ValueTracker(0)
        self.gen_meter_val = DecimalNumber(0, num_decimal_places=0, font_size=44,
                                           color=GOLD).move_to([4.65, -1.95, 0.0])
        self.gen_meter_val.add_updater(
            lambda m: m.set_value(int(round(self.gen_tracker.get_value()))))
        self._reg(self.gen_cap)
        self._reg(self.gen_meter_box, "backdrop")
        self._reg(self.gen_meter_lab)
        self._reg(self.gen_meter_val)
        self.generic_helpers = [self.gen_cap, self.gen_meter_box,
                                self.gen_meter_lab, self.gen_meter_val, *self.gen_frames]

        # L3a: dim the n = 48 board except the borrowed tokens; build inset
        keep = set(N11_CELLS) | {int(m["exp"]) for m in N11_MEMBERS}
        t3a = SEG["S13_L3a"]["start"]
        dim_anims = []
        for m in range(1, N_NUM + 1):
            if m in keep:
                dim_anims.append(self.tokens[m].animate.set_opacity(1.0))
            else:
                dim_anims.append(self.tokens[m].animate.set_opacity(0.16))
        dim_anims += [FadeOut(c) for c in self.coin_circles]
        dim_anims += [FadeOut(o) for o in self.l2_helpers if o in self.mobjects]
        self._play_at(t3a - 0.02, *dim_anims, run_time=0.30)

        # borrow n = 48 tokens: 2,4,8,16 -> cells; 17,15,21,19 -> badges
        cell_anims = []
        for cell in N11_CELLS:
            tgt = NumberTile(cell, size=N11_TILE, state="base").move_to(
                n11_cell_pos(cell))
            cell_anims.append(Transform(self.tokens[cell], tgt, path_arc=0.12))
        badge_anims = []
        for i, cell in enumerate(N11_CELLS):
            mem = N11_MEMBERS[i]
            exp, side = int(mem["exp"]), str(mem["side"])
            tgt = CrumbDisc(str(exp), side, N11_BADGE_SIZE).move_to(
                n11_badge_pos(cell))
            badge_anims.append(Transform(self.tokens[exp], tgt,
                                         path_arc=0.18 if i % 2 == 0 else -0.18))
        t_inset = max(self._now() + 0.02, self._cue("S13_L3a", ["coin"], 0.08))
        self._play_at(t_inset, *cell_anims, *badge_anims,
                      *[FadeIn(o, shift=UP * 0.03)
                        for o in (self.n11_title, self.n11_order,
                                  self.n11_meter_box, self.n11_meter_lab,
                                  self.n11_meter_val)],
                      run_time=0.68)
        for cell in N11_CELLS:
            self.layer[cell] = "base"
            self.tokens[cell].is_badge = False
        for i, cell in enumerate(N11_CELLS):
            exp = int(N11_MEMBERS[i]["exp"])
            self.layer[exp] = "exp"
            self.tokens[exp].is_badge = True
            self.ledger.move(exp, f"badge:{cell}")
        self._audit("n=11 coin inset")

        # L3a end: torque zero -> tick on the n = 11 meter
        t_zero = self._cue("S13_L3a", ["zero"], 0.88)
        self._play_at(t_zero - 0.04, Create(self.n11_check),
                      self._bump(self.n11_meter_val, 1.12),
                      run_time=0.30)

        # L3b: pulse the four coin numbers as they are named
        for tok, idx in (("15", 1), ("17", 0), ("19", 3), ("21", 2)):
            t_n = self._cue("S13_L3b", [tok], 0.2 + 0.2 * idx)
            self._play_at(min(t_n - 0.04, SEG["S13_L3b"]["end"] - 0.25),
                          self._bump(self.tokens[int(tok)], 1.10),
                          run_time=0.26)

        # L3c: generic O-coin panel appears in its torque-0 order
        self._wait_to(SEG["S13_L3c"]["start"] - 0.05)
        o0 = CYCLE[0]
        self.generic_tokens = []
        for k in range(4):
            piece = CoinPiece(ORDERS["symbols"][k], o0["sides"][k], GEN_TILE).move_to(
                gen_pos(o0["levels"][k]))
            self.generic_tokens.append(piece)
        self._play_at(SEG["S13_L3c"]["start"] + 0.10,
                      *[FadeIn(fr) for fr in self.gen_frames],
                      FadeIn(self.gen_cap, shift=UP * 0.03),
                      *[FadeIn(p, scale=0.9) for p in self.generic_tokens],
                      FadeIn(self.gen_meter_box),
                      FadeIn(self.gen_meter_lab), FadeIn(self.gen_meter_val),
                      run_time=0.45)

        # L3d: cycle orders 6, 8, 10, -6, -8, -10 (0.44 s each)
        t_cycle = max(self._now() + 0.02, self._cue("S13_L3d", ["torque"], 0.12))
        for idx, order in enumerate(CYCLE[1:]):
            when = t_cycle + idx * 0.44
            anims = []
            for k in range(4):
                tgt = CoinPiece(ORDERS["symbols"][k], order["sides"][k], GEN_TILE).move_to(
                    gen_pos(order["levels"][k]))
                anims.append(Transform(self.generic_tokens[k], tgt,
                                       path_arc=0.16 if (idx + k) % 2 == 0 else -0.16))
            self._play_at(when, *anims,
                          self.gen_tracker.animate.set_value(order["torque"]),
                          run_time=0.40)
        self._audit("generic coin orders cycled")

        # L3e: restore n = 48 board, return borrowed tokens
        t3e = SEG["S13_L3e"]["start"]
        self._play_at(t3e - 0.02,
                      *[FadeOut(o) for o in self.n11_helpers + self.generic_helpers
                        + self.generic_tokens if o in self.mobjects],
                      run_time=0.30)
        restore_anims = []
        for cell in N11_CELLS:
            tgt = NumberTile(cell, size=BOARD_TILE, state="base").move_to(
                board_pos(cell))
            restore_anims.append(Transform(self.tokens[cell], tgt, path_arc=-0.10))
        for i, cell in enumerate(N11_CELLS):
            exp = int(N11_MEMBERS[i]["exp"])
            tgt = NumberTile(exp, size=BOARD_TILE, state="base").move_to(
                board_pos(exp))
            restore_anims.append(Transform(self.tokens[exp], tgt,
                                           path_arc=-0.14 if i % 2 == 0 else 0.14))
        for m in range(1, N_NUM + 1):
            if m in keep:
                continue
            restore_anims.append(
                self.tokens[m].animate.set_opacity(self.default_opacity[m]))
        restore_anims += [FadeIn(c) for c in self.coin_circles]
        self._play_at(max(self._now() + 0.02, t3e + 0.02),
                      *restore_anims, run_time=0.42)
        for cell in N11_CELLS:
            self.layer[cell] = "base"
            self.tokens[cell].is_badge = False
        for i, cell in enumerate(N11_CELLS):
            exp = int(N11_MEMBERS[i]["exp"])
            self.layer[exp] = "base"
            self.tokens[exp].is_badge = False
            self.ledger.move(exp, "board")
        for m in keep:
            self.tokens[m].set_opacity(self.default_opacity[m])

        # build the bank icon (revealed as the coins are pocketed)
        self.bank_box = RoundedRectangle(
            width=BANK_W, height=BANK_H, corner_radius=0.16,
            stroke_color=GOLD, stroke_width=2.4,
            fill_color="#2A2118", fill_opacity=0.90).move_to(BANK_C)
        self.bank_label = caption("bank", size=24, color=GOLD, weight="BOLD").move_to(
            [BANK_C[0], BANK_C[1] + 0.63, 0.0])
        self.bank_slots = []
        for x in BANK_SLOT_X:
            slot = Circle(radius=BANK_SLOT_R, stroke_color=SILVER, stroke_width=1.8,
                          fill_color="#1F1F1F", fill_opacity=0.85).move_to(
                [x, BANK_C[1], 0.0])
            self.bank_slots.append(slot)
        self._reg(self.bank_box, "backdrop")
        for slot in self.bank_slots:
            self._reg(slot, "backdrop")
        self._reg(self.bank_label)
        self.bank_helpers = [self.bank_box, self.bank_label, *self.bank_slots]

        # pocket the three coins into the bank at "pocket"
        t_pocket = self._cue("S13_L3e", ["pocket"], 0.55)
        pocket_anims = [FadeIn(self.bank_box, scale=0.92),
                        FadeIn(self.bank_label),
                        *[FadeIn(s, scale=0.8) for s in self.bank_slots],
                        *[FadeOut(c) for c in self.coin_circles]]
        for i, members in enumerate(COIN_MEMBERS):
            slot_center = np.array([BANK_SLOT_X[i], BANK_C[1], 0.0])
            for k, m in enumerate(members):
                dx, dy = BANK_TOKEN_OFF[k]
                tgt = NumberTile(int(m), size=BANK_TOKEN, state="exponent").move_to(
                    slot_center + np.array([dx, dy, 0.0]))
                pocket_anims.append(Transform(self.tokens[m], tgt,
                                               path_arc=0.18 if k % 2 == 0 else -0.18))
        self._play_at(t_pocket - 0.04, *pocket_anims, run_time=0.55)
        for members in COIN_MEMBERS:
            for m in members:
                self.layer[m] = "exp"
                self.tokens[m].is_badge = True
                self.ledger.move(m, "ladder:bank")
        self._audit("coins pocketed in bank")

        # L3f: we'll spend it at the end
        t_end = self._cue("S13_L3f", ["spend"], 0.30)
        self._play_at(t_end - 0.04,
                      self._bump(self.bank_box, 1.06),
                      self._bump(self.bank_label, 1.10),
                      *[self._bump(self.tokens[m], 1.10)
                        for members in COIN_MEMBERS for m in members],
                      run_time=0.34)
        self._wait_to(SEG["S13_L4a"]["start"] - 0.05)

    # ------------------------------------------- 4. dominoes, quad, V crumbs
    def _s_l4(self):
        # L4a: pulse the stragglers ("Each stretch leaves at most three numbers.")
        t_leaves = self._cue("S13_L4a", ["leaves"], 0.45)
        leftovers = [55, 57, 93, 95, 58, 90, 94]
        self._play_at(t_leaves - 0.04,
                      *[self._bump(self.tokens[m], 1.12) for m in leftovers],
                      run_time=0.38)

        # L4b: pair up neighbours into dominoes
        t_pair = SEG["S13_L4b"]["start"] + 0.02
        pair_targets = {
            55: np.array([PAIR_A_X[0], DOM_Y, 0.0]),
            57: np.array([PAIR_A_X[1], DOM_Y, 0.0]),
            93: np.array([PAIR_B_X[0], DOM_Y, 0.0]),
            95: np.array([PAIR_B_X[1], DOM_Y, 0.0]),
        }
        pair_anims = []
        for m, pos in pair_targets.items():
            tgt = NumberTile(m, size=DOM_TILE, state="exponent").move_to(pos)
            pair_anims.append(Transform(self.tokens[m], tgt,
                                        path_arc=0.14 if m % 4 == 3 else -0.14))
        self._play_at(t_pair, *pair_anims, run_time=0.52)
        for m in pair_targets:
            self.layer[m] = "exp"
            self.tokens[m].is_badge = False

        # brackets and "gap 2" labels under both dominoes
        self.pair_helpers = []
        for xs, gap in ((PAIR_A_X, GAP_O), (PAIR_B_X, GAP_O)):
            x0 = xs[0] - DOM_TILE / 2 - 0.04
            x1 = xs[1] + DOM_TILE / 2 + 0.04
            br = VGroup(
                Line([x0, -0.82, 0], [x1, -0.82, 0], stroke_color=GOLD, stroke_width=1.8),
                Line([x0, -0.82, 0], [x0, -0.90, 0], stroke_color=GOLD, stroke_width=1.8),
                Line([x1, -0.82, 0], [x1, -0.90, 0], stroke_color=GOLD, stroke_width=1.8),
            )
            lbl = caption(f"gap {gap}", size=22, color=GOLD).move_to(
                [(x0 + x1) / 2, -1.08, 0.0])
            self._reg(br)
            self._reg(lbl)
            self.pair_helpers.extend([br, lbl])
        self._play_at(max(self._now() + 0.02, t_pair + 0.42),
                      *[Create(self.pair_helpers[i]) for i in (0, 2)],
                      *[FadeIn(self.pair_helpers[i]) for i in (1, 3)],
                      run_time=0.30)
        self._audit("dominoes paired")

        # L4c: equal gaps -> equation; then join into the tile of four
        self.quad_eq = MathTex(QUAD_EQ_TEX, font_size=40, color=INK).move_to(
            [-0.20, 0.16, 0.0])
        self._reg(self.quad_eq)
        t_eq = self._cue("S13_L4c", ["equal"], 0.28)
        self._play_at(t_eq - 0.04, FadeIn(self.quad_eq, shift=UP * 0.03),
                      run_time=0.34)

        t_join = self._cue("S13_L4c", ["four"], 0.82)
        quad_anims = []
        for i, mem in enumerate(QUAD_MEMBERS):
            exp, side = int(mem["exp"]), str(mem["side"])
            tgt = ExpBadge(str(exp), side, QUAD_TILE).move_to(
                [QUAD_X, QUAD_Y[i], 0.0])
            quad_anims.append(Transform(self.tokens[exp], tgt,
                                        path_arc=0.18 if i % 2 == 0 else -0.18))
        self._play_at(t_join - 0.04,
                      *quad_anims,
                      *[FadeOut(o) for o in self.pair_helpers if o in self.mobjects],
                      run_time=0.58)
        for mem in QUAD_MEMBERS:
            exp = int(mem["exp"])
            self.layer[exp] = "exp"
            self.tokens[exp].is_badge = True
        self.quad_cap = caption("tile of four", size=24, color=SLATE, weight="BOLD").move_to(
            [QUAD_X, -2.92, 0.0])
        self._reg(self.quad_cap)
        self._play_at(max(self._now() + 0.02, t_join + 0.50),
                      FadeIn(self.quad_cap, shift=UP * 0.03),
                      run_time=0.25)
        self._audit("domino quad formed")

        # L4d: V stragglers: 58 alone; {90,94} domino cracks into two crumbs
        t_v = SEG["S13_L4d"]["start"] + 0.02
        v_moves = []
        for m, x in ((58, V58_X), (90, V90_X), (94, V94_X)):
            tgt = NumberTile(m, size=V_TILE, state="exponent").move_to(
                [x, V_WORK_Y, 0.0])
            v_moves.append(Transform(self.tokens[m], tgt,
                                     path_arc=0.15 if m == 58 else -0.12))
        self._play_at(t_v, *v_moves, FadeOut(self.quad_eq),
                      run_time=0.45)
        for m in (58, 90, 94):
            self.layer[m] = "exp"
            self.tokens[m].is_badge = False

        # bracket on the lone V domino {90,94} and "alone" under 58
        x0 = V90_X - V_TILE / 2 - 0.04
        x1 = V94_X + V_TILE / 2 + 0.04
        self.v_bracket = VGroup(
            Line([x0, -1.62, 0], [x1, -1.62, 0], stroke_color=GOLD, stroke_width=1.8),
            Line([x0, -1.62, 0], [x0, -1.70, 0], stroke_color=GOLD, stroke_width=1.8),
            Line([x1, -1.62, 0], [x1, -1.70, 0], stroke_color=GOLD, stroke_width=1.8),
        )
        self.v_gap = caption(f"gap {GAP_V}", size=22, color=GOLD).move_to(
            [(x0 + x1) / 2, -1.88, 0.0])
        self.v_alone = caption("alone", size=22, color=MUTED).move_to(
            [V58_X, -1.62, 0.0])
        for o in (self.v_bracket, self.v_gap, self.v_alone):
            self._reg(o)
        self._play_at(max(self._now() + 0.02, t_v + 0.40),
                      Create(self.v_bracket), FadeIn(self.v_gap),
                      FadeIn(self.v_alone),
                      run_time=0.26)

        t_crack = max(self._now() + 0.02, t_v + 0.72)
        crack_anims = []
        for m in (58, 90, 94):
            tgt = CrumbDisc(str(m), CRUMB_SIDE[m], 0.50).move_to(
                self.tokens[m].get_center())
            crack_anims.append(Transform(self.tokens[m], tgt,
                                         path_arc=0.16 if m == 58 else -0.16))
        self._play_at(t_crack, *crack_anims,
                      FadeOut(self.v_bracket), FadeOut(self.v_gap),
                      FadeOut(self.v_alone),
                      run_time=0.46)
        for m in (58, 90, 94):
            self.layer[m] = "exp"
            self.tokens[m].is_badge = True
        self._audit("V stragglers become crumbs")
        self._wait_to(SEG["S13_L5a"]["start"] - 0.05)

    # --------------------------------------------------------- 5. tray fills
    def _s_l5(self):
        # L5a: raise the tray (cells 1..64 are column-1 base tokens)
        t_tray = SEG["S13_L5a"]["start"] + 0.38
        tray_anims = []
        for cell in TRAY_CELLS:
            tgt = NumberTile(cell, size=TRAY_TILE, state="base").move_to(
                tray_pos(cell))
            tray_anims.append(Transform(self.tokens[cell], tgt,
                                        path_arc=0.10 if cell in (1, 2) else -0.10))
        self.tray_frame = RoundedRectangle(
            width=1.30, height=4.25, corner_radius=0.12,
            stroke_color=MUTED, stroke_width=1.8, fill_opacity=0.0).move_to(
            [-1.42, -1.46, 0.0])
        self.tray_frame.set_stroke(opacity=0.38)
        self.tray_title = caption("tray · cells 1–64", size=26, color=INK).move_to(
            [TRAY_X, 0.98, 0.0])
        self._reg(self.tray_frame, "backdrop")
        self._reg(self.tray_title)
        self.tray_helpers = [self.tray_frame, self.tray_title]
        self._play_at(t_tray, *tray_anims,
                      FadeIn(self.tray_frame), FadeIn(self.tray_title),
                      run_time=0.55)
        for cell in TRAY_CELLS:
            self.layer[cell] = "base"
            self.tokens[cell].is_badge = False

        # L5b: the three crumbs named: 94, 90, 58
        crumb_by_exp = {int(c["exp"]): c for c in CRUMBS}
        for exp, tok in ((94, "94"), (90, "90"), (58, "58")):
            t_name = self._cue("S13_L5b", [tok], 0.35)
            self._play_at(min(t_name - 0.04, SEG["S13_L5b"]["end"] - 0.22),
                          self._bump(self.tokens[exp], 1.12),
                          run_time=0.28)

        # L5c: crumbs go into the tray bottom up (cells 1, 2, 4; L, R, L)
        crumbs_sorted = sorted(CRUMBS, key=lambda c: c["level"])
        moves_at = [self._cue("S13_L5c", ["tray"], 0.20) + 0.02,
                    self._cue("S13_L5c", ["bottom"], 0.38) + 0.02,
                    self._cue("S13_L5c", ["alternating"], 0.62) + 0.02]
        for c, when in zip(crumbs_sorted, moves_at):
            exp, side, cell = int(c["exp"]), str(c["side"]), int(c["cell"])
            tgt = CrumbDisc(str(exp), side, TRAY_BADGE_SIZE).move_to(
                tray_badge_pos(cell))
            self._play_at(when, Transform(self.tokens[exp], tgt, path_arc=0.20),
                          run_time=0.46)
            self.layer[exp] = "exp"
            self.tokens[exp].is_badge = True
            self.ledger.move(exp, f"badge:{cell}")
        self._audit("crumbs on cells 1,2,4")

        # L5d: the four cells above them take the tile of four
        t_quad = max(self._now() + 0.02, self._cue("S13_L5d", ["cells"], 0.40))
        quad_anims = []
        for i, mem in enumerate(QUAD_MEMBERS):
            exp, side = int(mem["exp"]), str(mem["side"])
            cell = QUAD_CELLS[i]
            tgt = ExpBadge(str(exp), side, TRAY_BADGE_SIZE).move_to(
                tray_badge_pos(cell))
            quad_anims.append(Transform(self.tokens[exp], tgt,
                                        path_arc=0.18 if i % 2 == 0 else -0.18))
        self._play_at(t_quad, *quad_anims,
                      FadeOut(self.quad_cap) if self.quad_cap in self.mobjects else Wait(0.01),
                      run_time=0.62)
        for mem, cell in zip(QUAD_MEMBERS, QUAD_CELLS):
            exp = int(mem["exp"])
            self.layer[exp] = "exp"
            self.tokens[exp].is_badge = True
            self.ledger.move(exp, f"badge:{cell}")
        self._audit("tray filled")

        t_tile = self._cue("S13_L5d", ["tile"], 0.68)
        self._play_at(min(t_tile - 0.04, SEG["S13_L5d"]["end"] - 0.25),
                      *[self._bump(self.tokens[int(m["exp"])], 1.10)
                        for m in QUAD_MEMBERS],
                      run_time=0.30)

        # L5e: captions for large n: crumbs <= 10
        t_forlarge = SEG["S13_L5e"]["start"] + 0.10
        self.cap_large = caption("for large n", size=24, color=MUTED).move_to(
            [2.65, 0.62, 0.0])
        self.cap_crumbs = caption(CAPTION_CRUMBS, size=40, color=GOLD,
                                  weight="BOLD").move_to([2.65, 0.28, 0.0])
        self.cap_check = check_path(center=[4.55, 0.28, 0.0], scale=0.18,
                                    color=GREEN, stroke_width=4.6)
        self._reg(self.cap_large)
        self._reg(self.cap_crumbs)
        self._reg(self.cap_check)
        self.crumb_caption_helpers = [self.cap_large, self.cap_crumbs, self.cap_check]
        self._play_at(t_forlarge, FadeIn(self.cap_large, shift=UP * 0.03),
                      run_time=0.30)
        t_ten = self._cue("S13_L5e", ["10"], 0.66)
        self._play_at(t_ten - 0.04,
                      FadeIn(self.cap_crumbs, scale=0.9),
                      Create(self.cap_check),
                      run_time=0.36)

        # L5f: while the tray grows with n
        t_grows = self._cue("S13_L5f", ["grows"], 0.30)
        self.cap_tray = caption("tray grows with n", size=26, color=INK).move_to(
            [2.65, -0.25, 0.0])
        self._reg(self.cap_tray)
        self.crumb_caption_helpers.append(self.cap_tray)
        self._play_at(t_grows - 0.04,
                      FadeIn(self.cap_tray, shift=UP * 0.03),
                      self._bump(self.tray_frame, 1.03),
                      self._bump(self.tray_title, 1.06),
                      run_time=0.38)

        self._audit("final tableau")
        # hold, then gentle fade to black
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.75))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
