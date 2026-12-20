#!/usr/bin/env python3
"""S07 preview: "Tiles can slide and flip" (revised 22-scene script).

Continues from the lever picture of S06: column 3 of the n = 11 solution holds
exponents 7 (L), 18 (R), 11 (L) at levels 0, 1, 2; their signed sum is
7 - 18 + 11 = 0 and the torque is +4.  Following the revised S07 row of
research/beautiful/EXPLAINER_SCRIPT.md:

  1. the three exponents become one coloured Tile (rounded green frame)
     labelled "7, 18, 11" with signed sum "+7 - 18 + 11 = 0";
  2. the tile slides up one level on a taller ghost column ("illustration":
     column 3 at n = 11 has only three cells); every weight's arm (its level)
     grows by 1 and the torque meter stays at +4; it slides once more during
     the scripted 3 s pause and still reads +4;
  3. the tile flips like a card (blue <-> red): the signed sum is still 0 and
     the torque changes sign, +4 -> -4;
  4. a side panel "FIXED / CHANGES" lists slide / flip / re-order against
     column sum and torque;
  5. three boxes "1 CUT", "2 STACK", "3 BALANCE" close the scene.

All numbers are loaded from data/s07_data.json (exact integer arithmetic
derived from research/beautiful/explainer/data_n11.json, exp/example-coins @
a12a6ee).  Every number 1..22 is one physical token tracked by the shared
video/tile_invariants.TileLedger: no tile or badge is ever duplicated, and the
three exponents of column 3 physically move from badges into the tile.

Paint order is explicit (never creation order): backdrops/glows < base tiles <
tile frame < exponent chips < annotations < illustration badge / readouts.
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
    SILVER, SLATE, TWOS, NumberTile, FactorChip, ExpBadge, TorqueMeter,
    check_path, caption, side_label,
)
from tile_invariants import TileConservationError, TileLedger, check_tile_conservation  # noqa: E402

TIMING_PATH = Path(os.environ.get("S07_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s07/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA = json.loads((HERE / "data/s07_data.json").read_text())
N11_LEAN = ROOT / "research/beautiful/explainer/data_n11.json"
if not N11_LEAN.exists():
    raise SystemExit(f"missing verified n = 11 data: {N11_LEAN}")
LEAN = json.loads(N11_LEAN.read_text())
if int(DATA["n"]) != 11 or int(DATA["N"]) != 22:
    raise SystemExit("S07 expects the n = 11 board")

TILE_SPEC = DATA["tile"]
TILE_ROWS = TILE_SPEC["cells"]
if [int(r["exp"]) for r in TILE_ROWS] != [7, 18, 11]:
    raise SystemExit(f"unexpected tile exponents: {[r['exp'] for r in TILE_ROWS]}")
if [str(r["side"]) for r in TILE_ROWS] != ["L", "R", "L"]:
    raise SystemExit("unexpected tile sides")
if [int(r["level"]) for r in TILE_ROWS] != [0, 1, 2]:
    raise SystemExit("unexpected tile levels")
SIGN = {"L": 1, "R": -1}


def _ssum(rows, flipped=False):
    total = 0
    for r in rows:
        s = SIGN[r["side"]] * (-1 if flipped else 1)
        total += s * int(r["exp"])
    return total


def _torque(rows, shift, flipped=False):
    total = 0
    for r in rows:
        s = SIGN[r["side"]] * (-1 if flipped else 1)
        total += (int(r["level"]) + shift) * s * int(r["exp"])
    return total


TORQUE0 = int(TILE_SPEC["torque"])
SLIDES = int(TILE_SPEC["slides_shown"])
if _ssum(TILE_ROWS) != 0 or _ssum(TILE_ROWS) != int(TILE_SPEC["signed_sum"]):
    raise SystemExit("signed sum check failed")
if _torque(TILE_ROWS, 0) != TORQUE0 or TORQUE0 != 4:
    raise SystemExit("torque check failed")
for _s in range(SLIDES + 1):
    if _torque(TILE_ROWS, _s) != int(TILE_SPEC["slide_torques"][str(_s)]):
        raise SystemExit(f"slide torque check failed at shift {_s}")
    if _torque(TILE_ROWS, _s) != TORQUE0:
        raise SystemExit("a balanced tile changed torque on a slide")
if _ssum(TILE_ROWS, flipped=True) != int(TILE_SPEC["flip_signed_sum"]) or _ssum(TILE_ROWS, flipped=True) != 0:
    raise SystemExit("flipped signed sum is not 0")
FLIP_TORQUE_SLIDE = _torque(TILE_ROWS, SLIDES, flipped=True)
if FLIP_TORQUE_SLIDE != int(TILE_SPEC["flip_torque"]) or FLIP_TORQUE_SLIDE != -TORQUE0:
    raise SystemExit("flip torque check failed")
LEFT_EXPS = [int(r["exp"]) for r in TILE_ROWS if r["side"] == "L"]
RIGHT_EXPS = [int(r["exp"]) for r in TILE_ROWS if r["side"] == "R"]
LEFT_GAIN = sum(LEFT_EXPS)
RIGHT_GAIN = sum(RIGHT_EXPS)
if LEFT_GAIN != RIGHT_GAIN or LEFT_GAIN - RIGHT_GAIN != _ssum(TILE_ROWS):
    raise SystemExit("gain check failed")
if sorted(DATA["bases"] + DATA["exponents"]) != list(range(1, 23)):
    raise SystemExit("n = 11 board is not a permutation of 1..22")
if sorted(int(c["exp"]) for c in LEAN["columns"]["3"]["cells"]) != sorted(int(r["exp"]) for r in TILE_ROWS):
    raise SystemExit("tile exponents disagree with verified data_n11.json")

GHOST_HEIGHT = int(TILE_SPEC["ghost_height"])
GHOST_CELLS = [int(c) for c in TILE_SPEC["ghost_cells"]]
if GHOST_HEIGHT != 6 or int(TILE_ROWS[-1]["level"]) + SLIDES >= GHOST_HEIGHT:
    raise SystemExit("ghost column too short for the two slides")

COL_DATA = DATA["columns"]  # "1", "3", "5"
COL_KEYS = ["1", "3", "5"]

# ---- geometry ----------------------------------------------------------------
TILE = 0.60
DY = 0.66
BASE_Y0 = -1.55
COL1_X, COL5_X, GHOST_X = -6.55, -5.55, -4.35
BADGE_S = 0.40
BADGE_DX, BADGE_DY = 0.29, 0.21
CHIP_S = 0.56
CHIP_X = -3.45
ARM_X = -2.62
FRAME_W = CHIP_S + 0.28
FRAME_H = 2 * DY + CHIP_S + 0.28
DIAL_C = np.array([0.45, 1.35, 0.0])
DIAL_R = 0.82
PANEL_C = np.array([4.65, 0.35, 0.0])
PANEL_W, PANEL_H = 4.45, 4.35

Z_BACK = -4.0
Z_HL = -3.4
Z_BASE = -1.0
Z_FRAME = 0.2
Z_EXP = 0.8
Z_ANNOT = 1.2
Z_FRONT = 1.8


def level_y(j: int) -> float:
    return BASE_Y0 + j * DY


def col_pos(x: float, j: int) -> np.ndarray:
    return np.array([x, level_y(j), 0.0])


def side_color(side: str) -> str:
    return BLUE if side == "L" else RED


def other_side(side: str) -> str:
    return "R" if side == "L" else "L"


class S07Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.zmap = {}
        self.tokens = {}
        self.role = {}
        self.side = {}
        self.ctx_tokens = []
        self.ctx_labels = []
        self.shift = 0
        self.flipped = False
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._build_board()
        self._s_l1()
        self._s_l2()
        self._s_l3()
        self._s_l4()
        self._s_l5()

        drift = self.clock - TOTAL
        print(f"[S07] timing check: scene {self.clock:.3f}s, timeline {TOTAL:.3f}s, drift {drift:+.3f}s")
        if abs(drift) > 0.15:
            print(f"[S07] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/timing_check.json").write_text(json.dumps({
            "scene": self.clock,
            "timeline": TOTAL,
            "drift": round(drift, 4),
            "ok": abs(drift) <= 0.10,
        }, indent=2) + "\n")
        self._write_audit()
        print(f"[S07] tile conservation checks passed: {len(self.audit_log)}")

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
            print(f"[S07] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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

    def _reg(self, obj, z: float = Z_ANNOT):
        """Explicit paint order: set and remember the z-index of obj."""
        obj.set_z_index(z, family=True)
        self.zmap[id(obj)] = (obj, z)
        return obj

    def _show(self, *objs, z: float = Z_ANNOT):
        for o in objs:
            self._reg(o, z)
        self.add(*objs)
        return objs[0] if len(objs) == 1 else objs

    def _enforce_paint_order(self):
        for obj, z in list(self.zmap.values()):
            try:
                obj.set_z_index(z, family=True)
            except Exception:
                pass
        for num, mob in self.tokens.items():
            mob.set_z_index(Z_BASE if self.role.get(num) == "base" else Z_EXP, family=True)

    def _tile(self, m: int, state: str, size: float, pos) -> NumberTile:
        t = NumberTile(m, size=size, state=state)
        t.token_num = int(m)
        t.is_badge = False
        t.move_to(pos)
        self.tokens[int(m)] = t
        self.role[int(m)] = "base" if state == "base" else "exp"
        return t

    def _badge(self, label: int, side: str, size: float, pos) -> ExpBadge:
        b = ExpBadge(str(label), side, size)
        b.token_num = int(label)
        b.is_badge = True
        b.move_to(pos)
        self.tokens[int(label)] = b
        self.role[int(label)] = "exp"
        self.side[int(label)] = side
        return b

    def _set_side(self, number: int, side: str) -> None:
        b = self.tokens[number]
        b.box.set_stroke(side_color(side), width=3.0)
        b.box.set_fill("#14303A" if side == "L" else "#3A1B17", opacity=1.0)
        b.side = side
        self.side[number] = side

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
        exp = list(range(1, 23))
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": 22, "ok": True})
        print(f"[S07] tile OK ({tag}): 22 unique tokens | {self.ledger.summary()}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S07",
            "n11": {"bases": DATA["bases"], "exponents": DATA["exponents"]},
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": sorted(n for n, r in self.role.items() if r == "base"),
                "exp": sorted(n for n, r in self.role.items() if r == "exp"),
            },
            "tile": {
                "exps": [int(r["exp"]) for r in TILE_ROWS],
                "sides_initial": [str(r["side"]) for r in TILE_ROWS],
                "sides_final": [self.side[int(r["exp"])] for r in TILE_ROWS],
                "signed_sum": int(TILE_SPEC["signed_sum"]),
                "flip_signed_sum": int(TILE_SPEC["flip_signed_sum"]),
                "torque": TORQUE0,
                "slide_torques": TILE_SPEC["slide_torques"],
                "flip_torque": int(TILE_SPEC["flip_torque"]),
                "slides_shown": self.shift,
                "flipped": self.flipped,
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("07  ·  TILES CAN SLIDE AND FLIP", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self.n11_label = MathTex("n", "=", "11", font_size=44)
        self.n11_label[0].set_color(BLUE)
        self.n11_label[1].set_color(MUTED)
        self.n11_label[2].set_color(GOLD)
        self.n11_label.move_to([5.70, 3.62, 0])
        self._show(self.chapter, self.n11_label, z=Z_ANNOT)

    # -------------------------------------------------------------- board state
    def _build_board(self):
        col_x = {"1": COL1_X, "5": COL5_X, "3": GHOST_X}
        self.col_x = col_x
        self.badge_cell = {}
        for k in COL_KEYS:
            for row in COL_DATA[k]["cells"]:
                cell = int(row["cell"])
                level = int(row["level"])
                exp = int(row["exp"])
                side = str(row["side"])
                base = self._tile(cell, "base", TILE, col_pos(col_x[k], level))
                self._show(base, z=Z_BASE)
                badge = self._badge(exp, side, BADGE_S,
                                    col_pos(col_x[k], level) + np.array([BADGE_DX, BADGE_DY, 0]))
                self._show(badge, z=Z_EXP)
                self.badge_cell[exp] = cell
                if k != "3":
                    self.ctx_tokens.extend([base, badge])
        for k in COL_KEYS:
            if k == "3":
                lab = caption("column 3", size=22, color=MUTED).move_to(
                    [col_x[k], BASE_Y0 - 0.62, 0])
            else:
                lab = MathTex(str(int(k)), font_size=26, color=INK).move_to(
                    [col_x[k], BASE_Y0 - 0.62, 0])
            self._show(lab, z=Z_ANNOT)
            if k != "3":
                self.ctx_labels.append(lab)

        # Pivot marker at level 0 of the ghost column (arm lengths are levels).
        self.pivot_dot = Circle(radius=0.055, stroke_color=GOLD, stroke_width=2.0,
                                fill_color=GOLD, fill_opacity=0.85).move_to(
            [GHOST_X - 0.47, BASE_Y0, 0])
        self._show(self.pivot_dot, z=Z_ANNOT)

        # Torque meter and readout (continues S06: column 3 torque +4).
        self.meter = TorqueMeter(vmax=5.0, radius=DIAL_R).shift(DIAL_C)
        self._show(self.meter, z=Z_ANNOT)
        self.tv_torque = ValueTracker(float(TORQUE0))
        self.meter.add_updater(lambda _m: _m.set_value(self.tv_torque.get_value()))
        self.meter.set_value(float(TORQUE0))
        self.readout = DecimalNumber(
            float(TORQUE0), num_decimal_places=0, include_sign=True,
            font_size=54, color=GOLD,
        ).move_to([DIAL_C[0], 0.98, 0])
        self.readout.add_updater(lambda m: m.set_value(self.tv_torque.get_value()))
        self.torque_cap = caption("torque", size=26, color=MUTED, weight="BOLD").move_to(
            [DIAL_C[0], 2.66, 0])
        self._show(self.readout, self.torque_cap, z=Z_ANNOT)

        # Initial torque formula (shift 0, unflipped).
        self.torque_formula = self._make_torque_formula(0, False).move_to([0.45, 0.10, 0])
        self._show(self.torque_formula, z=Z_ANNOT)

        # Shared tile ledger: 22 tokens; every exponent starts as a badge on its cell.
        self.ledger = TileLedger(range(1, 23))
        for exp, cell in self.badge_cell.items():
            self.ledger.move(exp, f"badge:{cell}")
        self._audit("open (S04/S06 state)")

    def _make_signed_sum(self, flipped: bool, fs: float = 34) -> VGroup:
        pieces = []
        for i, r in enumerate(TILE_ROWS):
            side = str(r["side"]) if not flipped else other_side(str(r["side"]))
            s = SIGN[side]
            if i == 0:
                if s < 0:
                    pieces.append(MathTex("-", font_size=fs, color=INK))
            else:
                pieces.append(MathTex("+" if s > 0 else "-", font_size=fs, color=INK))
            pieces.append(MathTex(str(int(r["exp"])), font_size=fs, color=side_color(side)))
        pieces.append(MathTex("=", font_size=fs, color=INK))
        total = int(TILE_SPEC["flip_signed_sum"] if flipped else TILE_SPEC["signed_sum"])
        pieces.append(MathTex(str(total), font_size=fs, color=GREEN))
        return VGroup(*pieces).arrange(RIGHT, buff=0.10)

    def _make_torque_formula(self, shift: int, flipped: bool, fs: float = 30) -> VGroup:
        pieces = []
        total = 0
        for i, r in enumerate(TILE_ROWS):
            side = str(r["side"]) if not flipped else other_side(str(r["side"]))
            s = SIGN[side]
            arm = int(r["level"]) + shift
            exp = int(r["exp"])
            total += s * arm * exp
            if i == 0:
                if s < 0 and arm != 0:
                    pieces.append(MathTex("-", font_size=fs, color=INK))
            else:
                if arm == 0:
                    pieces.append(MathTex("+", font_size=fs, color=INK))
                else:
                    pieces.append(MathTex("+" if s > 0 else "-", font_size=fs, color=INK))
            pieces.append(MathTex(str(arm), font_size=fs, color=INK))
            pieces.append(MathTex(r"\cdot", font_size=fs, color=MUTED))
            pieces.append(MathTex(str(exp), font_size=fs, color=side_color(side)))
        expected = int(TILE_SPEC["slide_torques"][str(shift)])
        if flipped:
            expected = int(TILE_SPEC["flip_torque"]) if shift == SLIDES else -TORQUE0
        if total != expected:
            raise AssertionError(f"formula torque {total} != data {expected}")
        pieces.append(MathTex("=", font_size=fs, color=INK))
        pieces.append(MathTex(f"{total:+d}", font_size=fs, color=GOLD))
        return VGroup(*pieces).arrange(RIGHT, buff=0.10)

    # ------------------------------------------------------------------ 1. tile
    def _s_l1(self):
        # L1a: Here's a worry. -> dim the rest of the board, pulse column 3's bases.
        t = self._cue("S07_L1a", ["worry"], 0.75)
        col3_bases = [self.tokens[int(r["cell"])] for r in TILE_ROWS]
        self._play_at(max(self._now() + 0.02, t - 0.25),
                      *[tok.animate.set_opacity(0.30) for tok in self.ctx_tokens],
                      *[lab.animate.set_opacity(0.35) for lab in self.ctx_labels],
                      *[self._bump(b, 1.10) for b in col3_bases],
                      run_time=0.55)

        # L1b: Suppose we find three exponents that work together, -> pulse 7,18,11.
        t = self._cue("S07_L1b", ["three"], 0.32)
        self._play_at(max(self._now() + 0.02, t + 0.02),
                      *[self._bump(self.tokens[int(r["exp"])], 1.18) for r in TILE_ROWS],
                      run_time=0.55)

        # L1c: but the only space left is halfway up a column. -> dashed preview slot.
        tile_mid_initial = level_y(1)
        self.space_preview = DashedVMobject(
            RoundedRectangle(width=FRAME_W, height=FRAME_H, corner_radius=0.22,
                             stroke_color=MUTED, stroke_width=2.0, fill_opacity=0.0),
            num_dashes=18, dashed_ratio=0.52,
        ).move_to([CHIP_X, level_y(2), 0])
        self.space_preview.set_stroke(opacity=0.55)
        self._reg(self.space_preview, Z_BACK)
        t = self._cue("S07_L1c", ["halfway"], 0.50)
        self._play_at(max(self._now() + 0.02, t - 0.05),
                      FadeIn(self.space_preview),
                      run_time=0.42)

        # L1d: Will moving them spoil the balance? -> jiggle meter.
        t = self._cue("S07_L1d", ["moving"], 0.10)
        self._play_at(max(self._now() + 0.02, t - 0.05),
                      self._bump(self.readout, 1.12),
                      *[self._bump(self.tokens[int(r["exp"])], 1.10) for r in TILE_ROWS],
                      run_time=0.48)

        # L1e: Let's call a group like this a tile. -> move the three badges to
        # the weight column and draw the rounded tile frame around them.
        self.tile_frame = RoundedRectangle(
            width=FRAME_W, height=FRAME_H, corner_radius=0.22,
            stroke_color=GREEN, stroke_width=3.2,
            fill_color="#16241C", fill_opacity=0.35,
        ).move_to([CHIP_X, tile_mid_initial, 0])
        self._reg(self.tile_frame, Z_FRAME)
        label_txt = VGroup(
            caption("tile", size=20, color=GREEN, weight="BOLD"),
            MathTex(r"7,\ 18,\ 11", font_size=28, color=INK),
        ).arrange(RIGHT, buff=0.14)
        label_txt.move_to([CHIP_X, tile_mid_initial + FRAME_H / 2 + 0.24, 0])
        self._reg(label_txt, Z_ANNOT)
        self.tile_label = label_txt
        self.tile_parts = [self.tile_frame, self.tile_label]

        scale_factor = CHIP_S / BADGE_S
        chip_moves = []
        for r in TILE_ROWS:
            exp = int(r["exp"])
            lvl = int(r["level"])
            target = np.array([CHIP_X, level_y(lvl), 0.0])
            chip_moves.append(self.tokens[exp].animate.move_to(target).scale(scale_factor))
        t = self._cue("S07_L1e", ["group"], 0.66)
        self._play_at(max(self._now() + 0.02, t - 0.04),
                      *chip_moves,
                      FadeIn(self.tile_frame, scale=0.96),
                      FadeIn(self.tile_label, shift=UP * 0.05),
                      FadeOut(self.space_preview),
                      run_time=0.62)
        for r in TILE_ROWS:
            exp = int(r["exp"])
            self.ledger.move(exp, "tile")
            self.tile_parts.append(self.tokens[exp])
        self._audit("column 3 tile formed")

        # L1f: Its exponents add up to the same amount on either side. -> signed sum.
        self.sum_group = self._make_signed_sum(False).move_to([CHIP_X, -2.90, 0])
        self._reg(self.sum_group, Z_ANNOT)
        self.sum_check = check_path(center=[self.sum_group.get_right()[0] + 0.34, -2.90, 0],
                                    scale=0.15, color=GREEN, stroke_width=4.4)
        self._reg(self.sum_check, Z_ANNOT)
        t = self._cue("S07_L1f", ["exponents"], 0.08)
        self._play_at(max(self._now() + 0.02, t),
                      FadeIn(self.sum_group, shift=UP * 0.05),
                      run_time=0.42)
        t_same = self._cue("S07_L1f", ["same"], 0.55)
        self._play_at(max(self._now() + 0.02, t_same - 0.05),
                      Create(self.sum_check),
                      self._bump(self.sum_group, 1.08),
                      run_time=0.40)

    # -------------------------------------------------------------- 2. slides
    def _arm_label(self, value: int, y: float) -> MathTex:
        return MathTex(str(int(value)), font_size=30, color=GOLD).move_to([ARM_X, y, 0])

    def _s_l2(self):
        # Arm labels exist from L2 (they track the level = arm length of each weight).
        self.arm_header = caption("arm = level", size=17, color=MUTED).move_to(
            [ARM_X, BASE_Y0 - 0.62, 0])
        self._reg(self.arm_header, Z_ANNOT)
        self.arm_labels = []
        for r in TILE_ROWS:
            lab = self._arm_label(int(r["level"]) + self.shift, level_y(int(r["level"])))
            self._reg(lab, Z_ANNOT)
            self.arm_labels.append(lab)
        self._play_at(max(self._now() + 0.02, SEG["S07_L2a"]["start"] - 0.30),
                      FadeIn(self.arm_header),
                      *[FadeIn(lab) for lab in self.arm_labels],
                      run_time=0.30)

        # Ghost column (illustration): three dashed cells above the real three.
        self.ghost_cells = []
        for j in range(int(TILE_SPEC["real_cells"]), GHOST_HEIGHT):
            cell = DashedVMobject(
                RoundedRectangle(width=TILE * 0.90, height=TILE * 0.90,
                                 corner_radius=0.17 * TILE,
                                 stroke_color=DIM, stroke_width=2.0,
                                 fill_opacity=0.0),
                num_dashes=10, dashed_ratio=0.55,
            ).move_to([GHOST_X, level_y(j), 0])
            cell.set_stroke(opacity=0.6)
            self._reg(cell, Z_BACK)
            self.ghost_cells.append(cell)
        self.illus_pill = RoundedRectangle(
            width=1.72, height=0.42, corner_radius=0.21,
            stroke_color=ORANGE, stroke_width=2.0,
            fill_color="#2A1B10", fill_opacity=0.9,
        ).move_to([CHIP_X - 0.40, 2.42, 0])
        self.illus_txt = caption("illustration", size=22, color=ORANGE, weight="BOLD").move_to(
            self.illus_pill.get_center())
        self.illus_sub = caption(
            f"column 3 has only {int(TILE_SPEC['real_cells'])} cells at n = {int(DATA['n'])}",
            size=17, color=MUTED,
        ).move_to([CHIP_X - 0.40, 2.83, 0])
        self._reg(self.illus_pill, Z_ANNOT)
        self._reg(self.illus_txt, Z_ANNOT)
        self._reg(self.illus_sub, Z_ANNOT)

        # L2a: Slide it up one level. -> ghost column appears; tile slides; arms +1;
        # torque formula updates; meter stays +4.
        t2a = SEG["S07_L2a"]["start"]
        self.plus_ones = []
        self._do_slide(max(self._now() + 0.02, t2a + 0.02), first=True)
        self._audit("slide 1")

        # L2b: The left gains seven plus eleven extra twos.
        self.gain_left = VGroup(
            caption("left gains", size=24, color=BLUE, weight="BOLD"),
            MathTex(f"{LEFT_EXPS[0]} + {LEFT_EXPS[1]} = {LEFT_GAIN}", font_size=29, color=BLUE),
            caption("extra twos", size=24, color=BLUE, weight="BOLD"),
        ).arrange(RIGHT, buff=0.13).move_to([0.45, -1.15, 0])
        self._reg(self.gain_left, Z_ANNOT)
        t = self._cue("S07_L2b", ["left"], 0.05)
        self._play_at(max(self._now() + 0.02, t),
                      FadeIn(self.gain_left, shift=UP * 0.04),
                      *[self._bump(self.tokens[e], 1.14) for e in LEFT_EXPS],
                      *[FadeOut(p) for p in self.plus_ones],
                      run_time=0.40)
        self.plus_ones = []

        # L2c: The right gains eighteen.
        self.gain_right = VGroup(
            caption("right gains", size=24, color=RED, weight="BOLD"),
            MathTex(str(RIGHT_GAIN), font_size=29, color=RED),
            caption("extra twos", size=24, color=RED, weight="BOLD"),
        ).arrange(RIGHT, buff=0.13).move_to([0.45, -1.62, 0])
        self._reg(self.gain_right, Z_ANNOT)
        t = self._cue("S07_L2c", ["right"], 0.05)
        self._play_at(max(self._now() + 0.02, t),
                      FadeIn(self.gain_right, shift=UP * 0.04),
                      *[self._bump(self.tokens[e], 1.14) for e in RIGHT_EXPS],
                      run_time=0.40)

        # L2d: Exactly the same gain.
        self.gain_same = VGroup(
            caption("same gain", size=24, color=GREEN, weight="BOLD"),
            MathTex(f"{LEFT_GAIN} = {RIGHT_GAIN}", font_size=29, color=GREEN),
            caption("✓", size=26, color=GREEN, weight="BOLD"),
        ).arrange(RIGHT, buff=0.13).move_to([0.45, -2.09, 0])
        self._reg(self.gain_same, Z_ANNOT)
        t = self._cue("S07_L2d", ["same"], 0.55)
        self._play_at(max(self._now() + 0.02, t - 0.05),
                      FadeIn(self.gain_same, shift=UP * 0.04),
                      self._bump(self.gain_left, 1.05),
                      self._bump(self.gain_right, 1.05),
                      self._bump(self.sum_group, 1.10),
                      run_time=0.42)

        # L2e: That's why any balanced tile keeps its torque wherever we slide it.
        self.balanced_cap = caption(
            "balanced tile: sliding never changes its torque",
            size=24, color=GOLD, weight="BOLD",
        ).move_to([0.45, -2.58, 0])
        self._reg(self.balanced_cap, Z_ANNOT)
        t = self._cue("S07_L2e", ["balanced"], 0.30)
        self._play_at(max(self._now() + 0.02, t - 0.05),
                      FadeIn(self.balanced_cap, shift=UP * 0.04),
                      self._bump(self.torque_formula, 1.06),
                      run_time=0.42)

        # Scripted PAUSE 3 s: Slide again, still +4; then hold.
        pause_start = SEG["S07_L2e"]["end"] + 0.12
        self._do_slide(max(self._now() + 0.02, pause_start), first=False)
        self._audit("slide 2")
        self._wait_to(SEG["S07_L3a"]["start"] - 0.05)

    def _do_slide(self, when: float, first: bool):
        """Slide the tile up one level; arms +1; torque unchanged."""
        self.shift += 1
        new_formula = self._make_torque_formula(self.shift, False).move_to([0.45, 0.10, 0])
        self._reg(new_formula, Z_ANNOT)
        tile_center_y_old = level_y(int(TILE_ROWS[len(TILE_ROWS) // 2]["level"]) + self.shift - 1)
        new_arm_targets = []
        plus_ones = []
        for lab, r in zip(self.arm_labels, TILE_ROWS):
            new_val = int(r["level"]) + self.shift
            target = self._arm_label(new_val, level_y(new_val))
            new_arm_targets.append(Transform(lab, target))
            plus_ones.append(
                MathTex("+1", font_size=24, color=GOLD).move_to(
                    [ARM_X + 0.47, level_y(new_val), 0]
                )
            )
        for p in plus_ones:
            self._reg(p, Z_ANNOT)
        self.plus_ones = plus_ones
        anims = []
        if first:
            anims.extend(FadeIn(c) for c in self.ghost_cells)
            anims.extend([FadeIn(self.illus_pill, scale=0.92), FadeIn(self.illus_txt), FadeIn(self.illus_sub)])
        anims.extend([m.animate.shift(UP * DY) for m in self.tile_parts])
        anims.extend(new_arm_targets)
        anims.extend([Succession(FadeOut(self.torque_formula, run_time=0.18),
                                 FadeIn(new_formula, run_time=0.26)),
                      *[FadeIn(p, shift=UP * 0.10) for p in plus_ones],
                      self._bump(self.readout, 1.08)])
        self._play_at(when, *anims, run_time=0.85)
        self.torque_formula = new_formula
        self.tile_center_y = level_y(int(TILE_ROWS[len(TILE_ROWS) // 2]["level"]) + self.shift)

    # ------------------------------------------------------------------ 3. flip
    def _s_l3(self):
        # L3a: Now flip the tile: swap its left and right. -> card flip (squash,
        # swap blue/red sides, unsquash).
        t3a = SEG["S07_L3a"]["start"]
        t_flip = self._cue("S07_L3a", ["flip"], 0.18)
        self._play_at(max(self._now() + 0.02, t_flip - 0.12),
                      *[FadeOut(p) for p in self.plus_ones],
                      run_time=0.18)
        self.plus_ones = []
        center = np.array([CHIP_X, self.tile_center_y, 0.0])
        widths = [m.width for m in self.tile_parts]
        factors = [0.035 / max(w, 1e-3) for w in widths]
        self._play_at(max(self._now() + 0.02, t_flip + 0.05),
                      *[m.animate.stretch(f, 0, about_point=center)
                        for m, f in zip(self.tile_parts, factors)],
                      run_time=0.26, rate_func=smooth)
        for r in TILE_ROWS:
            exp = int(r["exp"])
            self._set_side(exp, other_side(self.side[exp]))
        self.flipped = True
        self._play_at(self._now() + 0.02,
                      *[m.animate.stretch(1.0 / f, 0, about_point=center)
                        for m, f in zip(self.tile_parts, factors)],
                      run_time=0.30, rate_func=smooth)
        self._bump_tile_center = center

        # L3b: Its exponents still cancel. -> flipped signed sum.
        flipped_sum = self._make_signed_sum(True).move_to([CHIP_X, -2.90, 0])
        self._reg(flipped_sum, Z_ANNOT)
        flipped_check = check_path(center=[flipped_sum.get_right()[0] + 0.34, -2.90, 0],
                                   scale=0.15, color=GREEN, stroke_width=4.4)
        self._reg(flipped_check, Z_ANNOT)
        t3b = self._cue("S07_L3b", ["cancel"], 0.58)
        self._play_at(max(self._now() + 0.02, t3b - 0.08),
                      FadeOut(self.sum_group), FadeOut(self.sum_check),
                      FadeIn(flipped_sum, shift=UP * 0.05),
                      run_time=0.40)
        self._play_at(max(self._now() + 0.02, t3b + 0.30),
                      Create(flipped_check),
                      self._bump(flipped_sum, 1.08),
                      *[self._bump(self.tokens[int(r["exp"])], 1.10) for r in TILE_ROWS],
                      run_time=0.36)
        self.sum_group = flipped_sum
        self.sum_check = flipped_check

        # L3c: Its torque just changes sign. -> meter +4 -> -4; formula flips.
        flipped_formula = self._make_torque_formula(SLIDES, True).move_to([0.45, 0.10, 0])
        self._reg(flipped_formula, Z_ANNOT)
        t3c = self._cue("S07_L3c", ["changes"], 0.72)
        self._play_at(max(self._now() + 0.02, t3c - 0.08),
                      self.tv_torque.animate.set_value(-float(TORQUE0)),
                      Succession(FadeOut(self.torque_formula, run_time=0.18),
                                 FadeIn(flipped_formula, run_time=0.26)),
                      run_time=0.90)
        self.torque_formula = flipped_formula
        self._play_at(self._now() + 0.02,
                      self._bump(self.readout, 1.16),
                      run_time=0.34)
        self._audit("flipped tile")

    # ------------------------------------------------------------------ 4. panel
    def _make_panel(self):
        parts = []
        bg = RoundedRectangle(width=PANEL_W, height=PANEL_H, corner_radius=0.20,
                              stroke_color="#B8B8B8", stroke_width=2.0,
                              fill_color="#1B1B1B", fill_opacity=0.92).move_to(PANEL_C)
        self._reg(bg, Z_BACK)
        parts.append(bg)
        title = caption("FIXED / CHANGES", size=30, color=GOLD, weight="BOLD").move_to(
            [PANEL_C[0], 2.10, 0])
        self._reg(title, Z_ANNOT)
        parts.append(title)
        h1 = caption("column sum", size=20, color=MUTED, weight="BOLD").move_to([4.52, 1.56, 0])
        h2 = caption("torque", size=20, color=MUTED, weight="BOLD").move_to([5.98, 1.56, 0])
        for h in (h1, h2):
            self._reg(h, Z_ANNOT)
            parts.append(h)
        hair_top = Line([2.62, 1.30, 0], [6.68, 1.30, 0], stroke_color=HAIR, stroke_width=1.4)
        self._reg(hair_top, Z_ANNOT)
        parts.append(hair_top)

        self.row_y = {"slide": 0.86, "flip": 0.06, "re-order": -0.74}
        rows = {}
        for name, y in self.row_y.items():
            hl = RoundedRectangle(width=4.10, height=0.62, corner_radius=0.12,
                                  stroke_color=GOLD, stroke_width=2.0,
                                  fill_color=GOLD, fill_opacity=0.0).move_to([4.70, y, 0])
            hl.set_stroke(opacity=0.0)
            self._show(hl, z=Z_HL)
            lab = caption(name, size=23, color=INK, weight="BOLD").move_to(
                [2.66, y, 0], aligned_edge=LEFT)
            c1 = caption("fixed", size=23, color=GREEN, weight="BOLD").move_to([4.52, y, 0])
            if name == "slide":
                c2 = caption("fixed", size=23, color=GREEN, weight="BOLD").move_to([5.98, y, 0])
            elif name == "flip":
                c2 = MathTex(r"\mapsto -\mathrm{torque}", font_size=25, color=GOLD).move_to([5.98, y, 0])
            else:
                c2 = caption("changes", size=23, color=ORANGE, weight="BOLD").move_to([5.98, y, 0])
            for o in (lab, c1, c2):
                self._reg(o, Z_ANNOT)
            rows[name] = {"hl": hl, "parts": [lab, c1, c2], "lab": lab, "c1": c1, "c2": c2}
            parts.extend([lab, c1, c2])
        for y in (0.46, -0.34):
            hair = Line([2.62, y, 0], [6.68, y, 0], stroke_color=HAIR, stroke_width=1.2)
            self._reg(hair, Z_ANNOT)
            parts.append(hair)
        return {"parts": parts, "rows": rows, "bg": bg}

    def _s_l4(self):
        t4 = SEG["S07_L4a"]["start"]
        # Clear the L2 gain lines / general caption before the panel arrives.
        cleanup = [self.gain_left, self.gain_right, self.gain_same, self.balanced_cap]
        self.panel = self._make_panel()
        t_fit = self._cue("S07_L4a", ["fit"], 0.42)
        self._play_at(max(self._now() + 0.02, t_fit - 0.18),
                      *[FadeOut(o) for o in cleanup],
                      *[FadeIn(p, scale=0.97) for p in self.panel["parts"]],
                      self.tile_frame.animate.set_stroke(GREEN, width=3.8),
                      run_time=0.50)
        r = self.panel["rows"]["slide"]
        self._play_at(self._now() + 0.02,
                      r["hl"].animate.set_stroke(opacity=0.9).set_fill(GOLD, opacity=0.07),
                      *[self._bump(o, 1.06) for o in r["parts"]],
                      run_time=0.34)

        # L4b: and decide which way it faces later. -> highlight flip row.
        t = self._cue("S07_L4b", ["faces"], 0.56)
        r = self.panel["rows"]["flip"]
        prev = self.panel["rows"]["slide"]["hl"]
        self._play_at(max(self._now() + 0.02, t - 0.08),
                      prev.animate.set_stroke(opacity=0.20).set_fill(GOLD, opacity=0.0),
                      r["hl"].animate.set_stroke(opacity=0.9).set_fill(GOLD, opacity=0.07),
                      *[self._bump(o, 1.06) for o in r["parts"]],
                      *[self._bump(self.tokens[int(x["exp"])], 1.10) for x in TILE_ROWS],
                      run_time=0.36)

        # L4c: We can even change its torque -> meter/readout pulse.
        t = self._cue("S07_L4c", ["change"], 0.68)
        self._play_at(max(self._now() + 0.02, t - 0.06),
                      self._bump(self.readout, 1.12),
                      self._bump(self.torque_formula, 1.05),
                      run_time=0.38)

        # L4d: by rearranging the exponents inside it. -> highlight re-order row.
        t = self._cue("S07_L4d", ["rearranging"], 0.06)
        r = self.panel["rows"]["re-order"]
        prev = self.panel["rows"]["flip"]["hl"]
        self._play_at(max(self._now() + 0.02, t - 0.05),
                      prev.animate.set_stroke(opacity=0.20).set_fill(GOLD, opacity=0.0),
                      r["hl"].animate.set_stroke(opacity=0.9).set_fill(GOLD, opacity=0.07),
                      *[self._bump(o, 1.06) for o in r["parts"]],
                      *[self._bump(self.tokens[int(x["exp"])], 1.08) for x in TILE_ROWS],
                      run_time=0.36)
        self._audit("panel rows shown")

    # ------------------------------------------------------- 5. cut/stack/balance
    def _make_job_box(self, idx: int, word: str, sub: str, color: str, fill: str,
                      y: float) -> list:
        rect = RoundedRectangle(width=4.20, height=1.15, corner_radius=0.20,
                                stroke_color=color, stroke_width=2.6,
                                fill_color=fill, fill_opacity=0.92).move_to([PANEL_C[0], y, 0])
        main = caption(f"{idx}  {word}", size=36, color=color, weight="BOLD").move_to(
            [PANEL_C[0], y + 0.20, 0])
        sub_t = caption(sub, size=19, color=INK).move_to([PANEL_C[0], y - 0.28, 0])
        self._reg(rect, Z_BACK)
        self._reg(main, Z_ANNOT)
        self._reg(sub_t, Z_ANNOT)
        return [rect, main, sub_t]

    def _s_l5(self):
        # L5a: This splits our problem into three separate jobs. -> panel out, header in.
        t5a = SEG["S07_L5a"]["start"]
        self.jobs_header = caption("three separate jobs", size=30, color=GOLD, weight="BOLD").move_to(
            [PANEL_C[0], 2.55, 0])
        self._reg(self.jobs_header, Z_ANNOT)
        panel_fade = list(self.panel["parts"]) + [r["hl"] for r in self.panel["rows"].values()]
        self._play_at(max(self._now() + 0.02, t5a - 0.04),
                      *[FadeOut(o) for o in panel_fade],
                      FadeIn(self.jobs_header, shift=UP * 0.04),
                      run_time=0.42)

        self.job_boxes = {
            "cut": self._make_job_box(1, "CUT", "cut the exponents into tiles",
                                      GOLD, "#2A2118", 1.44),
            "stack": self._make_job_box(2, "STACK", "stack the tiles into the columns",
                                        BLUE, "#17272E", 0.00),
            "balance": self._make_job_box(3, "BALANCE", "choose each facing; torques cancel",
                                          GREEN, "#18251C", -1.44),
        }
        t = self._cue("S07_L5b", ["cut"], 0.05)
        self._play_at(max(self._now() + 0.02, t - 0.04),
                      *[FadeIn(o, scale=0.94) for o in self.job_boxes["cut"]],
                      self._bump(self.tile_frame, 1.05),
                      run_time=0.36)

        t = self._cue("S07_L5c", ["stack"], 0.05)
        self._play_at(max(self._now() + 0.02, t - 0.04),
                      *[FadeIn(o, scale=0.94) for o in self.job_boxes["stack"]],
                      *[self._bump(self.tokens[int(r["cell"])], 1.08)
                        for r in COL_DATA["3"]["cells"]],
                      run_time=0.36)

        t = self._cue("S07_L5d", ["choose"], 0.08)
        self._play_at(max(self._now() + 0.02, t - 0.04),
                      *[FadeIn(o, scale=0.94) for o in self.job_boxes["balance"]],
                      *[self._bump(self.tokens[int(r["exp"])], 1.10) for r in TILE_ROWS],
                      run_time=0.36)
        self._audit("three job boxes")

        t = self._cue("S07_L5e", ["cancel"], 0.72)
        self._play_at(max(self._now() + 0.02, t - 0.06),
                      *[self._bump(self.job_boxes[k][0], 1.04)
                        for k in ("cut", "stack", "balance")],
                      *[self._bump(self.job_boxes[k][1], 1.06)
                        for k in ("cut", "stack", "balance")],
                      self._bump(self.jobs_header, 1.06),
                      run_time=0.40)

        self._audit("final tableau")
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.75))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
