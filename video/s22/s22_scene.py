#!/usr/bin/env python3
"""S22 preview: "What feels inevitable, and what is still a list".

The closing reflection of research/beautiful/EXPLAINER_SCRIPT.md (recording
revision 2026-12-20), following the four S22 rows beat by beat:

  1. Two equal 66-digit products dissolve into the two prime tallies
     (3: 18 = 18, 5: 22 = 22) and the column-3 lever (7 L at 0, 18 R at 1,
     11 L at 2, torque +4).  The balanced tile slides up one level: arms grow,
     contributions 0 - 18 + 22 = +4 become +7 - 36 + 33 = +4, meter stays +4.
  2. A stack of 4093 certificates sits beside the single construction, labelled
     as in S20: [3, 4095] "4093 checked certificates (earlier method)" and
     [4096, inf) "the construction, proved for all n >= 4096".
  3. The boundary at 4096 fades into a question mark; 3 s scripted pause.
  4. The original n = 11 equation returns; token 7 traces into 3^7 and the
     three balanced levers (+4, -4, 0; grand total 0) are held underneath;
     4 s scripted pause, then fade.

All integers come from video/s22/data/s22_data.json (exact arithmetic built
from the verified data_n11/data_n3/data_room_n4096 files) and are re-asserted
at import and in qa_check.py.

Every number 1..22 is ONE physical NumberTile for the whole scene, tracked by
the shared video/tile_invariants.TileLedger.  Tokens are never FadeIn'd as
copies: they are parked off-stage and physically moved into the lever, back to
parking, and finally into the equation slots.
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
    SILVER, SLATE, TWOS, NumberTile, FactorChip, check_path, caption,
    side_label,
)
from tile_invariants import TileConservationError, TileLedger  # noqa: E402

TIMING_PATH = Path(os.environ.get("S22_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s22/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s22_data.json"
DATA = json.loads(DATA_PATH.read_text())
N11 = DATA["n11"]
RANGES = DATA["ranges"]

N = int(N11["n"])
N_NUMBERS = int(N11["N"])
if N != 11 or N_NUMBERS != 22:
    raise SystemExit("S22 expects the verified n = 11 board")
LHS = sorted((int(b), int(e)) for b, e in N11["lhs"])
RHS = sorted((int(b), int(e)) for b, e in N11["rhs"])
USED = sorted([b for b, _ in LHS + RHS] + [e for _, e in LHS + RHS])
if USED != list(range(1, N_NUMBERS + 1)):
    raise SystemExit(f"n = 11 solution is not a permutation of 1..22: {USED}")
BASES = sorted(b for b, _ in LHS + RHS)
EXPS = sorted(e for _, e in LHS + RHS)
if BASES != sorted(int(b) for b in N11["bases"]):
    raise SystemExit("bases disagree with data")
if EXPS != sorted(int(e) for e in N11["exponents"]):
    raise SystemExit("exponents disagree with data")
EXP_TO_BASE = {}
for _b, _e in LHS + RHS:
    EXP_TO_BASE[int(_e)] = int(_b)

LP = 1
for _b, _e in LHS:
    LP *= _b ** _e
RP = 1
for _b, _e in RHS:
    RP *= _b ** _e
if LP != RP:
    raise SystemExit("n = 11 products are not equal")
DIGITS = len(str(LP))
if DIGITS != int(N11["product_digits"]) or DIGITS != 66:
    raise SystemExit(f"unexpected product digit count: {DIGITS}")

PRIME = N11["prime_tallies"]
if PRIME["3"] != {"left": 18, "right": 18}:
    raise SystemExit(f"unexpected threes tally: {PRIME['3']}")
if PRIME["5"] != {"left": 22, "right": 22}:
    raise SystemExit(f"unexpected fives tally: {PRIME['5']}")
if PRIME["2"] != {"left": 137, "right": 137}:
    raise SystemExit(f"unexpected twos tally: {PRIME['2']}")

COL3 = N11["column3"]
COL3_CELLS = COL3["cells"]
if [c["level"] for c in COL3_CELLS] != [0, 1, 2]:
    raise SystemExit(f"unexpected column-3 levels: {COL3_CELLS}")
if [c["exp"] for c in COL3_CELLS] != [7, 18, 11]:
    raise SystemExit(f"unexpected column-3 exponents: {COL3_CELLS}")
if [c["side"] for c in COL3_CELLS] != ["L", "R", "L"]:
    raise SystemExit(f"unexpected column-3 sides: {COL3_CELLS}")
if int(COL3["signed_sum"]) != 0 or int(COL3["torque"]) != 4:
    raise SystemExit("column-3 signed sum / torque unexpected")
if int(COL3["slid_torque"]) != int(COL3["torque"]):
    raise SystemExit("column-3 slid torque changed")
SIGN = {"L": 1, "R": -1}
if sum(c["level"] * SIGN[c["side"]] * c["exp"] for c in COL3_CELLS) != int(COL3["torque"]):
    raise SystemExit("column-3 torque arithmetic failed")

torques = N11["column_torques"]
if [int(torques[k]) for k in ("3", "5", "1")] != [4, -4, 0]:
    raise SystemExit(f"unexpected column torques: {torques}")
if sum(int(torques[k]) for k in ("3", "5", "1")) != 0:
    raise SystemExit("column torques do not cancel")
DATA_CELLS = N11["column_cells"]

MIN_N = int(RANGES["min_n"])
MAX_SMALL = int(RANGES["max_small"])
BOUNDARY = int(RANGES["boundary"])
CERT_COUNT = int(RANGES["cert_count"])
if BOUNDARY != 4096 or MIN_N != 3 or MAX_SMALL != BOUNDARY - 1:
    raise SystemExit(f"unexpected range split: {RANGES}")
if CERT_COUNT != MAX_SMALL - MIN_N + 1 or CERT_COUNT != 4093:
    raise SystemExit(f"unexpected certificate count: {CERT_COUNT}")

# ---- geometry ---------------------------------------------------------------
PARK_Y = -13.0

# Beat 1: equal 66-digit panels (S02 geometry)
PANEL_CX = 3.45
PANEL_CY = 0.55
PANEL_W, PANEL_H = 5.85, 2.52

# Beat 1: tallies
TALLY_X = -0.90
TALLY_Y3, TALLY_Y5 = 1.60, 0.92

# Beat 1: column-3 lever
LEV_XP = -4.15            # pivot x
LEV_YB = -1.50            # beam y
LEV_U = 2.00              # one arm unit (level)
LEV_WY = -0.82            # weight token centre y
LEV_T = 0.56              # weight token size
LEV_METER = np.array([4.70, LEV_YB, 0.0])

# Beat 2: two ranges (S20 labels)
BAR_XL, BAR_XR = -5.90, 5.90
BAR_SPLIT = 1.90
BAR_Y = -0.85
BAR_H = 0.46
BAR_GAP = 0.12

# Beat 4: original equation (S02 layout, compact)
EQ_PITCH = 1.70
EQ_LEFT_X = -3.35
EQ_RIGHT_X = 3.35
EQ_ROW_Y = [2.30, 1.30]
EQ_BASE_T = 0.74
EQ_EXP_T = 0.46
EQ_EDX, EQ_EDY = 0.50, 0.20
STAGE7 = np.array([-2.05, 3.28, 0.0])

# Beat 4: compact balanced levers
LV_BEAM_Y = -1.70
LV_DOT_Y = -1.42

# explicit paint order
Z_BACK = -4.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2


def build_eq_layout():
    powers = []
    for side, pairs, center in (("L", LHS, EQ_LEFT_X), ("R", RHS, EQ_RIGHT_X)):
        for idx, (b, e) in enumerate(pairs):
            row, col = divmod(idx, 3)
            base_c = np.array([center + (col - 1) * EQ_PITCH, EQ_ROW_Y[row], 0.0])
            exp_c = base_c + np.array([EQ_EDX, EQ_EDY, 0.0])
            powers.append({
                "side": side, "base": b, "exp": e, "idx": idx, "row": row,
                "col": col, "base_c": base_c, "exp_c": exp_c,
            })
    return powers


EQ_POWERS = build_eq_layout()
EQ_TARGETS = {}
for p in EQ_POWERS:
    EQ_TARGETS[p["base"]] = NumberTile(
        p["base"], size=EQ_BASE_T, state="base"
    ).move_to(p["base_c"])
    EQ_TARGETS[p["exp"]] = NumberTile(
        p["exp"], size=EQ_EXP_T, state="exponent"
    ).move_to(p["exp_c"])
POW7_EXP_POS = next(p["exp_c"] for p in EQ_POWERS if p["exp"] == 7)
POW7_BASE_POS = next(p["base_c"] for p in EQ_POWERS if p["base"] == 3)


class S22Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.role = {}
        self.tokens = {}
        self.backdrops = []
        self.annots = []
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._init_tokens_and_ledger()
        self._beat1()
        self._beat2()
        self._beat3()
        self._beat4()

        if abs(self.clock - TOTAL) > 0.12:
            print(f"[S22] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S22] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s")
        self._write_audit()
        print(f"[S22] tile conservation checks passed: {len(self.audit_log)}")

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

    def _wait_to(self, target: float):
        now = self._now()
        dt = target - now
        if dt > 1e-3:
            self.wait(dt)
            now = self._now()
        elif dt < -0.05:
            print(f"[S22] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
        self.clock = now

    def _play(self, *anims, run_time: float = 0.6, **kwargs):
        self._enforce_paint_order()
        self.play(*anims, run_time=run_time, **kwargs)
        self._enforce_paint_order()
        self.clock = self._now()

    def _play_at(self, when: float, *anims, run_time: float = 0.6, **kwargs):
        self._wait_to(when)
        self._play(*anims, run_time=run_time, **kwargs)

    def _bump(self, mobj, scale: float = 1.08):
        return mobj.animate(rate_func=there_and_back).scale(scale)

    def _dim(self, objs, opacity: float):
        return [o.animate.set_opacity(opacity) for o in objs]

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
            mob.set_z_index(Z_BASE if kind == "base" else Z_EXP, family=True)

    # ------------------------------------------------------------------ header
    def _header(self):
        self.chapter = caption(
            "22  ·  WHAT FEELS INEVITABLE, AND WHAT IS STILL A LIST",
            size=20, color=MUTED,
        )
        self.chapter.move_to([-6.55, 3.82, 0.0], aligned_edge=LEFT)
        if self.chapter.width > 10.6:
            self.chapter.scale_to_fit_width(10.6)
            self.chapter.move_to([-6.55, 3.82, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.add(self.chapter)

    # ------------------------------------------------------- tokens + ledger
    def _parking_pos(self, m: int):
        r, c = divmod(m - 1, 11)
        return np.array([-5.6 + c * 1.05, PARK_Y - r * 1.0, 0.0])

    def _init_tokens_and_ledger(self):
        for m in range(1, N_NUMBERS + 1):
            is_base = m in BASES
            size = EQ_BASE_T if is_base else EQ_EXP_T
            state = "base" if is_base else "exponent"
            t = NumberTile(m, size=size, state=state)
            t.token_num = int(m)
            t.move_to(self._parking_pos(m))
            self.tokens[m] = t
            self.layer[m] = "base" if is_base else "exp"
            self.role[m] = "base" if is_base else "exp"
        self.add(*self.tokens.values())
        self.ledger = TileLedger(range(1, N_NUMBERS + 1))
        self._audit("open (all tokens parked)", on_screen_expected=set())

    # ------------------------------------------------------------------- audit
    def _audit(self, tag: str, on_screen_expected=None):
        try:
            self.ledger.check()
        except TileConservationError as exc:
            raise AssertionError(f"ledger conservation failed at {tag}:\n{exc}") from exc

        counts = Counter()
        seen = set()
        on_screen = set()

        def walk(mob):
            if id(mob) in seen:
                return
            seen.add(id(mob))
            n = getattr(mob, "token_num", None)
            if n is not None:
                counts[int(n)] += 1
                c = mob.get_center()
                if -7.2 <= c[0] <= 7.2 and -4.1 <= c[1] <= 4.1:
                    on_screen.add(int(n))
            for sm in getattr(mob, "submobjects", ()):
                walk(sm)

        for mob in self.mobjects:
            walk(mob)
        missing = [n for n in range(1, N_NUMBERS + 1) if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(range(1, N_NUMBERS + 1)))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        if on_screen_expected is not None and on_screen != set(on_screen_expected):
            raise AssertionError(
                f"on-screen token set at {tag} is {sorted(on_screen)}, "
                f"expected {sorted(on_screen_expected)}"
            )
        self.audit_log.append({
            "tag": tag,
            "count": N_NUMBERS,
            "on_screen": sorted(on_screen),
            "ok": True,
        })
        print(f"[S22] tile OK ({tag}): {N_NUMBERS} unique tokens, "
              f"on-screen {sorted(on_screen)} | {self.ledger.summary()}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S22",
            "n11": {"bases": BASES, "exponents": EXPS},
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": sorted(n for n, r in self.role.items() if r == "base"),
                "exp": sorted(n for n, r in self.role.items() if r == "exp"),
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ----------------------------------------------------------- beat 1: recap
    def _make_digit_panel(self, side: str):
        cx = -PANEL_CX if side == "L" else PANEL_CX
        color = BLUE if side == "L" else RIGHT_C
        rect = RoundedRectangle(
            width=PANEL_W, height=PANEL_H, corner_radius=0.14,
            stroke_color=color, stroke_width=2.4, fill_color="#181E22",
            fill_opacity=0.72,
        ).move_to([cx, PANEL_CY, 0])
        digits = str(LP)
        rows = [digits[i:i + 14] for i in range(0, DIGITS, 14)]
        lines = VGroup(*[
            Text(r, font="DejaVu Sans Mono", font_size=39,
                 color="#CFEFF8" if side == "L" else "#FFDAD4")
            for r in rows
        ]).arrange(DOWN, buff=0.07).move_to(rect)
        if lines.height > 2.34:
            lines.scale_to_fit_height(2.34)
        if lines.width > 5.35:
            lines.scale_to_fit_width(5.35)
        label = caption("66 digits", size=34, color=color, weight="BOLD")
        label.move_to([cx, 2.22, 0])
        self._reg(rect, "backdrop")
        self._reg(lines)
        self._reg(label)
        return rect, lines, label

    def _make_tally_row(self, prime: int, word: str, color: str, left: int,
                        right: int, y: float):
        chip = FactorChip(prime, color, size=0.42, filled=True, text_color=INK)
        wlab = caption(word, size=24, color=color)
        lnum = MathTex(str(left), font_size=42, color=INK)
        eq = MathTex("=", font_size=34, color=MUTED)
        rnum = MathTex(str(right), font_size=42, color=INK)
        ring = Circle(radius=0.15, stroke_color=GREEN, stroke_width=2.4,
                      fill_color="#17251B", fill_opacity=0.95)
        tick = check_path(center=ORIGIN, scale=0.10, color=GREEN, stroke_width=3.6)
        chk = VGroup(ring, tick).move_to([0, 0, 0])
        row = VGroup(chip, wlab, lnum, eq, rnum, chk).arrange(RIGHT, buff=0.24)
        row.move_to([TALLY_X, y, 0])
        self._reg(row)
        return row

    def _beat1(self):
        # ---- L1a: the two equal 66-digit products
        rectL, linesL, labelL = self._make_digit_panel("L")
        rectR, linesR, labelR = self._make_digit_panel("R")
        eq = MathTex("=", font_size=84, color=GOLD).move_to([0, PANEL_CY, 0])
        self._reg(eq)
        self.panel_objs = [rectL, linesL, labelL, rectR, linesR, labelR, eq]

        t0 = SEG["S22_L1a"]["start"] + 0.02
        self._play_at(
            t0,
            FadeIn(rectL, scale=0.94), FadeIn(rectR, scale=0.94),
            LaggedStart(*[FadeIn(l, shift=LEFT * 0.15) for l in linesL],
                        lag_ratio=0.08),
            LaggedStart(*[FadeIn(l, shift=RIGHT * 0.15) for l in linesR],
                        lag_ratio=0.08),
            FadeIn(eq, scale=0.7),
            run_time=0.62,
        )
        t66 = self._cue("S22_L1a", ["sixty-six", "66", "sixty"], 0.78) - 0.06
        self._play_at(
            max(self._now() + 0.02, t66),
            FadeIn(labelL, shift=UP * 0.06), FadeIn(labelR, shift=UP * 0.06),
            Indicate(eq, color=GOLD, scale_factor=1.15),
            run_time=0.44,
        )
        self._audit("digits: two equal 66-digit products", on_screen_expected=set())

        # ---- L1b: "We barely needed to look at them." — dim the digits
        t1b = SEG["S22_L1b"]["start"] + 0.05
        self._play_at(
            max(self._now() + 0.02, t1b),
            *self._dim(self.panel_objs, 0.24),
            run_time=0.55,
        )

        # ---- L1c: dissolve the digits into the two prime tallies
        row3 = self._make_tally_row(3, "threes", TEAL, PRIME["3"]["left"],
                                    PRIME["3"]["right"], TALLY_Y3)
        row5 = self._make_tally_row(5, "fives", ORANGE, PRIME["5"]["left"],
                                    PRIME["5"]["right"], TALLY_Y5)
        self.tallies = [row3, row5]
        t_dis = max(self._now() + 0.02, SEG["S22_L1c"]["start"] - 0.16)
        self._play_at(
            t_dis,
            *[FadeOut(o) for o in self.panel_objs],
            run_time=0.30,
        )
        t_counted = self._cue("S22_L1c", ["counted", "count", "threes", "3s"], 0.20)
        self._play_at(
            max(self._now() + 0.02, t_counted + 0.05),
            FadeIn(row3, scale=0.88),
            run_time=0.40,
        )
        t_fives = self._cue("S22_L1c", ["fives", "five", "5s"], 0.72)
        self._play_at(
            max(self._now() + 0.02, t_fives - 0.04),
            FadeIn(row5, scale=0.88),
            run_time=0.38,
        )

        # ---- L1d1: "turned the twos into a lever,"
        twos_chip = FactorChip(2, TWOS, size=0.44, filled=True, text_color=INK)
        twos_lab = caption("twos", size=26, color=TWOS)
        _tmp = VGroup(twos_chip, twos_lab).arrange(RIGHT, buff=0.16)
        _tmp.move_to([-0.60, 0.28, 0])
        _chip_c, _lab_c = twos_chip.get_center().copy(), twos_lab.get_center().copy()
        del _tmp
        twos_chip.move_to(_chip_c)
        twos_lab.move_to(_lab_c)
        self._reg(twos_chip)
        self._reg(twos_lab)
        self._play_at(
            SEG["S22_L1d1"]["start"] + 0.02,
            FadeIn(twos_chip), FadeIn(twos_lab, shift=UP * 0.05),
            run_time=0.25,
        )

        # Lever geometry: beam, fulcrum, ticks 1 and 2, tile frame.
        self.beam = Line(
            [LEV_XP - 0.55, LEV_YB, 0], [LEV_XP + 3 * LEV_U + 0.75, LEV_YB, 0],
            stroke_color=INK, stroke_width=4.2, stroke_opacity=0.82,
        )
        self.fulcrum = Polygon(
            [LEV_XP - 0.26, LEV_YB - 0.02, 0],
            [LEV_XP + 0.26, LEV_YB - 0.02, 0],
            [LEV_XP, LEV_YB - 0.34, 0],
            stroke_color=INK, stroke_width=2.0, fill_color=INK, fill_opacity=0.72,
        )
        self.lev_ticks = []
        self.lev_tick_labs = []
        for k in (1, 2):
            x = LEV_XP + k * LEV_U
            self.lev_ticks.append(Line([x, LEV_YB - 0.11, 0], [x, LEV_YB + 0.11, 0],
                                       stroke_color=INK, stroke_width=2.2,
                                       stroke_opacity=0.75))
            self.lev_tick_labs.append(MathTex(str(k), font_size=22, color=MUTED)
                                      .move_to([x, LEV_YB - 0.34, 0]))
        self.lev_tick3 = Line(
            [LEV_XP + 3 * LEV_U, LEV_YB - 0.11, 0],
            [LEV_XP + 3 * LEV_U, LEV_YB + 0.11, 0],
            stroke_color=INK, stroke_width=2.2, stroke_opacity=0.75,
        )
        self.lev_tick3_lab = MathTex("3", font_size=22, color=MUTED).move_to(
            [LEV_XP + 3 * LEV_U, LEV_YB - 0.34, 0])
        self.zero_lab = MathTex("0", font_size=22, color=MUTED).move_to(
            [LEV_XP - 0.42, LEV_YB - 0.34, 0])
        self.tile_label = caption("tile", size=20, color=GOLD)
        self.tile_label.move_to([LEV_XP + LEV_U, -2.28, 0])
        self.frame = RoundedRectangle(
            width=2 * LEV_U + LEV_T + 0.22, height=LEV_T + 0.24,
            corner_radius=0.16, stroke_color=GOLD, stroke_width=2.4,
            fill_color=GOLD, fill_opacity=0.06,
        ).move_to([LEV_XP + LEV_U, LEV_WY, 0])
        for o in (self.beam, self.fulcrum, self.frame):
            self._reg(o, "backdrop")
        for o in (*self.lev_ticks, *self.lev_tick_labs, self.lev_tick3,
                  self.lev_tick3_lab, self.zero_lab, self.tile_label):
            self._reg(o)

        # Weight tokens 7, 18, 11 come from parking onto the lever arms.
        self.lev_sides = {c["exp"]: c["side"] for c in COL3_CELLS}
        self.lev_contribs = {}
        self.lev_rings = {}
        token_moves = []
        for i, c in enumerate(COL3_CELLS):
            m = int(c["exp"])
            target = NumberTile(m, size=LEV_T, state="exponent").move_to(
                [LEV_XP + int(c["level"]) * LEV_U, LEV_WY, 0])
            token_moves.append(Transform(self.tokens[m], target,
                                         path_arc=0.16 if i % 2 == 0 else -0.16))
            val = int(c["level"]) * SIGN[c["side"]] * int(c["exp"])
            col = MUTED if val == 0 else (BLUE if val > 0 else RIGHT_C)
            txt = MathTex(("+%d" % val) if val > 0 else str(val),
                          font_size=26, color=col).move_to(
                [LEV_XP + int(c["level"]) * LEV_U, -0.18, 0])
            self._reg(txt)
            self.lev_contribs[m] = txt

        self.meter_box = RoundedRectangle(
            width=2.15, height=0.95, corner_radius=0.16,
            stroke_color=GOLD, stroke_width=2.4, fill_color="#231C14",
            fill_opacity=0.90,
        ).move_to(LEV_METER)
        self.meter_title = caption("torque", size=24, color=GOLD, weight="BOLD")
        self.meter_title.move_to([LEV_METER[0], LEV_YB + 0.25, 0])
        self.meter_val = MathTex("+4", font_size=46, color=INK).move_to(
            [LEV_METER[0], LEV_YB - 0.14, 0])
        self.col3_lab = caption("column 3", size=24, color=GOLD, weight="BOLD")
        self.col3_lab.move_to([LEV_METER[0], -0.66, 0])
        self.meter_group = VGroup(self.meter_box, self.meter_title,
                                  self.meter_val, self.col3_lab)
        self._reg(self.meter_box, "backdrop")
        for o in (self.meter_title, self.meter_val, self.col3_lab):
            self._reg(o)

        # Morph the twos chip into the pivot marker at "twos".
        pivot_chip = FactorChip(2, TWOS, size=0.34, filled=True, text_color=INK)
        pivot_chip.move_to([LEV_XP, LEV_YB, 0])
        t_twos = self._cue("S22_L1d1", ["twos", "2s"], 0.34)
        self._play_at(
            max(self._now() + 0.02, t_twos - 0.04),
            Transform(twos_chip, pivot_chip),
            FadeOut(twos_lab),
            Create(self.beam), Create(self.fulcrum),
            *[Create(t) for t in self.lev_ticks],
            *[FadeIn(l) for l in self.lev_tick_labs],
            FadeIn(self.zero_lab),
            FadeIn(self.frame),
            *token_moves,
            run_time=0.55,
        )
        # The chip is the pivot now: re-register and remember it.
        self.pivot_chip = twos_chip
        for m in (7, 18, 11):
            self.ledger.move(m, "ladder:lever3")
            self.layer[m] = "exp"
        self._audit("lever: 7,18,11 on column 3",
                    on_screen_expected={7, 18, 11})

        # Side rims are built now that the tokens have landed.
        for c in COL3_CELLS:
            m = int(c["exp"])
            ring = SurroundingRectangle(
                self.tokens[m], buff=0.07, corner_radius=0.10,
                stroke_color=BLUE if c["side"] == "L" else RIGHT_C,
                stroke_width=2.2, stroke_opacity=0.95,
            )
            self._reg(ring, "backdrop")
            self.lev_rings[m] = ring

        # Rings, contributions, tile caption, meter appear as the lever forms.
        self._play_at(
            max(self._now() + 0.02, self._now() + 0.02),
            *[FadeIn(self.lev_rings[m]) for m in (7, 18, 11)],
            *[FadeIn(self.lev_contribs[m]) for m in (7, 18, 11)],
            FadeIn(self.tile_label, shift=UP * 0.04),
            run_time=0.26,
        )
        t_lever = self._cue("S22_L1d1", ["lever"], 0.74)
        self._play_at(
            max(self._now() + 0.02, t_lever - 0.10),
            FadeIn(self.meter_box, scale=0.90),
            FadeIn(self.meter_title), FadeIn(self.meter_val, scale=0.80),
            FadeIn(self.col3_lab, shift=UP * 0.04),
            run_time=0.34,
        )

        # ---- L1d2: slide the tile up one level; meter stays +4
        slid_targets = []
        for i, c in enumerate(COL3_CELLS):
            m = int(c["exp"])
            target = NumberTile(m, size=LEV_T, state="exponent").move_to(
                [LEV_XP + (int(c["level"]) + 1) * LEV_U, LEV_WY, 0])
            slid_targets.append(Transform(self.tokens[m], target,
                                          path_arc=0.10 if i % 2 == 0 else -0.10))
        slid_contribs = []
        for idx, c in enumerate(COL3_CELLS):
            m = int(c["exp"])
            v = int(COL3["slid_contributions"][idx])
            col = MUTED if v == 0 else (BLUE if v > 0 else RIGHT_C)
            target = MathTex(("+%d" % v) if v > 0 else str(v),
                             font_size=26, color=col).move_to(
                [LEV_XP + (int(c["level"]) + 1) * LEV_U, -0.18, 0])
            slid_contribs.append(Transform(self.lev_contribs[m], target))
        t_slide = max(self._now() + 0.02, SEG["S22_L1d2"]["start"] + 0.02)
        self._play_at(
            t_slide,
            *slid_targets,
            *slid_contribs,
            self.frame.animate.shift(RIGHT * LEV_U),
            self.tile_label.animate.shift(RIGHT * LEV_U),
            *[self.lev_rings[m].animate.shift(RIGHT * LEV_U) for m in (7, 18, 11)],
            Create(self.lev_tick3),
            FadeIn(self.lev_tick3_lab),
            run_time=0.82,
        )
        self._audit("lever slid: meter stays +4",
                    on_screen_expected={7, 18, 11})

        t_weights = self._cue("S22_L1d2", ["weights", "weight"], 0.72)
        self._play_at(
            max(self._now() + 0.02, t_weights - 0.06),
            self._bump(self.meter_val, 1.14),
            self._bump(self.meter_box, 1.05),
            *[self._bump(self.tokens[m], 1.08) for m in (7, 18, 11)],
            *[self._bump(self.lev_contribs[m], 1.10) for m in (7, 18, 11)],
            run_time=0.36,
        )

        # ---- L1e: "without changing the balance." — the meter is unchanged
        self.unchanged = caption("unchanged  ✓", size=26, color=GREEN, weight="BOLD")
        self.unchanged.move_to([LEV_METER[0], -2.32, 0])
        self._reg(self.unchanged)
        t_change = self._cue("S22_L1e", ["changing", "change"], 0.30)
        self._play_at(
            max(self._now() + 0.02, t_change - 0.06),
            FadeIn(self.unchanged, shift=UP * 0.05),
            self._bump(self.meter_group, 1.07),
            run_time=0.40,
        )
        t_balance = self._cue("S22_L1e", ["balance"], 0.80)
        self._play_at(
            max(self._now() + 0.02, t_balance - 0.06),
            self._bump(self.meter_val, 1.16),
            self._bump(self.unchanged, 1.12),
            run_time=0.38,
        )

    # --------------------------------------------------- beat 2: list vs recipe
    def _beat2(self):
        t_start = SEG["S22_L2a"]["start"]
        # Clear beat 1 and park the three lever tokens again.
        beat1_objs = [*self.tallies, self.pivot_chip, self.beam, self.fulcrum,
                      *self.lev_ticks, *self.lev_tick_labs, self.lev_tick3,
                      self.lev_tick3_lab, self.zero_lab, self.frame,
                      self.tile_label, self.meter_box, self.meter_title,
                      self.meter_val, self.col3_lab, self.unchanged,
                      *self.lev_rings.values(), *self.lev_contribs.values()]
        back_to_park = []
        for m in (7, 18, 11):
            target = NumberTile(m, size=EQ_EXP_T, state="exponent").move_to(
                self._parking_pos(m))
            back_to_park.append(Transform(self.tokens[m], target,
                                          path_arc=0.12 if m != 18 else -0.12))
        self._play_at(
            max(self._now() + 0.02, t_start),
            *[FadeOut(o) for o in beat1_objs],
            *back_to_park,
            run_time=0.42,
        )
        for m in (7, 18, 11):
            self.ledger.move(m, "board")
        self._audit("after beat 1: all tokens parked", on_screen_expected=set())

        # ---- range bar (S20 split)
        left_w = (BAR_SPLIT - BAR_GAP / 2) - BAR_XL
        right_w = BAR_XR - (BAR_SPLIT + BAR_GAP / 2)
        left_cx = BAR_XL + left_w / 2
        right_cx = (BAR_SPLIT + BAR_GAP / 2) + right_w / 2
        self.outline_l = RoundedRectangle(
            width=left_w, height=BAR_H, corner_radius=0.08,
            stroke_color=BLUE, stroke_width=2.2, fill_opacity=0.0,
        ).move_to([left_cx, BAR_Y, 0])
        self.outline_r = RoundedRectangle(
            width=right_w, height=BAR_H, corner_radius=0.08,
            stroke_color=GREEN, stroke_width=2.2, fill_opacity=0.0,
        ).move_to([right_cx, BAR_Y, 0])
        self.fill_l = RoundedRectangle(
            width=left_w - 0.06, height=BAR_H - 0.06, corner_radius=0.07,
            stroke_width=0, fill_color=BLUE, fill_opacity=0.26,
        ).move_to([left_cx, BAR_Y, 0])
        self.fill_r = RoundedRectangle(
            width=right_w - 0.06, height=BAR_H - 0.06, corner_radius=0.07,
            stroke_width=0, fill_color=GREEN, fill_opacity=0.26,
        ).move_to([right_cx, BAR_Y, 0])
        self.boundary_tick = Line(
            [BAR_SPLIT, BAR_Y - 0.38, 0], [BAR_SPLIT, BAR_Y + 0.38, 0],
            stroke_color=GOLD, stroke_width=2.8,
        )
        self.boundary_lab = MathTex(str(BOUNDARY), font_size=34, color=GOLD)
        self.boundary_lab.move_to([BAR_SPLIT, BAR_Y + 0.66, 0])
        self.range_l = MathTex(f"{MIN_N} \\le n \\le {MAX_SMALL}",
                               font_size=32, color=BLUE)
        self.range_l.move_to([left_cx, BAR_Y - 0.52, 0])
        self.range_r = MathTex(f"n \\ge {BOUNDARY}", font_size=32, color=GREEN)
        self.range_r.move_to([right_cx, BAR_Y - 0.52, 0])
        self.label_l = VGroup(
            caption(f"{CERT_COUNT} checked certificates", size=27, color=BLUE,
                    weight="BOLD"),
            caption("(earlier method)", size=22, color=MUTED),
        ).arrange(DOWN, buff=0.13).move_to([left_cx, BAR_Y - 1.28, 0])
        self.label_r = VGroup(
            caption("the construction,", size=26, color=GREEN, weight="BOLD"),
            VGroup(
                caption("proved for all ", size=24, color=GREEN),
                MathTex(f"n \\ge {BOUNDARY}", font_size=29, color=GREEN),
            ).arrange(RIGHT, buff=0.12),
        ).arrange(DOWN, buff=0.13).move_to([right_cx, BAR_Y - 1.28, 0])
        for o in (self.outline_l, self.outline_r, self.fill_l, self.fill_r,
                  self.boundary_tick):
            self._reg(o, "backdrop")
        for o in (self.boundary_lab, self.range_l, self.range_r,
                  self.label_l, self.label_r):
            self._reg(o)

        # ---- stack of certificates (left) and single construction (right)
        self.stack_cards = []
        rng = np.random.default_rng(22)
        for i in range(9):
            y = 0.42 + i * 0.12
            dx = float(rng.uniform(-0.07, 0.07))
            rot = float(rng.uniform(-0.05, 0.05))
            rect = RoundedRectangle(
                width=1.36, height=0.58, corner_radius=0.09,
                stroke_color=BLUE, stroke_width=2.0, fill_color="#18242B",
                fill_opacity=0.96,
            )
            ring = Circle(radius=0.105, stroke_color=GREEN, stroke_width=1.8,
                          fill_color="#17251B", fill_opacity=0.95)
            ring.move_to([-0.46, 0.0, 0])
            tick = check_path(center=ring.get_center(), scale=0.075,
                              color=GREEN, stroke_width=2.6)
            h1 = Line([-0.22, 0.07, 0], [0.48, 0.07, 0],
                      stroke_color=HAIR, stroke_width=1.6)
            h2 = Line([-0.22, -0.08, 0], [0.28, -0.08, 0],
                      stroke_color=HAIR, stroke_width=1.6)
            card = VGroup(rect, ring, tick, h1, h2)
            card.move_to([left_cx + dx, y, 0])
            card.rotate(rot)
            self._reg(card)
            self.stack_cards.append(card)
        self.header_stack = caption(f"{CERT_COUNT} certificates", size=32,
                                    color=BLUE, weight="BOLD")
        self.header_stack.move_to([left_cx, 2.42, 0])
        self._reg(self.header_stack)

        sc_rect = RoundedRectangle(
            width=1.75, height=1.15, corner_radius=0.14,
            stroke_color=GREEN, stroke_width=2.6, fill_color="#18251C",
            fill_opacity=0.95,
        ).move_to([right_cx, 1.24, 0])
        sc_one = MathTex("1", font_size=56, color=GOLD)
        sc_rec = caption("recipe", size=22, color=GREEN)
        sc_inner = VGroup(sc_one, sc_rec).arrange(DOWN, buff=0.08).move_to(
            [right_cx, 1.28, 0])
        sc_ring = Circle(radius=0.14, stroke_color=GREEN, stroke_width=2.4,
                         fill_color="#17251B", fill_opacity=0.95).move_to(
            [right_cx + 0.58, 1.64, 0])
        sc_tick = check_path(center=sc_ring.get_center(), scale=0.10,
                             color=GREEN, stroke_width=3.6)
        self.single_card = VGroup(sc_rect, sc_inner, sc_ring, sc_tick)
        self._reg(self.single_card)
        self.header_single = caption("one construction", size=32, color=GREEN,
                                     weight="BOLD")
        self.header_single.move_to([right_cx, 2.42, 0])
        self._reg(self.header_single)

        # ---- L2a: the two ranges appear as an outline + boundary 4096
        t_out = max(self._now() + 0.05, SEG["S22_L2a"]["start"] + 0.55)
        self._play_at(
            max(self._now() + 0.05, t_out),
            FadeIn(self.outline_l), FadeIn(self.outline_r),
            Create(self.boundary_tick),
            FadeIn(self.boundary_lab, shift=UP * 0.04),
            run_time=0.42,
        )

        # ---- L2b1: fill the lower range BLUE; certificates pile up
        t_b1 = SEG["S22_L2b1"]["start"]
        self._play_at(
            max(self._now() + 0.02, t_b1 + 0.02),
            FadeIn(self.fill_l),
            run_time=0.38,
        )
        t_pile = max(self._now() + 0.06, t_b1 + 0.22)
        self._play_at(
            t_pile,
            LaggedStart(
                *[FadeIn(c, scale=0.86, shift=UP * 0.05) for c in self.stack_cards],
                lag_ratio=0.12,
            ),
            run_time=1.02,
        )

        # ---- L2b2: "need thousands of individual solutions"
        t_thou = self._cue("S22_L2b2", ["thousands", "thousand"], 0.18)
        self._play_at(
            max(self._now() + 0.02, t_thou - 0.04),
            FadeIn(self.header_stack, scale=0.90),
            FadeIn(self.range_l, shift=UP * 0.04),
            FadeIn(self.label_l, shift=UP * 0.05),
            run_time=0.44,
        )
        t_sol = self._cue("S22_L2b2", ["solutions", "solution"], 0.64)
        self._play_at(
            max(self._now() + 0.02, t_sol - 0.04),
            self._bump(self.header_stack, 1.10),
            self._bump(self.label_l, 1.06),
            *[self._bump(c, 1.04) for c in self.stack_cards[-2:]],
            run_time=0.36,
        )

        # ---- L2b3: "before one recipe takes over?" — GREEN range + one recipe
        t_b3 = SEG["S22_L2b3"]["start"]
        self._play_at(
            max(self._now() + 0.02, t_b3 + 0.02),
            FadeIn(self.fill_r),
            FadeIn(self.single_card, scale=0.86),
            FadeIn(self.header_single, scale=0.92),
            FadeIn(self.range_r, shift=UP * 0.04),
            run_time=0.52,
        )
        t_recipe = self._cue("S22_L2b3", ["recipe"], 0.28)
        self._play_at(
            max(self._now() + 0.02, t_recipe - 0.04),
            self._bump(self.single_card, 1.07),
            self._bump(self.header_single, 1.08),
            run_time=0.36,
        )
        t_over = self._cue("S22_L2b3", ["over", "takes"], 0.72)
        self._play_at(
            max(self._now() + 0.02, t_over - 0.04),
            FadeIn(self.label_r, shift=UP * 0.05),
            run_time=0.40,
        )

        self.beat2_mobs = [
            self.outline_l, self.outline_r, self.fill_l, self.fill_r,
            self.boundary_tick, self.boundary_lab, self.range_l, self.range_r,
            self.label_l, self.label_r, self.header_stack, self.header_single,
            self.single_card, *self.stack_cards,
        ]
        self._audit("ranges: 4093 certificates beside one construction",
                    on_screen_expected=set())

    # ------------------------------------------------- beat 3: the question mark
    def _beat3(self):
        t3 = SEG["S22_L3a"]["start"]
        self.qmark = MathTex("?", font_size=110, color=GOLD).move_to(
            [BAR_SPLIT, -0.05, 0])
        self._reg(self.qmark)
        self._play_at(
            max(self._now() + 0.02, t3 + 0.05),
            FadeOut(self.boundary_tick),
            FadeOut(self.boundary_lab),
            *self._dim([o for o in self.beat2_mobs if o is not self.boundary_tick
                        and o is not self.boundary_lab], 0.42),
            FadeIn(self.qmark, scale=0.55, shift=UP * 0.05),
            run_time=0.55,
        )
        t_both = self._cue("S22_L3a", ["both"], 0.62)
        self._play_at(
            max(self._now() + 0.02, t_both - 0.06),
            self._bump(self.qmark, 1.12),
            run_time=0.40,
        )
        self._audit("boundary faded to a question mark", on_screen_expected=set())
        # scripted PAUSE 3 s is the gap after S22_L3a; hold the tableau silently
        self._wait_to(SEG["S22_L4a"]["start"])

    # ------------------------------------- beat 4: equation + balanced levers
    def _mini_lever(self, key: str, xp: float, unit: float):
        cells = sorted(
            (
                {"level": int(c["level"]), "exp": int(c["exp"]), "side": c["side"]}
                for c in DATA_CELLS[key]
            ),
            key=lambda c: c["level"],
        )
        max_level = max(c["level"] for c in cells)
        beam = Line(
            [xp - 0.22, LV_BEAM_Y, 0],
            [xp + max_level * unit + 0.30, LV_BEAM_Y, 0],
            stroke_color=INK, stroke_width=3.2, stroke_opacity=0.75,
        )
        fulcrum = Polygon(
            [xp - 0.19, LV_BEAM_Y - 0.02, 0],
            [xp + 0.19, LV_BEAM_Y - 0.02, 0],
            [xp, LV_BEAM_Y - 0.26, 0],
            stroke_color=INK, stroke_width=1.6, fill_color=INK, fill_opacity=0.65,
        )
        marks = []
        for k in range(1, max_level + 1):
            x = xp + k * unit
            marks.append(Line([x, LV_BEAM_Y - 0.08, 0], [x, LV_BEAM_Y + 0.08, 0],
                              stroke_color=MUTED, stroke_width=1.6))
        dots = []
        for c in cells:
            x = xp + c["level"] * unit
            r = min(0.16, max(0.09, 0.06 + 0.004 * c["exp"]))
            color = BLUE if c["side"] == "L" else RIGHT_C
            stem = Line([x, LV_BEAM_Y, 0], [x, LV_DOT_Y - r, 0],
                        stroke_color=HAIR, stroke_width=1.6)
            dot = Circle(radius=r, stroke_color=color, stroke_width=1.8,
                         fill_color=color, fill_opacity=0.85)
            dot.move_to([x, LV_DOT_Y, 0])
            dots.extend([stem, dot])
        t = int(torques[key])
        tcol = GOLD if t > 0 else (RIGHT_C if t < 0 else TWOS)
        title = caption(f"column {key}", size=24, color=INK, weight="BOLD")
        title.move_to([xp + max_level * unit / 2, -0.78, 0])
        tval = MathTex(("+%d" % t) if t > 0 else str(t), font_size=38, color=tcol)
        tval.move_to([xp + max_level * unit / 2, -2.18, 0])
        tlab = caption("torque", size=20, color=MUTED)
        tlab.move_to([xp + max_level * unit / 2, -2.50, 0])
        g = VGroup(beam, fulcrum, *marks, *dots, title, tval, tlab)
        self._reg(g)
        return g

    def _beat4(self):
        t4 = SEG["S22_L4a"]["start"]
        # ---- clear beat 2/3
        clear = [*self.beat2_mobs, self.qmark]
        self._play_at(
            max(self._now() + 0.02, t4),
            *[FadeOut(o) for o in clear],
            run_time=0.28,
        )

        # ---- return to the original equation; token 7 waits at the trace start
        self.eq_sign = MathTex("=", font_size=84, color=GOLD).move_to([0, 1.80, 0])
        self.left_label = side_label("LEFT", BLUE).move_to([-4.35, 3.10, 0])
        self.right_label = side_label("RIGHT", RIGHT_C).move_to([4.35, 3.10, 0])
        self.n11_badge = MathTex("n", "=", "11", font_size=44)
        self.n11_badge[0].set_color(BLUE)
        self.n11_badge[1].set_color(MUTED)
        self.n11_badge[2].set_color(GOLD)
        self.n11_badge.move_to([5.75, 3.55, 0])
        for o in (self.eq_sign, self.left_label, self.right_label, self.n11_badge):
            self._reg(o)

        moves = []
        for i, m in enumerate(sorted(set(range(1, N_NUMBERS + 1)) - {7})):
            if m in BASES:
                target = EQ_TARGETS[m]
            else:
                target = EQ_TARGETS[m]
            moves.append(Transform(self.tokens[m], target.copy(),
                                   path_arc=0.14 if i % 2 == 0 else -0.14))
        stage7 = NumberTile(7, size=EQ_EXP_T, state="exponent").move_to(STAGE7)
        self._play_at(
            max(self._now() + 0.04, t4 + 0.30),
            LaggedStart(*moves, lag_ratio=0.06),
            Transform(self.tokens[7], stage7),
            FadeIn(self.eq_sign, scale=1.15),
            FadeIn(self.left_label, shift=DOWN * 0.08),
            FadeIn(self.right_label, shift=DOWN * 0.08),
            FadeIn(self.n11_badge, shift=LEFT * 0.08),
            run_time=0.74,
        )
        for _b, _e in LHS + RHS:
            if int(_e) != 7:
                self.ledger.move(int(_e), f"badge:{int(_b)}")
        self._audit("equation assembled (7 at trace start)",
                    on_screen_expected=set(range(1, N_NUMBERS + 1)))

        # ---- trace 7 into 3^7
        self.trace_path = ArcBetweenPoints(STAGE7, POW7_EXP_POS, angle=0.50)
        self.trace7 = VGroup(*[
            Line(
                self.trace_path.point_from_proportion(i / 9 + 0.015),
                self.trace_path.point_from_proportion(min(1.0, i / 9 + 0.085)),
                stroke_color=GOLD, stroke_width=4.0, stroke_opacity=0.95,
            )
            for i in range(9)
        ])
        self._reg(self.trace7, "backdrop")
        t7 = self._cue("S22_L4a", ["seven", "7"], 0.64)
        self._play_at(
            max(self._now() + 0.02, t7 - 0.10),
            FadeIn(self.trace7),
            run_time=0.22,
        )
        self._play_at(
            max(self._now() + 0.02, t7),
            MoveAlongPath(self.tokens[7], self.trace_path),
            run_time=0.48,
        )
        self.ledger.move(7, "badge:3")
        self._audit("7 traced into 3^7", on_screen_expected=set(range(1, N_NUMBERS + 1)))

        self.ring37 = SurroundingRectangle(
            VGroup(self.tokens[3], self.tokens[7]), color=GOLD, buff=0.10,
            corner_radius=0.08, stroke_width=2.8,
        )
        self._reg(self.ring37, "backdrop")
        t_l4b = SEG["S22_L4b"]["start"]

        # ---- balanced levers underneath (+4, -4, 0; total 0)
        self.mini_levers = []
        specs = [("3", -5.90, 0.62), ("5", -1.90, 0.62), ("1", 1.55, 0.50)]
        for key, xp, unit in specs:
            self.mini_levers.append(self._mini_lever(key, xp, unit))

        # grand meter: +4 + (-4) + 0 = 0
        t3, t5, t1 = (int(torques[k]) for k in ("3", "5", "1"))
        tot = int(N11["total_torque"])
        parts = []
        for val, col in ((t3, GOLD), (t5, RIGHT_C), (t1, MUTED)):
            s = ("+%d" % val) if val > 0 else str(val)
            if val < 0:
                s = f"({s})"
            parts.append(MathTex(s, font_size=36, color=col))
            if val != t1:
                parts.append(MathTex("+", font_size=36, color=MUTED))
        parts.append(MathTex("=", font_size=36, color=MUTED))
        parts.append(MathTex(str(tot), font_size=36, color=INK))
        self.grand_box = RoundedRectangle(
            width=4.55, height=0.62, corner_radius=0.31,
            stroke_color=GREEN, stroke_width=2.0, fill_color="#18251C",
            fill_opacity=0.92,
        ).move_to([-0.35, -3.25, 0])
        self.grand_expr = VGroup(*parts).arrange(RIGHT, buff=0.16)
        self.grand_expr.move_to([-0.55, -3.25, 0])
        self.grand_ring = Circle(radius=0.19, stroke_color=GREEN, stroke_width=2.6,
                                 fill_color="#17251B", fill_opacity=0.95).move_to(
            [1.35, -3.25, 0])
        self.grand_tick = check_path(center=self.grand_ring.get_center(), scale=0.13,
                                     color=GREEN, stroke_width=4.0)
        self._reg(self.grand_box, "backdrop")
        self._reg(self.grand_expr)
        self._reg(self.grand_ring)
        self._reg(self.grand_tick)

        self._play_at(
            max(self._now() + 0.02, t_l4b),
            FadeOut(self.trace7),
            FadeIn(self.ring37, scale=0.90),
            self._bump(self.tokens[3], 1.10),
            self._bump(self.tokens[7], 1.10),
            LaggedStart(*[FadeIn(g, shift=UP * 0.05) for g in self.mini_levers],
                        lag_ratio=0.22),
            run_time=0.62,
        )
        self._audit("balanced levers beneath the equation",
                    on_screen_expected=set(range(1, N_NUMBERS + 1)))

        t_left = self._cue("S22_L4b", ["left"], 0.50)
        self._play_at(
            max(self._now() + 0.02, t_left - 0.06),
            FadeIn(self.grand_box, scale=0.92),
            FadeIn(self.grand_expr, scale=0.90),
            FadeIn(self.grand_ring, scale=0.80),
            Create(self.grand_tick),
            run_time=0.40,
        )
        self._play_at(
            max(self._now() + 0.02, min(self._now() + 0.28, TOTAL - 1.2)),
            self._bump(self.grand_expr, 1.06),
            self._bump(self.grand_ring, 1.12),
            self._bump(self.ring37, 1.06),
            run_time=0.36,
        )
        self._audit("final tableau: equation + balanced levers",
                    on_screen_expected=set(range(1, N_NUMBERS + 1)))
        self._write_audit()

        # scripted PAUSE 4 s is the silence; fade during its last ~0.65 s
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.70))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)


if __name__ == "__main__":
    pass
