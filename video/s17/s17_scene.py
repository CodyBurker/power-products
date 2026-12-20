#!/usr/bin/env python3
"""S17 preview: "Notes and change" (revised 22-scene script, 17:59-18:50).

The n = 22 close-up on the verified Lean literal data_n22.json
(exp/example-coins @ a12a6ee), following the four revised S17 rows of
research/beautiful/EXPLAINER_SCRIPT.md:

  L1  the n = 48 leftover R0 = 145 is parked greyed in a corner ("later"); the
      n = 22 board appears (22 bases in six odd-part columns + 22 exponent
      tokens in three triples, five crumbs and a bank of two coins); the three
      triple meters read +8, -8, +8 and the crumbs +26 -> R0 = 34;
  L2  banknotes "8" above the three triples; one flip moves the total by
      2*Delta = 16; the two plus-side notes flip (triples 0 and 2, chips change
      sides physically) -> meters -8, -8, -8; 34 - 2*16 = 2;
  L3  the bank opens: coin 27-33 re-orders to (27 R, 29 L, 31 L, 33 R), -8;
      coin 35-41 to (39 R, 35 L, 41 L, 37 R), +6; the global meter swings
      2 -> -6 -> 0; 2 - 8 + 6 = 0; 3 s pause;
  L4  the ChangeTable 2 = 8 - 6, 4 = 10 - 6, 6 = 6, 8 = 8, plus "10s", row
      "2 = 8 - 6" highlighted (pulsed on row 4 for "four ... ten minus six",
      then back to row 2).

All integers come from data/s17_data.json (computed by video/s17/make_data.py
from the verified Lean literals).  Every number 1..44 is one physical token
tracked by the shared video/tile_invariants.TileLedger; tokens that change
role/side physically move with Transform, never a FadeIn duplicate.  Paint
order is enforced explicitly with z_index every frame (glows/panels behind
bases behind exponents behind annotations).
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
    TorqueMeter, check_path, caption,
)
from tile_invariants import TileConservationError, TileLedger, check_tile_conservation  # noqa: E402

BROWN = "#A0703C"   # crumb colour from MANIM_PLAN.md §0

TIMING_PATH = Path(os.environ.get("S17_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s17/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s17_data.json"
DATA = json.loads(DATA_PATH.read_text())

N = int(DATA["n"])
N_NUM = int(DATA["N"])
if (N, N_NUM) != (22, 44):
    raise SystemExit("S17 expects the n = 22 board (1..44)")

DELTA = int(DATA["Delta"])
if DELTA != 8:
    raise SystemExit(f"unexpected Delta: {DELTA}")
BASES = [int(m) for m in DATA["bases"]]
EXPS = [int(m) for m in DATA["exponents"]]
if sorted(BASES + EXPS) != list(range(1, N_NUM + 1)) or len(BASES) != 22:
    raise SystemExit("n = 22 tokens are not a permutation of 1..44")
if sorted(BASES) != sorted(int(b) for b, _ in json.loads(
        (ROOT / "research/beautiful/explainer/data_n22.json").read_text())["lhs"]
        + json.loads((ROOT / "research/beautiful/explainer/data_n22.json").read_text())["rhs"]):
    raise SystemExit("bases disagree with verified data_n22.json")

COLUMNS = {int(k): v for k, v in DATA["columns"].items()}
BOARD_KEYS = sorted(COLUMNS)
TRIPLES = DATA["triples"]
CRUMBS = DATA["crumbs"]
COINS = DATA["coins"]
TABLE = DATA["change_table"]
R0 = int(DATA["R0"])
NOTES = int(DATA["notes"])
LEFTOVER = int(DATA["leftover"])
FLIP_DELTA = int(DATA["flip_delta"])
CRUMB_TOTAL = int(DATA["crumb_total"])
PAY_SUM = [int(x) for x in DATA["pay_sum"]]
N48_R0 = int(DATA["n48_r0"])
N48_N = int(DATA["n48"])
COIN_MAGS = [int(x) for x in DATA["coin_cycle"]["magnitudes"]]
MIN_COIN = int(DATA["coin_cycle"]["min_coin"])

if [t["before_torque"] for t in TRIPLES] != [DELTA, -DELTA, DELTA]:
    raise SystemExit("unexpected pre-note triple torques")
if [t["after_torque"] for t in TRIPLES] != [-DELTA, -DELTA, -DELTA]:
    raise SystemExit("unexpected post-note triple torques")
if [t["needs_note"] for t in TRIPLES] != [True, False, True]:
    raise SystemExit("unexpected note usage")
if sum(t["before_torque"] for t in TRIPLES) + CRUMB_TOTAL != R0:
    raise SystemExit("R0 arithmetic mismatch")
if R0 - NOTES * FLIP_DELTA != LEFTOVER:
    raise SystemExit("note remainder mismatch")
if [c["torque"] for c in COINS] != [-8, 6]:
    raise SystemExit("unexpected coin torques")
if LEFTOVER + sum(c["torque"] for c in COINS) != 0:
    raise SystemExit("coins do not pay the leftover")
if [r["value"] for r in TABLE] != [2, 4, 6, 8]:
    raise SystemExit("unexpected change table values")

# ---- geometry ----------------------------------------------------------------
# left: n = 22 base board (six odd-part columns)
BOARD_TILE = 0.48
BOARD_Y0 = -2.86
BOARD_DY = 0.56
BOARD_X0 = -6.50
BOARD_DX = 0.68
BOARD_PANEL_C = np.array([-4.80, -1.25, 0.0])
BOARD_PANEL_W, BOARD_PANEL_H = 4.16, 4.42

# centre-top: three triple cards (3 chips at levels 0,1,2)
TRIPLE_XS = [-1.55, 0.00, 1.55]
TRIPLE_YS = [0.25, 0.80, 1.35]
TRIPLE_SIZE = 0.46
TRIPLE_FRAME_W, TRIPLE_FRAME_H, TRIPLE_FRAME_CY = 1.00, 1.82, 0.80
TRIPLE_METER_Y = -0.92
TRIPLE_BANKNOTE_Y = 2.02

# right-top: crumbs
CRUMB_X0, CRUMB_DX, CRUMB_Y = 3.45, 0.54, 1.24
CRUMB_SIZE = 0.38
CRUMB_CAPTION_Y = 1.76
CRUMB_METER_C = np.array([4.53, 0.28, 0.0])

# bottom-centre: two coins (4 chips at levels 0..3), bank box around them
COIN_XS = [-0.20, 1.90]
COIN_YS = [-3.16, -2.76, -2.36, -1.96]
COIN_SIZE = 0.36
COIN_FRAME_W, COIN_FRAME_H, COIN_FRAME_CY = 0.88, 1.72, -2.56
COIN_METER_DX = 1.02
COIN_METER_Y = -2.56
BANK_C = np.array([0.85, -2.50, 0.0])
BANK_W, BANK_H = 3.06, 2.10

# global leftover meter (top right) and equation chain (top centre)
GLOBAL_METER_C = np.array([6.12, 2.50, 0.0])
E1_POS = np.array([-1.45, 2.55, 0.0])
E2_POS = np.array([1.10, 2.55, 0.0])
E3_POS = np.array([4.02, 2.55, 0.0])

# small "one flip" card in the bottom-left pocket
POCKET_C = np.array([-1.66, -2.48, 0.0])
POCKET_W, POCKET_H = 1.74, 1.66

# change table (bottom right)
TABLE_C = np.array([5.09, -2.48, 0.0])
TABLE_W, TABLE_H = 2.78, 1.84


def board_pos(k: int, level: int):
    i = BOARD_KEYS.index(k)
    return np.array([BOARD_X0 + i * BOARD_DX, BOARD_Y0 + level * BOARD_DY, 0.0])


def triple_chip_pos(i: int, level: int):
    return np.array([TRIPLE_XS[i], TRIPLE_YS[level], 0.0])


def triple_meter_pos(i: int):
    return np.array([TRIPLE_XS[i], TRIPLE_METER_Y, 0.0])


def crumb_pos(idx: int):
    return np.array([CRUMB_X0 + idx * CRUMB_DX, CRUMB_Y, 0.0])


def coin_chip_pos(ci: int, level: int):
    return np.array([COIN_XS[ci], COIN_YS[level], 0.0])


def coin_meter_pos(ci: int):
    return np.array([COIN_XS[ci] + COIN_METER_DX, COIN_METER_Y, 0.0])


def bank_stack_pos(ci: int, level: int):
    return np.array([BANK_C[0] - 0.72 + 1.44 * ci, COIN_YS[level], 0.0])


Z_BACK = -4.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2
Z_BADGE = 1.6


def sym_range(values, pad: float = 1.30) -> tuple[int, int]:
    """Symmetric integer meter range covering the largest magnitude."""
    m = max(abs(int(v)) for v in values)
    top = int(np.ceil(m * pad / 4.0) * 4)
    if top < 4:
        top = 4
    return -top, top


class S17Preview(Scene):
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
        self._build_tableau()
        self._s_l1()
        self._s_l2()
        self._s_l3()
        self._s_l4()

        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.60)
        self._wait_to(TOTAL)
        drift = abs(self.clock - TOTAL)
        ok = drift <= 0.12
        print(
            f"[S17] timing check {'OK' if ok else 'DRIFT'}: "
            f"scene {self.clock:.3f}s, timeline={TOTAL:.3f}s, drift={drift:.3f}s"
        )
        self._write_audit(drift, ok)
        print(f"[S17] tile conservation checks passed: {len(self.audit_log)}")

    # ------------------------------------------------------------ infrastructure
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

    def _cue(self, seg_id: str, tokens, frac: float = 0.7) -> float:
        """Absolute time of the first spoken token in a segment (fallback: frac)."""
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
            print(f"[S17] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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

    def _reg(self, obj, layer: str = "annot"):
        lst = self.backdrops if layer == "backdrop" else self.annots
        if all(x is not obj for x in lst):
            lst.append(obj)
        obj.set_z_index(Z_BACK if layer == "backdrop" else Z_ANNOT, family=True)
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
            mob.set_z_index(Z_BASE if kind == "base" else Z_EXP, family=True)

    def _tile(self, m: int, state: str, size: float, pos, layer: str):
        t = NumberTile(m, size=size, state=state).move_to(pos)
        t.token_num = int(m)
        self.layer[int(m)] = layer
        self.tokens[int(m)] = t
        return t

    def _exp_tile(self, m: int, side: str, size: float, pos, cls="badge"):
        if cls == "crumb":
            t = CrumbDisc(str(m), side, size=size).move_to(pos)
        elif cls == "coin":
            t = CoinPiece(str(m), side, size=size).move_to(pos)
        else:
            t = ExpBadge(str(m), side, size=size).move_to(pos)
        t.token_num = int(m)
        self.layer[int(m)] = "exp"
        self.tokens[int(m)] = t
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
        expected = list(range(1, N_NUM + 1))
        missing = [n for n in expected if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(expected))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        b = sorted(n for n, r in self.role.items() if r == "base")
        e = sorted(n for n, r in self.role.items() if r == "exp")
        if b != BASES or e != EXPS:
            raise AssertionError(f"role mismatch at {tag}: base={b} exp={e}")
        self.audit_log.append({"tag": tag, "count": N_NUM, "ok": True,
                               "locations": dict(self.ledger.by_location())})
        print(f"[S17] tile OK ({tag}): {N_NUM} unique tokens | {self.ledger.summary()}")
        return locations

    def _write_audit(self, drift: float, ok: bool):
        out = {
            "ok": True,
            "scene": "S17",
            "n": N,
            "N": N_NUM,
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
        timing_check = {
            "scene_clock": round(self.clock, 4),
            "timeline": round(TOTAL, 4),
            "drift": round(drift, 4),
            "ok": bool(ok),
        }
        (HERE / "build/timing_check.json").write_text(
            json.dumps(timing_check, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("17  ·  NOTES AND CHANGE", size=25, color=MUTED)
        self.chapter.move_to([-6.72, 3.63, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        # start: n = 48 leftover, large, centre screen
        self.old_big = MathTex(rf"R_0 = {N48_R0}", font_size=88, color=INK)
        self.old_big.move_to([0.0, 1.55, 0.0])
        self.old_cap = caption(f"the leftover from the n = {N48_N} board", size=28, color=MUTED)
        self.old_cap.move_to([0.0, 0.72, 0.0])
        self._reg(self.old_big)
        self._reg(self.old_cap)
        # corner card target (small, greyed, "later")
        t_a = MathTex(rf"R_0 = {N48_R0}", font_size=26, color=DIM)
        t_b = caption(f"n = {N48_N} · later", size=16, color=DIM)
        self.old_card = VGroup(t_a, t_b).arrange(RIGHT, buff=0.14)
        self.old_card.move_to([-0.80, 3.55, 0.0])
        self._reg(self.old_card)
        self._play(FadeIn(self.chapter), FadeIn(self.old_big), FadeIn(self.old_cap),
                   run_time=0.42)

    # --------------------------------------------------------- build the tableau
    def _build_tableau(self):
        objs_back = []     # backdrops
        labels = []        # annotations
        tokens = []        # physical tokens (added via FadeIn later)

        # --- left: base board panel + column labels + 22 base tokens
        self.board_panel = RoundedRectangle(
            width=BOARD_PANEL_W, height=BOARD_PANEL_H, corner_radius=0.16,
            stroke_color=HAIR, stroke_width=1.8, fill_color="#1F1F1F",
            fill_opacity=0.55,
        ).move_to(BOARD_PANEL_C)
        self._reg(self.board_panel, "backdrop")
        objs_back.append(self.board_panel)
        self.board_title = caption(f"{len(BASES)} bases", size=22, color=BLUE,
                                   weight="BOLD").move_to([-4.80, 0.62, 0.0])
        self._reg(self.board_title)
        labels.append(self.board_title)
        for k in BOARD_KEYS:
            lab = MathTex(str(k), font_size=18, color=MUTED).move_to(
                [board_pos(k, 0)[0], -3.24, 0.0])
            self._reg(lab)
            labels.append(lab)
        self.base_tokens = []
        for k in BOARD_KEYS:
            for lvl, m in enumerate(COLUMNS[k]["cells"]):
                t = self._tile(int(m), "base", BOARD_TILE, board_pos(k, lvl), "base")
                self.role[int(m)] = "base"
                self.base_tokens.append(t)
                tokens.append(t)

        # --- centre: three triple frames, level digits, chips
        self.triple_frames = []
        self.triple_digits = []
        self.triple_meters = []
        for i, tr in enumerate(TRIPLES):
            fr = RoundedRectangle(
                width=TRIPLE_FRAME_W, height=TRIPLE_FRAME_H, corner_radius=0.14,
                stroke_color=DIM, stroke_width=1.8, fill_color="#1E1E1E",
                fill_opacity=0.55,
            ).move_to([TRIPLE_XS[i], TRIPLE_FRAME_CY, 0.0])
            self._reg(fr, "backdrop")
            self.triple_frames.append(fr)
            objs_back.append(fr)
            digs = VGroup()
            for lvl in range(3):
                d = MathTex(str(lvl), font_size=14, color=MUTED).move_to(
                    [TRIPLE_XS[i] - 0.37, TRIPLE_YS[lvl], 0.0])
                self._reg(d)
                digs.add(d)
            self.triple_digits.append(digs)
            labels.append(digs)
            for lvl, mem in enumerate(tr["before_notes_bottom_to_top"]):
                m = int(mem["exp"])
                t = self._exp_tile(m, str(mem["side"]), TRIPLE_SIZE,
                                   triple_chip_pos(i, lvl), cls="badge")
                self.role[m] = "exp"
                tokens.append(t)
            _vm, _vx = sym_range([int(x["before_torque"]) for x in TRIPLES]
                                 + [int(x["after_torque"]) for x in TRIPLES], 1.45)
            meter = TorqueMeter(int(tr["before_torque"]), vmin=_vm, vmax=_vx,
                                radius=0.38, label="", readout_fs=30).move_to(
                triple_meter_pos(i))
            self._reg(meter)
            self.triple_meters.append(meter)

        # --- right-top: crumbs
        self.crumb_tokens = []
        for idx, c in enumerate(CRUMBS):
            m = int(c["exp"])
            t = self._exp_tile(m, str(c["side"]), CRUMB_SIZE,
                               crumb_pos(idx), cls="crumb")
            self.role[m] = "exp"
            self.crumb_tokens.append(t)
            tokens.append(t)
        self.crumb_caption = caption("crumbs", size=22, color=GOLD, weight="BOLD")
        self.crumb_caption.move_to([4.53, CRUMB_CAPTION_Y, 0.0])
        self._reg(self.crumb_caption)
        labels.append(self.crumb_caption)
        _cv0, _cv1 = sym_range([CRUMB_TOTAL], 1.22)
        self.crumb_meter = TorqueMeter(CRUMB_TOTAL, vmin=_cv0, vmax=_cv1, radius=0.34,
                                       label="", readout_fs=30).move_to(CRUMB_METER_C)
        self._reg(self.crumb_meter)

        # --- bottom-centre: coin frames + neutral bank tokens
        self.coin_frames = []
        self.coin_digits = []
        self.coin_meters = []
        self.bank_tokens = []
        for ci, c in enumerate(COINS):
            fr = RoundedRectangle(
                width=COIN_FRAME_W, height=COIN_FRAME_H, corner_radius=0.13,
                stroke_color=DIM, stroke_width=1.8, fill_color="#1E1E1E",
                fill_opacity=0.55,
            ).move_to([COIN_XS[ci], COIN_FRAME_CY, 0.0])
            self._reg(fr, "backdrop")
            self.coin_frames.append(fr)
            objs_back.append(fr)
            digs = VGroup()
            for lvl in range(4):
                d = MathTex(str(lvl), font_size=13, color=MUTED).move_to(
                    [COIN_XS[ci] - 0.31, COIN_YS[lvl], 0.0])
                self._reg(d)
                digs.add(d)
            self.coin_digits.append(digs)
            labels.append(digs)
            # neutral exponent tokens in the bank (canonical torque-0 order)
            for lvl, m in enumerate(c["bank_bottom_to_top"]):
                m = int(m)
                t = self._tile(m, "exponent", COIN_SIZE, bank_stack_pos(ci, lvl), "exp")
                self.role[m] = "exp"
                self.bank_tokens.append(t)
                tokens.append(t)
            _mv0, _mv1 = sym_range([int(x["torque"]) for x in COINS], 1.45)
            meter = TorqueMeter(int(c["torque"]), vmin=_mv0, vmax=_mv1, radius=0.30,
                                label=str(c["label"]), label_fs=16,
                                readout_fs=26).move_to(coin_meter_pos(ci))
            self._reg(meter)
            self.coin_meters.append(meter)

        self.bank_box = RoundedRectangle(
            width=BANK_W, height=BANK_H, corner_radius=0.16,
            stroke_color=GOLD, stroke_width=2.4, fill_color="#221C15",
            fill_opacity=0.30,
        ).move_to(BANK_C)
        self._reg(self.bank_box, "backdrop")
        objs_back.append(self.bank_box)
        self.bank_label = caption(
            f"bank · coins {', '.join(str(x) for x in COIN_MAGS)}",
            size=19, color=GOLD, weight="BOLD",
        ).move_to([BANK_C[0], BANK_C[1] + BANK_H / 2 - 0.13, 0.0])
        self._reg(self.bank_label)
        labels.append(self.bank_label)
        # dark gap in the bank box's top border behind the label
        self.bank_plaque = Rectangle(
            width=self.bank_label.width + 0.24, height=0.30,
            stroke_width=0, fill_color=BG, fill_opacity=1.0,
        ).move_to(self.bank_label)
        self._reg(self.bank_plaque, "backdrop")
        objs_back.append(self.bank_plaque)

        # --- badge n = 22 (verified close-up)
        self.badge_pill = RoundedRectangle(
            width=4.22, height=0.52, corner_radius=0.26,
            stroke_color=GOLD, stroke_width=2.0, fill_color="#2A2118",
            fill_opacity=0.92,
        ).move_to([2.92, 3.55, 0.0])
        self.badge_txt = caption(f"n = {N} (verified close-up)", size=25,
                                 color=INK, weight="BOLD").move_to(self.badge_pill)
        self._reg(self.badge_pill, "backdrop")
        self._reg(self.badge_txt)
        self.badge = VGroup(self.badge_pill, self.badge_txt)

        # --- ledger starts at the exact initial n = 22 state
        self.ledger = TileLedger(range(1, N_NUM + 1))
        for i, tr in enumerate(TRIPLES):
            for mem in tr["before_notes_bottom_to_top"]:
                self.ledger.move(int(mem["exp"]), f"ladder:triple{i}")
        for c in CRUMBS:
            self.ledger.move(int(c["exp"]), "ladder:crumbs")
        for c in COINS:
            for m in c["bank_bottom_to_top"]:
                self.ledger.move(int(m), "ladder:bank")

        # save for the L1b reveal
        self.reveal_back = objs_back
        self.reveal_labels = labels
        self.reveal_tokens = tokens

        # equation chain (built now, added beat by beat)
        self.E1 = MathTex("R_0", "=", str(R0), font_size=44)
        self.E1[0].set_color(MUTED)
        self.E1[1].set_color(MUTED)
        self.E1[2].set_color(GOLD)
        self.E1.move_to(E1_POS)
        self._reg(self.E1)
        self.E2 = MathTex(str(R0), "-", str(NOTES), r"\times", str(FLIP_DELTA),
                          "=", str(LEFTOVER), font_size=40)
        for i in range(0, len(self.E2), 2):
            self.E2[i].set_color(INK)
        self.E2[1].set_color(MUTED)
        self.E2[3].set_color(MUTED)
        self.E2[5].set_color(MUTED)
        self.E2[6].set_color(GOLD)
        self.E2.move_to(E2_POS)
        self._reg(self.E2)
        e3_parts = [str(PAY_SUM[0])]
        e3_ops = []
        for _t in PAY_SUM[1:3]:
            e3_parts.extend(["-" if _t < 0 else "+", str(abs(_t))])
            e3_ops.append(_t)
        self.E3a = MathTex(*e3_parts, font_size=40)
        self.E3a[0].set_color(GOLD)
        for _i in range(1, len(e3_parts), 2):
            self.E3a[_i].set_color(MUTED)
        self.E3a.move_to(E3_POS)
        self.E3b = MathTex("=", str(PAY_SUM[3]), font_size=40)
        self.E3b[0].set_color(MUTED)
        self.E3b[1].set_color(GREEN)
        self.E3b.next_to(self.E3a, RIGHT, buff=0.14)
        # centre the full E3 equation at E3_POS
        full_e3 = VGroup(self.E3a, self.E3b)
        shift = E3_POS - full_e3.get_center()
        self.E3a.shift(shift)
        self.E3b.shift(shift)
        self._reg(self.E3a)
        self._reg(self.E3b)

        # global meter
        _gvals = [0, R0, R0 - FLIP_DELTA, LEFTOVER,
                  LEFTOVER + int(COINS[0]["torque"]), 0]
        _gv0, _gv1 = sym_range(_gvals, 1.16)
        self.global_meter = TorqueMeter(0, vmin=_gv0, vmax=_gv1, radius=0.50,
                                        label="leftover", label_fs=20,
                                        readout_fs=42).move_to(GLOBAL_METER_C)
        self._reg(self.global_meter)

        # banknote icons (initial plain "8", created when they enter)
        self.banknotes = []

    # -------------------------------------------------------------------- L1
    def _s_l1(self):
        # L1a: the n=48 leftover is the thing to adjust
        t_adj = self._cue("S17_L1a", ["adjust"], 0.55)
        self._play_at(max(self._now() + 0.02, t_adj - 0.06),
                      self._bump(self.old_big, 1.06), run_time=0.34)

        # L1b: smaller board first -> park n=48 card, bring in the n=22 tableau
        t_b = SEG["S17_L1b"]["start"] + 0.03
        self._play_at(t_b,
                      ReplacementTransform(self.old_big, self.old_card),
                      FadeOut(self.old_cap),
                      FadeIn(self.badge_pill, scale=0.92),
                      FadeIn(self.badge_txt),
                      *[FadeIn(o) for o in self.reveal_back],
                      *[FadeIn(o) for o in self.reveal_labels],
                      *[FadeIn(o) for o in self.reveal_tokens],
                      run_time=0.72)
        self._audit("open n=22 board")

        # L1c: 22 powers -> meters + crumbs + R0 = 34
        t_22 = self._cue("S17_L1c", ["22", "twenty-two"], 0.15)
        self._play_at(max(self._now() + 0.02, t_22 - 0.05),
                      self._bump(self.board_title, 1.08),
                      self._bump(self.board_panel, 1.012),
                      *[self._bump(t, 1.05) for t in self.base_tokens[:10]],
                      run_time=0.34)
        t_34 = self._cue("S17_L1c", ["34", "thirty-four"], 0.55)
        self._play_at(max(self._now() + 0.02, t_34 - 0.28),
                      *[FadeIn(m, scale=0.9) for m in self.triple_meters],
                      FadeIn(self.crumb_meter, scale=0.9),
                      FadeIn(self.global_meter, scale=0.9),
                      run_time=0.32)
        self._play_at(max(self._now() + 0.02, t_34 - 0.04),
                      FadeIn(self.E1, shift=UP * 0.04),
                      self.global_meter.anim_to(R0, 0.55),
                      *[self._bump(m, 1.05) for m in self.triple_meters],
                      self._bump(self.crumb_meter, 1.06),
                      run_time=0.54)
        t_cancel = self._cue("S17_L1c", ["cancel"], 0.85)
        self._play_at(max(self._now() + 0.02, t_cancel - 0.05),
                      self._bump(self.E1, 1.07),
                      self._bump(self.global_meter, 1.05), run_time=0.32)
        self._audit("leftover R0 = 34 shown")
        self._wait_to(SEG["S17_L2a"]["start"] - 0.05)

    # -------------------------------------------------------------------- L2
    def _make_banknote(self, pos, text=None, color=GOLD, fill="#231C14"):
        if text is None:
            text = str(DELTA)
        outer = RoundedRectangle(
            width=0.92, height=0.36, corner_radius=0.06,
            stroke_color=color, stroke_width=2.2,
            fill_color=fill, fill_opacity=0.96,
        ).move_to(pos)
        inner = RoundedRectangle(
            width=0.80, height=0.26, corner_radius=0.04,
            stroke_color=color, stroke_width=1.0, fill_opacity=0.0,
        ).move_to(pos).set_stroke(opacity=0.55)
        lab = MathTex(text, font_size=26, color=color).move_to(pos)
        return VGroup(outer, inner, lab)

    def _s_l2(self):
        # L2a: banknotes "8" appear above the three triples
        t_a = SEG["S17_L2a"]["start"] + 0.05
        sign_specs = []
        for _tr in TRIPLES:
            _t = int(_tr["before_torque"])
            sign_specs.append((f"+{_t}" if _t > 0 else str(_t),
                               BLUE if _t > 0 else RIGHT_C,
                               "#14303A" if _t > 0 else "#3A1B17"))
        notes = [self._make_banknote([TRIPLE_XS[i], TRIPLE_BANKNOTE_Y, 0.0],
                                     text=txt, color=col, fill=fill)
                 for i, (txt, col, fill) in enumerate(sign_specs)]
        for n in notes:
            self._reg(n)
        self.banknotes = notes
        for i, n in enumerate(notes):
            self._play_at(max(self._now() + 0.01, t_a + i * 0.16),
                          FadeIn(n, scale=0.86, shift=UP * 0.06),
                          run_time=0.30)

        # L2b: every triple has torque eight
        t_b = SEG["S17_L2b"]["start"] + 0.04
        self._play_at(max(self._now() + 0.02, t_b),
                      *[self._bump(m, 1.06) for m in self.triple_meters],
                      run_time=0.36)
        t_tr = self._cue("S17_L2b", ["triple"], 0.55)
        self._play_at(max(self._now() + 0.02, t_tr - 0.05),
                      *[self._bump(fr, 1.03) for fr in self.triple_frames],
                      *[self._bump(t, 1.06) for t in self.tokens.values()
                        if getattr(t, "token_num", None) in
                        {m["exp"] for tr in TRIPLES for m in tr["before_notes_bottom_to_top"]}],
                      run_time=0.34)
        t_eight = self._cue("S17_L2b", ["8", "eight"], 0.88)
        self._play_at(max(self._now() + 0.02, t_eight - 0.05),
                      *[self._bump(n, 1.08) for n in self.banknotes],
                      *[self._bump(m.readout, 1.12) for m in self.triple_meters],
                      run_time=0.32)

        # L2c: one flip moves the total by 2*Delta = 16 (pocket card)
        self.pocket_panel = RoundedRectangle(
            width=POCKET_W, height=POCKET_H, corner_radius=0.12,
            stroke_color=GOLD, stroke_width=1.8, fill_color="#221C15",
            fill_opacity=0.55,
        ).move_to(POCKET_C)
        self._reg(self.pocket_panel, "backdrop")
        self.pocket_title = caption("one flip", size=19, color=GOLD,
                                    weight="BOLD").move_to(
            [POCKET_C[0], POCKET_C[1] + 0.58, 0.0])
        self.pocket_l1 = MathTex(f"+{DELTA}", r"\to", str(-DELTA), font_size=30)
        self.pocket_l1[0].set_color(BLUE)
        self.pocket_l1[1].set_color(MUTED)
        self.pocket_l1[2].set_color(RIGHT_C)
        self.pocket_l1.move_to([POCKET_C[0], POCKET_C[1] + 0.20, 0.0])
        self.pocket_l2 = MathTex(str(-FLIP_DELTA), font_size=36, color=RIGHT_C)
        self.pocket_l2.move_to([POCKET_C[0], POCKET_C[1] - 0.28, 0.0])
        self.pocket_l3 = caption("to the total", size=17, color=MUTED)
        self.pocket_l3.move_to([POCKET_C[0], POCKET_C[1] - 0.62, 0.0])
        for o in (self.pocket_title, self.pocket_l1, self.pocket_l2, self.pocket_l3):
            self._reg(o)
        t_c = SEG["S17_L2c"]["start"] + 0.05
        self._play_at(max(self._now() + 0.02, t_c),
                      FadeIn(self.pocket_panel, scale=0.94),
                      FadeIn(self.pocket_title), FadeIn(self.pocket_l1),
                      run_time=0.34)
        t_en = self._cue("S17_L2c", ["16", "sixteen"], 0.85)
        self._play_at(max(self._now() + 0.02, t_en - 0.08),
                      FadeIn(self.pocket_l2, scale=0.85),
                      FadeIn(self.pocket_l3),
                      self._bump(self.pocket_l1, 1.06),
                      run_time=0.32)

        # L2d: flip as many as gets us closest to zero -> ring the two plus notes
        self.note_rings = []
        for i in (0, 2):
            ring = RoundedRectangle(
                width=1.08, height=0.52, corner_radius=0.12,
                stroke_color=GREEN, stroke_width=2.4, fill_color=GREEN,
                fill_opacity=0.10,
            ).move_to([TRIPLE_XS[i], TRIPLE_BANKNOTE_Y, 0.0])
            self._reg(ring, "backdrop")
            self.note_rings.append(ring)
        t_d = SEG["S17_L2d"]["start"] + 0.05
        t_flip = self._cue("S17_L2d", ["flip"], 0.25)
        self._play_at(max(self._now() + 0.02, t_flip - 0.06),
                      *[FadeIn(r, scale=0.9) for r in self.note_rings],
                      *[self._bump(notes[i], 1.07) for i in (0, 2)],
                      run_time=0.30)
        t_zero = self._cue("S17_L2d", ["zero"], 0.85)
        self._play_at(max(self._now() + 0.02, t_zero - 0.05),
                      self._bump(self.E1, 1.06),
                      self._bump(self.global_meter, 1.05), run_time=0.30)

        # L2e: "Thirty-four: two notes." -> rail pill
        self.notes_pill = RoundedRectangle(
            width=1.12, height=0.42, corner_radius=0.21,
            stroke_color=GREEN, stroke_width=2.0, fill_color="#18251C",
            fill_opacity=0.95,
        ).move_to([2.86, TRIPLE_BANKNOTE_Y, 0.0])
        self.notes_pill_txt = caption(f"{NOTES} notes", size=21, color=GREEN,
                                      weight="BOLD").move_to(self.notes_pill)
        self._reg(self.notes_pill, "backdrop")
        self._reg(self.notes_pill_txt)
        t_34 = self._cue("S17_L2e", ["34", "thirty-four"], 0.05)
        self._play_at(max(self._now() + 0.02, t_34),
                      self._bump(self.E1, 1.07),
                      self._bump(self.global_meter, 1.05), run_time=0.30)
        t_two = self._cue("S17_L2e", ["two"], 0.55)
        self._play_at(max(self._now() + 0.02, t_two - 0.05),
                      FadeIn(self.notes_pill, scale=0.86),
                      FadeIn(self.notes_pill_txt),
                      *[self._bump(notes[i], 1.07) for i in (0, 2)],
                      run_time=0.30)

        # L2f: the two plus-side notes flip: triples 0 and 2 go +8 -> -8
        flip_targets = {0: [], 2: []}
        for tri_i in (0, 2):
            tr = TRIPLES[tri_i]
            for lvl, mem in enumerate(tr["after_notes_bottom_to_top"]):
                m = int(mem["exp"])
                tgt = ExpBadge(str(m), str(mem["side"]), TRIPLE_SIZE).move_to(
                    triple_chip_pos(tri_i, lvl))
                flip_targets[tri_i].append(Transform(self.tokens[m], tgt, path_arc=0.18))

        neg_notes = {}
        for i in (0, 2):
            _after = int(TRIPLES[i]["after_torque"])
            neg = self._make_banknote([TRIPLE_XS[i], TRIPLE_BANKNOTE_Y, 0.0],
                                      text=str(_after), color=RIGHT_C,
                                      fill="#2E1A16")
            neg_notes[i] = neg

        t_f = SEG["S17_L2f"]["start"]
        # first flip
        self._play_at(max(self._now() + 0.02, t_f + 0.12),
                      Transform(self.banknotes[0], neg_notes[0]),
                      *flip_targets[0],
                      self.triple_meters[0].anim_to(-DELTA, 0.48),
                      self.global_meter.anim_to(R0 - FLIP_DELTA, 0.48),
                      self._bump(self.notes_pill, 1.07),
                      run_time=0.48)
        # second flip
        self._play_at(max(self._now() + 0.02, t_f + 0.76),
                      Transform(self.banknotes[2], neg_notes[2]),
                      *flip_targets[2],
                      self.triple_meters[2].anim_to(-DELTA, 0.48),
                      self.global_meter.anim_to(LEFTOVER, 0.48),
                      run_time=0.48)
        t_leaves = self._cue("S17_L2f", ["leaves"], 0.55)
        self._play_at(max(self._now() + 0.02, t_leaves - 0.06),
                      FadeIn(self.E2, shift=UP * 0.04),
                      self._bump(self.global_meter, 1.06),
                      run_time=0.34)
        t_last2 = self._cue("S17_L2f", ["2", "two"], 0.78)
        self._play_at(max(self._now() + 0.02, t_last2 - 0.05),
                      self._bump(self.E2, 1.07),
                      self._bump(self.global_meter, 1.05),
                      *[self._bump(m.readout, 1.10) for m in self.triple_meters],
                      run_time=0.30)
        self._audit("notes flipped triples 0 and 2")
        self._wait_to(SEG["S17_L3a"]["start"] - 0.05)

    # -------------------------------------------------------------------- L3
    def _s_l3(self):
        # L3a: two is smaller than any of our coins
        t_a = self._cue("S17_L3a", ["two"], 0.08)
        self._play_at(max(self._now() + 0.02, t_a),
                      self._bump(self.bank_box, 1.02),
                      self._bump(self.bank_label, 1.07),
                      *[self._bump(t, 1.06) for t in self.bank_tokens],
                      self._bump(self.global_meter, 1.05),
                      run_time=0.34)
        t_coins = self._cue("S17_L3a", ["coins"], 0.80)
        self._play_at(max(self._now() + 0.02, t_coins - 0.06),
                      self._bump(self.bank_label, 1.08),
                      run_time=0.30)

        # L3b: Are we stuck?
        t_b = self._cue("S17_L3b", ["stuck"], 0.60)
        self._play_at(max(self._now() + 0.02, t_b - 0.05),
                      self._bump(self.global_meter, 1.05),
                      self._bump(self.E2, 1.04), run_time=0.30)

        # L3c: bank opens; two coins re-order with side rims and meters
        t_open = SEG["S17_L3c"]["start"] + 0.02
        self._play_at(max(self._now() + 0.02, t_open),
                      FadeOut(self.bank_box), FadeOut(self.bank_label),
                      FadeOut(self.bank_plaque),
                      run_time=0.34)

        coin_targets = []
        for ci, c in enumerate(COINS):
            conv = []
            for lvl, mem in enumerate(c["final_bottom_to_top"]):
                m = int(mem["exp"])
                tgt = CoinPiece(str(m), str(mem["side"]), COIN_SIZE).move_to(
                    coin_chip_pos(ci, lvl))
                conv.append(Transform(self.tokens[m], tgt,
                                      path_arc=0.32 if (ci + lvl) % 2 == 0 else -0.32))
            coin_targets.append(conv)

        t_eight = self._cue("S17_L3c", ["eight"], 0.20)
        self._play_at(max(self._now() + 0.02, t_eight - 0.06),
                      *coin_targets[0], run_time=0.85)
        for m in [int(x["exp"]) for x in COINS[0]["final_bottom_to_top"]]:
            self.ledger.move(m, "ladder:coin3")
        t_m1 = max(self._now() + 0.02, t_eight + 0.95)
        self._play_at(t_m1,
                      FadeIn(self.coin_meters[0], scale=0.88),
                      *[self._bump(self.tokens[int(x["exp"])], 1.07)
                        for x in COINS[0]["final_bottom_to_top"]],
                      run_time=0.28)

        t_six = self._cue("S17_L3c", ["six"], 0.60)
        self._play_at(max(self._now() + 0.02, t_six - 0.06),
                      *coin_targets[1], run_time=0.85)
        for m in [int(x["exp"]) for x in COINS[1]["final_bottom_to_top"]]:
            self.ledger.move(m, "ladder:coin4")
        t_other = self._cue("S17_L3c", ["other"], 0.85)
        self._play_at(max(self._now() + 0.02, min(t_other - 0.06, self._now() + 0.95)),
                      FadeIn(self.coin_meters[1], scale=0.88),
                      *[self._bump(self.tokens[int(x["exp"])], 1.07)
                        for x in COINS[1]["final_bottom_to_top"]],
                      run_time=0.28)
        self._audit("bank opened: coins 27-33, 35-41")

        # L3d: "Two minus eight plus six." -> E3a and the global meter
        t_d = SEG["S17_L3d"]["start"] + 0.02
        self._play_at(max(self._now() + 0.02, t_d),
                      FadeIn(self.E3a, shift=UP * 0.04),
                      self._bump(self.E2, 1.04), run_time=0.32)
        t_8 = self._cue("S17_L3d", ["8"], 0.14)
        self._play_at(max(self._now() + 0.02, t_8 - 0.04),
                      self.global_meter.anim_to(LEFTOVER + COINS[0]["torque"], 0.50),
                      self._bump(self.coin_meters[0], 1.08),
                      run_time=0.50)
        t_6 = self._cue("S17_L3d", ["6"], 0.62)
        self._play_at(max(self._now() + 0.02, t_6 - 0.08),
                      self.global_meter.anim_to(0, 0.46),
                      self._bump(self.coin_meters[1], 1.08),
                      run_time=0.46)

        # L3e: "Zero." -> = 0, check pulse; then the scripted 3 s pause
        t_e = SEG["S17_L3e"]["start"]
        self._play_at(max(self._now() + 0.02, t_e - 0.02),
                      FadeIn(self.E3b, scale=0.85),
                      *[self._bump(m, 1.08) for m in self.triple_meters],
                      self._bump(self.crumb_meter, 1.06),
                      self._bump(self.global_meter, 1.08),
                      run_time=0.34)
        self._audit("coins paid: leftover zero")
        self._wait_to(SEG["S17_L4a"]["start"] - 0.05)

    # -------------------------------------------------------------------- L4
    def _s_l4(self):
        # ChangeTable
        self.table_panel = RoundedRectangle(
            width=TABLE_W, height=TABLE_H, corner_radius=0.14,
            stroke_color=SILVER, stroke_width=2.0, fill_color="#1F1F1F",
            fill_opacity=0.90,
        ).move_to(TABLE_C)
        self._reg(self.table_panel, "backdrop")
        self.table_title = caption("change", size=23, color=GOLD,
                                   weight="BOLD").move_to(
            [TABLE_C[0] - 0.55, TABLE_C[1] + 0.66, 0.0])
        self._reg(self.table_title)
        self.tens_pill = RoundedRectangle(
            width=0.78, height=0.34, corner_radius=0.17,
            stroke_color=GOLD, stroke_width=1.8, fill_color="#2A2118",
            fill_opacity=0.95,
        ).move_to([TABLE_C[0] + 0.86, TABLE_C[1] + 0.66, 0.0])
        self.tens_txt = caption(f"{max(COIN_MAGS)}s", size=20, color=GOLD, weight="BOLD").move_to(
            self.tens_pill)
        self._reg(self.tens_pill, "backdrop")
        self._reg(self.tens_txt)

        row_ys = [TABLE_C[1] + 0.26, TABLE_C[1] - 0.10,
                  TABLE_C[1] - 0.46, TABLE_C[1] - 0.82]
        self.table_rows = []
        for row, y in zip(TABLE, row_ys):
            m = MathTex(str(row["value"]), "=", *self._expr_parts(row["terms"]),
                        font_size=31)
            m.move_to([TABLE_C[0] - 0.05, y, 0.0])
            self._reg(m)
            self.table_rows.append(m)
        self.table_hi = RoundedRectangle(
            width=2.06, height=0.34, corner_radius=0.08,
            stroke_color=GREEN, stroke_width=2.0, fill_color="#18251C",
            fill_opacity=0.92,
        ).move_to([TABLE_C[0] - 0.05, row_ys[0], 0.0])
        self._reg(self.table_hi, "backdrop")
        self.row_ys = row_ys

        t_a = SEG["S17_L4a"]["start"] + 0.04
        self._play_at(max(self._now() + 0.02, t_a),
                      FadeIn(self.table_panel, scale=0.94),
                      FadeIn(self.table_title),
                      FadeIn(self.table_hi, scale=0.92),
                      *[FadeIn(r) for r in self.table_rows],
                      run_time=0.40)
        self._play_at(max(self._now() + 0.02, t_a + 0.42),
                      self._bump(self.table_rows[0], 1.08),
                      self._bump(self.table_hi, 1.05),
                      run_time=0.32)

        # L4b: "Use tens until you're down to a single digit."
        t_10 = self._cue("S17_L4b", ["10", "tens"], 0.05)
        self._play_at(max(self._now() + 0.02, t_10),
                      FadeIn(self.tens_pill, scale=0.85),
                      FadeIn(self.tens_txt),
                      run_time=0.30)
        self._play_at(max(self._now() + 0.02, t_10 + 0.28),
                      self._bump(self.tens_pill, 1.10),
                      self._bump(self.tens_txt, 1.10),
                      run_time=0.28)
        t_single = self._cue("S17_L4b", ["single"], 0.72)
        self._play_at(max(self._now() + 0.02, t_single - 0.05),
                      *[self._bump(r, 1.05) for r in self.table_rows],
                      run_time=0.32)

        # L4c: "Four, for instance, is ten minus six." -> highlight row 4
        t_4 = self._cue("S17_L4c", ["4", "four"], 0.05)
        self._play_at(max(self._now() + 0.02, t_4),
                      self.table_hi.animate.move_to(
                          [TABLE_C[0] - 0.05, self.row_ys[1], 0.0]),
                      self._bump(self.table_rows[1], 1.09),
                      run_time=0.34)
        t_10c = self._cue("S17_L4c", ["10", "ten"], 0.36)
        self._play_at(max(self._now() + 0.02, t_10c - 0.04),
                      self._bump(self.tens_pill, 1.10),
                      self._bump(self.tens_txt, 1.10),
                      self._bump(self.table_rows[1], 1.06),
                      run_time=0.30)
        # back to the highlighted row for the beat: 2 = 8 - 6
        t_6 = self._cue("S17_L4c", ["6", "six"], 0.75)
        self._play_at(max(self._now() + 0.02, t_6 + 0.36),
                      self.table_hi.animate.move_to(
                          [TABLE_C[0] - 0.05, self.row_ys[0], 0.0]),
                      self._bump(self.table_rows[0], 1.06),
                      run_time=0.30)
        self._audit("final tableau")
        self._wait_to(TOTAL - 0.78)

    @staticmethod
    def _expr_parts(terms):
        """Render [8, -6] as ['8', '-', '6'] and [6] as ['6']."""
        parts = []
        for i, t in enumerate(terms):
            if i == 0:
                parts.append(str(t))
            else:
                parts.extend(["-" if t < 0 else "+", str(abs(t))])
        return parts
