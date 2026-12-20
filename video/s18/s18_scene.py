#!/usr/bin/env python3
"""S18 preview: "An odd remainder" (revised 22-scene script, 18:50-20:10).

Continues the n = 48 story from S16/S17 (R0 = 145) and follows the five revised
S18 rows of research/beautiful/EXPLAINER_SCRIPT.md beat by beat:

  L1  "145" in large type; the moves are even only (+-24, +-6, +-8, +-10) ->
      red "odd != even"; 3 s pause.
  L2  the triple on column 23, shown at (35 R, 82 L, 47 R), meter -12,
      re-orders physically to (82, 35, 47): left-facing value
      0*82 + 1*35 + 2*47 = 129; "Odd."
  L3  final sides (82 L, 35 R, 47 R): meter -129; "145 + 12 - 129 = 28";
      "R1 = 28"; global leftover meter 145 -> 28.
  L4  the first plus-side banknote flips (triple 0: +12 -> -12): 28 - 24 = 4;
      coins 69-75 -> (69 R, 73 L, 71 L, 75 R), -10; 77-83 -> (81 R, 77 L,
      83 L, 79 R), +6; global meter 4 -> -6 -> 0; 3 s pause.
  L5  growth sketch (ILLUSTRATION): linear bill bound versus quadratic note
      growth; separate exact checks for flip capacity and coin supply from
      n = 4096 on.

All integers come from data/s18_data.json (computed by video/s18/make_data.py
from the verified Lean literals data_n48.json and the ILLUSTRATION room file).
Every number 1..96 is one physical token tracked by the shared
video/tile_invariants.TileLedger; tokens that change role/side physically
move with Transform, never a FadeIn duplicate.  Paint order is enforced
explicitly with z_index every frame (glows/panels < bases < exponents <
annotations < overlays).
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
from tile_invariants import TileConservationError, TileLedger  # noqa: E402

TIMING_PATH = Path(os.environ.get("S18_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s18/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s18_data.json"
DATA = json.loads(DATA_PATH.read_text())

N = int(DATA["n"])
NN = int(DATA["N"])
if (N, NN) != (48, 96):
    raise SystemExit("S18 expects the n = 48 board (1..96)")
DELTA = int(DATA["Delta"])
if DELTA != 12:
    raise SystemExit(f"unexpected Delta: {DELTA}")
BASES = [int(x) for x in DATA["bases"]]
EXPS = [int(x) for x in DATA["exponents"]]
if sorted(BASES + EXPS) != list(range(1, NN + 1)) or len(BASES) != 48:
    raise SystemExit("n = 48 tokens are not a permutation of 1..96")
GROUPS = {k: [int(x) for x in v] for k, v in DATA["groups"].items()}
_flat = [x for v in GROUPS.values() for x in v]
if sorted(_flat) != EXPS or len(_flat) != len(set(_flat)) or len(_flat) != 48:
    raise SystemExit("tile groups do not partition the exponents")

R0 = int(DATA["R0"])
R1 = int(DATA["R1"])
FLIP_DELTA = int(DATA["flip_delta"])
NOTES = int(DATA["notes"])
AFTER_NOTES = int(DATA["after_notes"])
if R0 != 145 or R1 != 28 or FLIP_DELTA != 24 or NOTES != 1 or AFTER_NOTES != 4:
    raise SystemExit("rule numbers disagree with the verified data")
if R0 + DELTA - int(DATA["triple5"]["left_facing_value"]) != R1:
    raise SystemExit("145 + 12 - 129 = 28 check failed")

TRIPLE5 = DATA["triple5"]
TRIPLE0 = DATA["triple0"]
COINS = DATA["coins"]
if [c["label"] for c in COINS] != ["69–75", "77–83", "85–91"]:
    raise SystemExit("unexpected coin blocks")
if [int(c["torque"]) for c in COINS] != [-10, 6, 0]:
    raise SystemExit("unexpected coin torques")
if AFTER_NOTES + int(COINS[0]["torque"]) + int(COINS[1]["torque"]) != 0:
    raise SystemExit("coins do not pay the remainder")
PARITY = DATA["parity"]
MOVES = [int(x) for x in PARITY["moves"]]
if MOVES != [24, 6, 8, 10] or not all(m % 2 == 0 for m in MOVES):
    raise SystemExit("parity moves are not the even set")
ROOM = DATA["room"]
ROOM_N = int(ROOM["n"])
ROOM_T = int(ROOM["T"])
ROOM_DELTA = int(ROOM["Delta"])
ROOM_COINS = int(ROOM["coins"])
GROWTH = ROOM["growth"]
if ROOM_N != 4096 or ROOM_T != 546 or ROOM_DELTA != 1092:
    raise SystemExit("unexpected n = 4096 room constants")

# ---- geometry ----------------------------------------------------------------
BADGE_C = [2.35, 3.60, 0.0]
GLOBAL_METER_C = np.array([6.02, 2.42, 0.0])

R0_BIG_POS = np.array([0.0, 0.75, 0.0])
R0_CORNER_POS = np.array([-5.20, 2.58, 0.0])

L1_X = 3.15
BANNER_POS = np.array([3.15, 0.05, 0.0])
ODDNE_POS = np.array([3.15, -0.98, 0.0])

COL23_CELL_X = -3.30
COL23_CHIP_X = -2.55
COL23_LEVEL_Y = [-1.42, -0.45, 0.52]
COL23_FRAME_C = np.array([-2.95, -0.45, 0.0])
COL23_FRAME_W, COL23_FRAME_H = 2.05, 3.05
COL23_TITLE_Y = 1.58
TRIPLE_BIG_METER_C = np.array([0.55, 0.35, 0.0])
TRIPLE_BIG_METER_R = 0.60
READOUT_POS = np.array([0.95, -1.78, 0.0])
LEFTVAL_CAP_POS = np.array([0.95, -1.30, 0.0])
ODDTAG_POS = np.array([3.00, -1.20, 0.0])
EQ3_POS = np.array([4.50, 1.55, 0.0])
R1_POS = np.array([4.50, 0.62, 0.0])

TRIPLE_XS = [-5.95, -4.53, -3.11, -1.69, -0.27, 1.15]
TRIPLE_LEVEL_Y = [0.92, 1.55, 2.18]
TRIPLE_CHIP_SIZE = 0.42
TRIPLE_CARD_CY = 1.55
TRIPLE_CARD_W, TRIPLE_CARD_H = 1.26, 1.95
TRIPLE_TORQUE_Y = 0.28
NOTE_Y = 2.95

COIN_XS = [-3.30, -0.45]
COIN_LEVEL_Y = [-2.85, -2.35, -1.85, -1.35]
COIN_CHIP_SIZE = 0.36
COIN_CARD_CY = -2.10
COIN_CARD_W, COIN_CARD_H = 0.94, 2.16
COIN_TITLE_Y = -0.82
COIN_METER_DX = 1.05
COIN_METER_Y = -2.10

EQ4_X = 4.45
EQ4_Y1, EQ4_Y2, EQ4_Y3 = 1.55, 0.75, -0.08

AX_O = np.array([-5.35, -2.55, 0.0])
AX_X_END = np.array([1.65, -2.55, 0.0])
AX_Y_END = np.array([-5.35, 1.95, 0.0])
CARD1_C = np.array([4.35, 1.02, 0.0])
CARD2_C = np.array([4.35, -0.98, 0.0])
CARD_W = 4.75

Z_BACK = -4.0
Z_PANEL = -3.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2
Z_OVERLAY = 1.45
Z_BADGE = 1.6


def sym_range(values, pad: float = 1.30) -> tuple[int, int]:
    m = max(abs(int(v)) for v in values)
    top = int(np.ceil(m * pad / 4.0) * 4)
    return -max(top, 4), max(top, 4)


def signed_tex(v: int) -> str:
    return f"+{v}" if v > 0 else str(v)


class S18Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.role = {}
        self.tokens = {}
        self.backdrops = []
        self.annots = []
        self.overlays = []
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._build_ledger()
        self._header()
        self._s_open()
        self._s_l1()
        self._s_l2()
        self._s_l3()
        self._s_l4()
        self._s_l5()

        # hold, then gentle fade
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.80))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.62)
        self._wait_to(TOTAL)
        drift = abs(self.clock - TOTAL)
        ok = drift <= 0.10
        print(
            f"[S18] timing check {'OK' if ok else 'DRIFT'}: "
            f"scene {self.clock:.3f}s, timeline={TOTAL:.3f}s, drift={drift:.3f}s"
        )
        self._write_audit(drift, ok)
        print(f"[S18] tile conservation checks passed: {len(self.audit_log)}")

    # ------------------------------------------------------------ infrastructure
    def _build_ledger(self):
        self.ledger = TileLedger(range(1, NN + 1))
        loc_map = {}
        for g, nums in GROUPS.items():
            loc = f"ladder:{g}"
            for m in nums:
                loc_map[m] = loc
        for b in BASES:
            loc_map[b] = "board"
        if sorted(loc_map) != list(range(1, NN + 1)):
            raise SystemExit("ledger plan does not cover 1..96")
        for m in range(1, NN + 1):
            self.ledger.move(m, loc_map[m])
            self.role[m] = "base" if loc_map[m] == "board" else "exp"
        self.ledger.check()

    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

    def _cue(self, seg_id: str, tokens, frac: float = 0.7, occ: int = 0) -> float:
        if isinstance(tokens, str):
            tokens = [tokens]
        wanted = {self._norm(t) for t in tokens}
        seg = SEG[seg_id]
        hits = [w for w in TIMING.get("word_times", {}).get(seg_id, [])
                if self._norm(w["w"]) in wanted]
        if len(hits) > occ:
            return float(seg["start"]) + float(hits[occ]["start"])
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
            print(f"[S18] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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
        if layer == "overlay":
            lst = self.overlays
            z = Z_OVERLAY
        elif layer == "backdrop":
            lst = self.backdrops
            z = Z_BACK
        elif layer == "panel":
            lst = self.backdrops
            z = Z_PANEL
        else:
            lst = self.annots
            z = Z_ANNOT
        if all(x is not obj for x in lst):
            lst.append(obj)
        obj.set_z_index(z, family=True)
        return obj

    def _enforce_paint_order(self):
        for m in self.backdrops:
            m.set_z_index(Z_BACK, family=True)
        for m in self.annots:
            m.set_z_index(Z_ANNOT, family=True)
        for m in self.overlays:
            m.set_z_index(Z_OVERLAY, family=True)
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

    def _exp_tile(self, m: int, side: str, size: float, pos, cls: str = "badge"):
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

    def _audit(self, tag: str, expected_tokens=()):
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
        expected = [int(x) for x in expected_tokens]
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
            raise AssertionError(f"role mismatch at {tag}")
        self.audit_log.append({"tag": tag, "ok": True, "live_tokens": len(expected),
                               "ledger_tokens": NN})
        print(f"[S18] tile OK ({tag}): {len(expected)} live tokens unique, "
              f"ledger {NN} | {self.ledger.summary()}")

    def _write_audit(self, drift: float, ok: bool):
        timing_check = {
            "scene_clock": round(self.clock, 4),
            "timeline": round(TOTAL, 4),
            "drift": round(drift, 4),
            "ok": bool(ok),
        }
        out = {
            "ok": True,
            "scene": "S18",
            "n": N,
            "N": NN,
            "timing": timing_check,
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": sorted(n for n, r in self.role.items() if r == "base"),
                "exp": sorted(n for n, r in self.role.items() if r == "exp"),
            },
            "groups": GROUPS,
            "display_values": {
                "R0": R0, "R1": R1, "Delta": DELTA, "flip_delta": FLIP_DELTA,
                "notes": NOTES, "after_notes": AFTER_NOTES,
                "moves": MOVES,
                "triple5_before_torque": int(TRIPLE5["before_torque"]),
                "triple5_left_value": int(TRIPLE5["left_facing_value"]),
                "triple5_final_torque": int(TRIPLE5["final_torque"]),
                "triple0_before": int(TRIPLE0["before_torque"]),
                "triple0_after": int(TRIPLE0["after_torque"]),
                "coins": [c["label"] for c in COINS],
                "coin_torques": [int(c["torque"]) for c in COINS],
                "room_n": ROOM_N, "room_T": ROOM_T, "room_Delta": ROOM_DELTA,
                "room_coins": ROOM_COINS,
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")
        (HERE / "build/timing_check.json").write_text(
            json.dumps(timing_check, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("18  ·  AN ODD REMAINDER", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)

        self.badge_pill = RoundedRectangle(
            width=4.15, height=0.50, corner_radius=0.25,
            stroke_color=GOLD, stroke_width=2.0, fill_color="#2A2118",
            fill_opacity=0.92,
        ).move_to(BADGE_C)
        self.badge_txt = caption("n = 48 (verified close-up)", size=24,
                                 color=INK, weight="BOLD").move_to(self.badge_pill)
        self._reg(self.badge_pill, "backdrop")
        self._reg(self.badge_txt)

        self.global_meter = TorqueMeter(
            R0, vmin=sym_range([R0])[0], vmax=sym_range([R0])[1], radius=0.50,
            label="leftover", label_fs=20, readout_fs=42,
        ).move_to(GLOBAL_METER_C)
        self._reg(self.global_meter)

        self._play(FadeIn(self.chapter), FadeIn(self.badge_pill, scale=0.94),
                   FadeIn(self.badge_txt), FadeIn(self.global_meter, scale=0.92),
                   run_time=0.42)

    # -------------------------------------------------------------------- open
    def _s_open(self):
        self.r0_big = MathTex("R_0", "=", str(R0), font_size=104)
        self.r0_big[0].set_color(MUTED)
        self.r0_big[1].set_color(MUTED)
        self.r0_big[2].set_color(GOLD)
        self.r0_big.move_to(R0_BIG_POS)
        self.r0_cap = caption("the leftover from the n = 48 board", size=28,
                              color=MUTED).move_to([0.0, -0.28, 0.0])
        self._reg(self.r0_big)
        self._reg(self.r0_cap)
        self._play(FadeIn(self.r0_big, scale=0.94), FadeIn(self.r0_cap),
                   run_time=0.42)
        self._audit("open R0 = 145")

    # -------------------------------------------------------------------- L1
    def _make_banknote(self, pos, text, color=GOLD, fill="#231C14"):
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

    def _make_coin_disc(self, value: int, pos, size: float = 0.52):
        disc = Circle(radius=size / 2, stroke_color=SILVER, stroke_width=2.6,
                      fill_color="#2A2A2A", fill_opacity=1.0).move_to(pos)
        ring = Circle(radius=size * 0.36, stroke_color=SILVER, stroke_width=1.2,
                      stroke_opacity=0.55).move_to(pos)
        lab = MathTex(str(value), font_size=28, color=SILVER).move_to(pos)
        if lab.height > size * 0.5:
            lab.scale(size * 0.5 / lab.height)
        return VGroup(disc, ring, lab)

    def _s_l1(self):
        # L1a: "Now try the same thing with a hundred and forty-five."
        t_a = SEG["S18_L1a"]["start"]
        self._play_at(max(self._now() + 0.02, t_a + 0.08),
                      self._bump(self.r0_big, 1.05),
                      self._bump(self.global_meter, 1.05), run_time=0.36)

        # L1b: "Every flip changes the total by twenty-four."
        t_b = SEG["S18_L1b"]["start"]
        self.r0_small = MathTex("R_0", "=", str(R0), font_size=84)
        self.r0_small[0].set_color(MUTED)
        self.r0_small[1].set_color(MUTED)
        self.r0_small[2].set_color(GOLD)
        self.r0_small.move_to([-4.30, 1.45, 0.0])
        self._reg(self.r0_small)
        self.note_pos = self._make_banknote([0.85, 2.30, 0.0], str(DELTA), GOLD)
        self.note_neg = self._make_banknote([2.65, 2.30, 0.0], f"-{DELTA}",
                                            RIGHT_C, "#2E1A16")
        self.flip_arrow = Arrow([1.42, 2.30, 0.0], [2.08, 2.30, 0.0], buff=0.04,
                                stroke_color=MUTED, stroke_width=2.2,
                                tip_length=0.14, max_tip_length_to_length_ratio=0.25)
        self.pm24 = MathTex(rf"\pm {FLIP_DELTA}", font_size=46, color=GOLD)
        self.pm24.move_to([4.20, 2.30, 0.0])
        self.flip_cap = caption("one flip", size=18, color=MUTED).move_to([2.28, 1.84, 0.0])
        for o in (self.note_pos, self.note_neg, self.flip_arrow, self.pm24,
                  self.flip_cap):
            self._reg(o)
        self._play_at(max(self._now() + 0.02, t_b + 0.03),
                      Transform(self.r0_big, self.r0_small),
                      FadeOut(self.r0_cap),
                      FadeIn(self.note_pos, scale=0.88, shift=UP * 0.05),
                      FadeIn(self.flip_arrow),
                      FadeIn(self.note_neg, scale=0.88, shift=UP * 0.05),
                      FadeIn(self.flip_cap),
                      run_time=0.46)
        t_24 = self._cue("S18_L1b", ["24"], 0.72)
        self._play_at(max(self._now() + 0.02, t_24 - 0.06),
                      FadeIn(self.pm24, scale=0.86),
                      self._bump(self.note_pos, 1.08),
                      self._bump(self.note_neg, 1.08),
                      run_time=0.32)

        # L1c: "The coins give us six, eight or ten."
        t_c = SEG["S18_L1c"]["start"]
        mags = [int(x) for x in DATA["coin_cycle"]["magnitudes"]]
        if mags != [6, 8, 10]:
            raise SystemExit("unexpected coin magnitudes")
        self.coin_discs = []
        for i, v in enumerate(mags):
            d = self._make_coin_disc(v, [0.85 + i * 0.80, 1.22, 0.0])
            self._reg(d)
            self.coin_discs.append(d)
        self.pm_coins = MathTex(
            r"\pm " + r",\ \pm ".join(str(v) for v in mags),
            font_size=42, color=SILVER,
        ).move_to([4.15, 1.22, 0.0])
        self.coins_cap = caption("coins", size=18, color=MUTED).move_to([1.65, 0.78, 0.0])
        self._reg(self.pm_coins)
        self._reg(self.coins_cap)
        self._play_at(max(self._now() + 0.02, t_c + 0.02),
                      FadeIn(self.coins_cap), run_time=0.26)
        for i, (v, d) in enumerate(zip(mags, self.coin_discs)):
            when = max(self._now() + 0.01,
                       self._cue("S18_L1c", [str(v)], 0.2 + 0.22 * i) - 0.10)
            self._play_at(when, FadeIn(d, scale=0.85), run_time=0.26)
        self._play_at(max(self._now() + 0.02, t_c + 0.62),
                      FadeIn(self.pm_coins, scale=0.9), run_time=0.30)

        # L1d: "What do all those moves have in common?" -> even moves only -> odd != even
        t_d = SEG["S18_L1d"]["start"]
        self.banner_panel = RoundedRectangle(
            width=6.90, height=0.86, corner_radius=0.16,
            stroke_color=GOLD, stroke_width=1.8, fill_color="#221C15",
            fill_opacity=0.72,
        ).move_to(BANNER_POS)
        moves_tex = r"\pm " + r",\ \pm ".join(str(v) for v in MOVES)
        self.banner_line = VGroup(
            caption("even moves only:", size=26, color=INK),
            MathTex(moves_tex, font_size=36, color=GOLD),
        ).arrange(RIGHT, buff=0.18).move_to(BANNER_POS)
        self._reg(self.banner_panel, "backdrop")
        self._reg(self.banner_line)
        self.odd_ne = MathTex(r"\text{odd}\neq\text{even}", font_size=76,
                              color=RIGHT_C).move_to(ODDNE_POS)
        self._reg(self.odd_ne)
        self._play_at(max(self._now() + 0.02, t_d + 0.02),
                      FadeIn(self.banner_panel, scale=0.94),
                      FadeIn(self.banner_line, scale=0.94),
                      run_time=0.32)
        t_common = self._cue("S18_L1d", ["common"], 0.80)
        self._play_at(max(self._now() + 0.02, t_common - 0.10),
                      FadeIn(self.odd_ne, scale=0.86),
                      self._bump(self.banner_line, 1.04),
                      run_time=0.34)
        self._audit("L1 parity wall")
        # scripted 3 s pause is inside the gap after S18_L1d
        self._wait_to(SEG["S18_L2a"]["start"] - 0.05)

    # -------------------------------------------------------------------- L2
    def _build_column23(self):
        self.c23_frame = RoundedRectangle(
            width=COL23_FRAME_W, height=COL23_FRAME_H, corner_radius=0.16,
            stroke_color=GREEN, stroke_width=2.2, fill_color="#18231B",
            fill_opacity=0.55,
        ).move_to(COL23_FRAME_C)
        self.c23_title = caption("column 23", size=26, color=GREEN,
                                 weight="BOLD").move_to([COL23_FRAME_C[0], COL23_TITLE_Y, 0.0])
        self.c23_sub = caption("the sixth triple", size=18, color=MUTED).move_to(
            [COL23_FRAME_C[0], COL23_TITLE_Y - 0.32, 0.0])
        self._reg(self.c23_frame, "backdrop")
        self._reg(self.c23_title)
        self._reg(self.c23_sub)

        cells = [int(c) for c in TRIPLE5["cells_bottom_to_top"]]
        if cells != [23, 46, 92]:
            raise SystemExit(f"unexpected column-23 cells: {cells}")
        self.c23_digits = VGroup()
        for lvl in range(3):
            d = MathTex(str(lvl), font_size=20, color=MUTED).move_to(
                [COL23_CELL_X - 0.90, COL23_LEVEL_Y[lvl], 0.0])
            self._reg(d)
            self.c23_digits.add(d)
        self.c23_bases = []
        for lvl, cell in enumerate(cells):
            t = self._tile(cell, "base", 0.72,
                           [COL23_CELL_X, COL23_LEVEL_Y[lvl], 0.0], "base")
            self.c23_bases.append(t)

        before = TRIPLE5["before_switch_bottom_to_top"]
        self.c23_chips = []
        for lvl, mem in enumerate(before):
            m = int(mem["exp"])
            t = self._exp_tile(m, str(mem["side"]), 0.50,
                               [COL23_CHIP_X, COL23_LEVEL_Y[lvl] + 0.06, 0.0],
                               cls="badge")
            self.c23_chips.append(t)

        self.triple_meter = TorqueMeter(
            int(TRIPLE5["before_torque"]), vmin=-168, vmax=168, radius=TRIPLE_BIG_METER_R,
            label="torque", label_fs=20, readout_fs=46,
        ).move_to(TRIPLE_BIG_METER_C)
        self.meter_cap = caption("before switch", size=18, color=MUTED).move_to(
            [TRIPLE_BIG_METER_C[0], -0.90, 0.0])
        self._reg(self.triple_meter)
        self._reg(self.meter_cap)

        # pivot ring / highlights
        self.pivot_ring = RoundedRectangle(
            width=0.86, height=0.86, corner_radius=0.16,
            stroke_color=GOLD, stroke_width=3.0, fill_opacity=0.0,
        ).move_to([COL23_CELL_X, COL23_LEVEL_Y[0], 0.0])
        self.chip82_ring = RoundedRectangle(
            width=0.62, height=0.62, corner_radius=0.14,
            stroke_color=GOLD, stroke_width=3.0, fill_opacity=0.0,
        ).move_to([COL23_CHIP_X, COL23_LEVEL_Y[1] + 0.06, 0.0])
        self._reg(self.pivot_ring, "overlay")
        self._reg(self.chip82_ring, "overlay")
        self.pivot_lab = caption("pivot", size=20, color=GOLD,
                                 weight="BOLD").move_to([COL23_CELL_X, -2.18, 0.0])
        self._reg(self.pivot_lab)
        self.once_lab = caption("pushes once", size=18, color=BLUE).move_to(
            [-1.16, COL23_LEVEL_Y[1], 0.0])
        self.twice_lab = caption("pushes twice", size=18, color=BLUE).move_to(
            [-1.16, COL23_LEVEL_Y[2], 0.0])
        self._reg(self.once_lab)
        self._reg(self.twice_lab)

        # left-facing readout, built term by term
        terms = TRIPLE5["left_facing_terms"]
        if terms != [[0, 82], [1, 35], [2, 47]]:
            raise SystemExit(f"unexpected left-facing terms: {terms}")
        self.read_parts = []
        for i, (lvl, e) in enumerate(terms):
            prefix = r"0\cdot " if i == 0 else rf"+ {lvl}\cdot "
            part = MathTex(prefix + str(e), font_size=40, color=BLUE if i else MUTED)
            self._reg(part)
            self.read_parts.append(part)
        self.read_eq = MathTex("=", str(TRIPLE5["left_facing_value"]), font_size=40)
        self.read_eq[0].set_color(MUTED)
        self.read_eq[1].set_color(GOLD)
        self._reg(self.read_eq)
        group = VGroup(*self.read_parts, self.read_eq).arrange(RIGHT, buff=0.18)
        group.move_to(READOUT_POS)
        for g in [*self.read_parts, self.read_eq]:
            g.set_opacity(0.0)
        self.read_cap = caption("left-facing value", size=17, color=MUTED).move_to(
            LEFTVAL_CAP_POS)
        self._reg(self.read_cap)
        self.read_cap.set_opacity(0.0)
        self.odd_tag = caption("129 is odd", size=24, color=GOLD,
                               weight="BOLD").move_to(ODDTAG_POS)
        self._reg(self.odd_tag)
        self.odd_tag.set_opacity(0.0)

    def _s_l2(self):
        # L2a-b: the moves are even; 145 stays odd
        t_a = SEG["S18_L2a"]["start"]
        self._play_at(max(self._now() + 0.02, t_a + 0.03),
                      self._bump(self.banner_line, 1.04),
                      self._bump(self.pm24, 1.07),
                      self._bump(self.pm_coins, 1.06),
                      *[self._bump(d, 1.07) for d in self.coin_discs],
                      run_time=0.34)
        t_b = SEG["S18_L2b"]["start"]
        self.stay_cap = caption("even moves keep it odd — still one away", size=21,
                                color=MUTED).move_to([-4.30, 0.82, 0.0])
        self._reg(self.stay_cap)
        self._play_at(max(self._now() + 0.02, t_b + 0.04),
                      FadeIn(self.stay_cap, shift=UP * 0.03),
                      run_time=0.32)
        t_one = self._cue("S18_L2b", ["one"], 0.62)
        self._play_at(max(self._now() + 0.02, t_one - 0.06),
                      self._bump(self.odd_ne, 1.08),
                      self._bump(self.r0_big, 1.05), run_time=0.32)

        # L2c: but what if we moved the even exponent to the pivot?
        t_c = SEG["S18_L2c"]["start"]
        self._build_column23()
        l1_fade = [self.note_pos, self.note_neg, self.flip_arrow, self.pm24,
                   self.flip_cap, self.pm_coins, self.coins_cap, self.banner_panel,
                   self.banner_line, self.odd_ne, self.stay_cap, *self.coin_discs]
        self.r0_corner_t = MathTex("R_0", "=", str(R0), font_size=52)
        self.r0_corner_t[0].set_color(MUTED)
        self.r0_corner_t[1].set_color(MUTED)
        self.r0_corner_t[2].set_color(GOLD)
        self.r0_corner_t.move_to(R0_CORNER_POS)
        self._reg(self.r0_corner_t)
        self._play_at(max(self._now() + 0.02, t_c + 0.04),
                      *[FadeOut(o) for o in l1_fade],
                      Transform(self.r0_big, self.r0_corner_t),
                      FadeIn(self.c23_frame, scale=0.96),
                      FadeIn(self.c23_title), FadeIn(self.c23_sub),
                      FadeIn(self.c23_digits),
                      *[FadeIn(b, scale=0.92) for b in self.c23_bases],
                      *[FadeIn(c, scale=0.90) for c in self.c23_chips],
                      FadeIn(self.triple_meter, scale=0.9),
                      FadeIn(self.meter_cap),
                      run_time=0.55)
        # add hidden readout pieces (opacity 0)
        self.add(*self.read_parts, self.read_eq, self.read_cap, self.odd_tag,
                 self.pivot_ring, self.chip82_ring, self.pivot_lab,
                 self.once_lab, self.twice_lab)
        for o in (self.pivot_ring, self.chip82_ring, self.pivot_lab,
                  self.once_lab, self.twice_lab):
            o.set_opacity(0.0)
        self._audit("column 23 triple", [23, 46, 92, *GROUPS["triple5"]])

        t_even = self._cue("S18_L2c", ["even"], 0.55)
        self._play_at(max(self._now() + 0.02, t_even - 0.06),
                      self.chip82_ring.animate.set_stroke(opacity=1.0),
                      self._bump(self.tokens[82], 1.12),
                      run_time=0.30)
        t_pivot = self._cue("S18_L2c", ["pivot"], 0.86)
        self._play_at(max(self._now() + 0.02, t_pivot - 0.06),
                      self.pivot_ring.animate.set_stroke(opacity=1.0),
                      self.pivot_lab.animate.set_opacity(1.0),
                      self._bump(self.c23_bases[0], 1.08),
                      self.read_cap.animate.set_opacity(1.0),
                      self.read_parts[0].animate.set_opacity(1.0),
                      run_time=0.34)

        # L2d: Now thirty-five pushes once,
        t_d = SEG["S18_L2d"]["start"]
        t_35 = self._cue("S18_L2d", ["35"], 0.20)
        self._play_at(max(self._now() + 0.02, t_35 - 0.06),
                      self._bump(self.tokens[35], 1.12),
                      self.once_lab.animate.set_opacity(1.0),
                      self.read_parts[1].animate.set_opacity(1.0),
                      run_time=0.30)

        # L2e: and forty-seven pushes twice in the same direction.
        t_e = SEG["S18_L2e"]["start"]
        t_47 = self._cue("S18_L2e", ["47"], 0.12)
        self._play_at(max(self._now() + 0.02, t_47 - 0.06),
                      self._bump(self.tokens[47], 1.12),
                      self.twice_lab.animate.set_opacity(1.0),
                      self.read_parts[2].animate.set_opacity(1.0),
                      run_time=0.30)
        t_same = self._cue("S18_L2e", ["same"], 0.76)
        self._play_at(max(self._now() + 0.02, t_same - 0.06),
                      self._bump(self.tokens[35], 1.08),
                      self._bump(self.tokens[47], 1.08),
                      run_time=0.30)

        # L2f: A hundred and twenty-nine. -> physical re-order to (82, 35, 47)
        t_f = SEG["S18_L2f"]["start"]
        t_hundred = self._cue("S18_L2f", ["hundred"], 0.10)
        reorder = []
        for m, lvl, arc in ((82, 0, 0.34), (35, 1, -0.34), (47, 2, 0.18)):
            tgt = NumberTile(m, size=0.50, state="exponent").move_to(
                [COL23_CHIP_X, COL23_LEVEL_Y[lvl] + 0.06, 0.0])
            reorder.append(Transform(self.tokens[m], tgt, path_arc=arc))
        self._play_at(max(self._now() + 0.02, t_hundred + 0.02),
                      *reorder,
                      self.chip82_ring.animate.move_to(
                          [COL23_CHIP_X, COL23_LEVEL_Y[0] + 0.06, 0.0]),
                      run_time=0.62)
        t_129 = self._cue("S18_L2f", ["nine"], 0.68)
        self._play_at(max(self._now() + 0.02, t_129 - 0.06),
                      self.read_eq.animate.set_opacity(1.0),
                      self._bump(self.read_parts[2], 1.10),
                      run_time=0.34)
        self._audit("triple re-ordered (82, 35, 47)",
                    [23, 46, 92, *GROUPS["triple5"]])

        # L2g: Odd.
        t_g = SEG["S18_L2g"]["start"]
        self._play_at(max(self._now() + 0.02, t_g + 0.02),
                      self.odd_tag.animate.set_opacity(1.0),
                      self._bump(self.read_eq, 1.08),
                      run_time=0.30)
        self._wait_to(SEG["S18_L3a"]["start"] - 0.05)

    # -------------------------------------------------------------------- L3
    def _s_l3(self):
        t_a = SEG["S18_L3a"]["start"]
        # final sides (82 L, 35 R, 47 R) on levels 0,1,2
        final = {int(m["exp"]): str(m["side"]) for m in TRIPLE5["final_bottom_to_top"]}
        if [(int(m["exp"]), str(m["side"])) for m in TRIPLE5["final_bottom_to_top"]] != [
                (82, "L"), (35, "R"), (47, "R")]:
            raise SystemExit("unexpected triple-5 final sides")
        finalize = []
        for lvl, m in enumerate(TRIPLE5["reordered"]):
            tgt = ExpBadge(str(m), final[m], 0.50).move_to(
                [COL23_CHIP_X, COL23_LEVEL_Y[lvl] + 0.06, 0.0])
            finalize.append(Transform(self.tokens[m], tgt,
                                      path_arc=0.20 if lvl % 2 == 0 else -0.20))
        self.meter_cap_after = caption(
            f"{TRIPLE5['before_torque']} → {TRIPLE5['final_torque']}",
            size=21, color=RIGHT_C, weight="BOLD").move_to(self.meter_cap.get_center())
        self._reg(self.meter_cap_after)
        self._play_at(max(self._now() + 0.02, t_a + 0.04),
                      *finalize,
                      self.triple_meter.anim_to(int(TRIPLE5["final_torque"]), 0.68),
                      Transform(self.meter_cap, self.meter_cap_after),
                      self._bump(self.c23_frame, 1.02),
                      run_time=0.68)
        self._audit("final sides -129", [23, 46, 92, *GROUPS["triple5"]])

        # L3b: 145 + 12 - 129 = 28 ; R1 = 28
        t_b = SEG["S18_L3b"]["start"]
        left_val = int(TRIPLE5["left_facing_value"])
        self.eq3 = MathTex(str(R0), "+", str(DELTA), "-", str(left_val),
                           "=", str(R1), font_size=44)
        self.eq3[0].set_color(INK)
        self.eq3[1].set_color(MUTED)
        self.eq3[2].set_color(BLUE)
        self.eq3[3].set_color(MUTED)
        self.eq3[4].set_color(RIGHT_C)
        self.eq3[5].set_color(MUTED)
        self.eq3[6].set_color(GOLD)
        self.eq3.move_to(EQ3_POS)
        self.r1_big = MathTex("R_1", "=", str(R1), font_size=64)
        self.r1_big[0].set_color(MUTED)
        self.r1_big[1].set_color(MUTED)
        self.r1_big[2].set_color(GOLD)
        self.r1_big.move_to(R1_POS)
        self._reg(self.eq3)
        self._reg(self.r1_big)
        self._play_at(max(self._now() + 0.02, t_b + 0.04),
                      FadeIn(self.eq3, shift=UP * 0.04),
                      run_time=0.36)
        t_145 = self._cue("S18_L3b", ["145"], 0.26)
        self._play_at(max(self._now() + 0.02, t_145 - 0.06),
                      self._bump(self.r0_big, 1.08),
                      self._bump(self.eq3, 1.05), run_time=0.32)
        t_28 = self._cue("S18_L3b", ["28"], 0.80)
        self._play_at(max(self._now() + 0.02, t_28 - 0.08),
                      self.global_meter.anim_to(R1, 0.55),
                      FadeIn(self.r1_big, scale=0.90),
                      self._bump(self.r1_big, 1.06),
                      run_time=0.55)
        self._audit("switched: R1 = 28", [23, 46, 92, *GROUPS["triple5"]])
        self._wait_to(SEG["S18_L4a"]["start"] - 0.05)

    # -------------------------------------------------------------------- L4
    def _triple_cards(self):
        self.triple_frames = []
        self.triple_digits = []
        self.triple_torque_labs = []
        self.note_tokens = {}
        self.triple_row_tokens = []
        for i in range(6):
            x = TRIPLE_XS[i]
            fr = RoundedRectangle(
                width=TRIPLE_CARD_W, height=TRIPLE_CARD_H, corner_radius=0.12,
                stroke_color=DIM, stroke_width=1.8, fill_color="#1E1E1E",
                fill_opacity=0.55,
            ).move_to([x, TRIPLE_CARD_CY, 0.0])
            self._reg(fr, "backdrop")
            self.triple_frames.append(fr)
            digs = VGroup()
            for lvl in range(3):
                d = MathTex(str(lvl), font_size=13, color=MUTED).move_to(
                    [x - 0.48, TRIPLE_LEVEL_Y[lvl], 0.0])
                self._reg(d)
                digs.add(d)
            self.triple_digits.append(digs)

        # chip tokens: triples 0..4 pre-note / final; triple 5 moves from column 23
        self.t0_pre = TRIPLE0["before_note_bottom_to_top"]
        for i in range(5):
            mems = [dict(m) for m in DATA["triples"][i]["before_note_bottom_to_top"]]
            tor = int(DATA["triples"][i]["before_torque"])
            for lvl, mem in enumerate(mems):
                m = int(mem["exp"])
                t = self._exp_tile(m, str(mem["side"]), TRIPLE_CHIP_SIZE,
                                   [TRIPLE_XS[i], TRIPLE_LEVEL_Y[lvl], 0.0],
                                   cls="badge")
                self.triple_row_tokens.append(t)
            lab = MathTex(signed_tex(tor), font_size=28,
                          color=BLUE if tor > 0 else RIGHT_C).move_to(
                [TRIPLE_XS[i], TRIPLE_TORQUE_Y, 0.0])
            self._reg(lab)
            self.triple_torque_labs.append(lab)
        # triple 5 torque label
        t5_tor = int(TRIPLE5["final_torque"])
        lab5 = MathTex(str(t5_tor), font_size=28, color=RIGHT_C).move_to(
            [TRIPLE_XS[5], TRIPLE_TORQUE_Y, 0.0])
        self._reg(lab5)
        self.triple_torque_labs.append(lab5)

        # banknotes: gold above plus-side triples 0,2,4; dim above minus triples 1,3
        for i in range(5):
            plus = (i % 2 == 0)
            note = self._make_banknote(
                [TRIPLE_XS[i], NOTE_Y, 0.0], str(DELTA),
                GOLD if plus else DIM,
                "#221C15" if plus else "#1E1E1E",
            )
            if not plus:
                note.set_opacity(0.55)
            self._reg(note)
            self.note_tokens[i] = note
        self.switched_tag = caption("switched", size=18, color=MUTED).move_to(
            [TRIPLE_XS[5], NOTE_Y, 0.0])
        self._reg(self.switched_tag)

    def _coin_cards(self):
        self.coin_frames = []
        self.coin_digits = []
        self.coin_titles = []
        self.coin_tokens_list = []
        for ci in range(2):
            c = COINS[ci]
            x = COIN_XS[ci]
            fr = RoundedRectangle(
                width=COIN_CARD_W, height=COIN_CARD_H, corner_radius=0.12,
                stroke_color=DIM, stroke_width=1.8, fill_color="#1E1E1E",
                fill_opacity=0.55,
            ).move_to([x, COIN_CARD_CY, 0.0])
            self._reg(fr, "backdrop")
            self.coin_frames.append(fr)
            digs = VGroup()
            for lvl in range(4):
                d = MathTex(str(lvl), font_size=13, color=MUTED).move_to(
                    [x - 0.37, COIN_LEVEL_Y[lvl], 0.0])
                self._reg(d)
                digs.add(d)
            self.coin_digits.append(digs)
            title = caption(f"coin {c['label']}", size=21, color=SILVER,
                            weight="BOLD").move_to([x, COIN_TITLE_Y, 0.0])
            self._reg(title)
            self.coin_titles.append(title)
            toks = []
            for lvl, m in enumerate(c["bank_bottom_to_top"]):
                m = int(m)
                t = self._tile(m, "exponent", COIN_CHIP_SIZE,
                               [x, COIN_LEVEL_Y[lvl], 0.0], "exp")
                toks.append(t)
            self.coin_tokens_list.append(toks)

    def _s_l4(self):
        t_a = SEG["S18_L4a"]["start"]
        self._triple_cards()
        self._coin_cards()

        # fade out the column-23 tableau and the L3 equations
        old = [self.c23_frame, self.c23_title, self.c23_sub, self.c23_digits,
               *self.c23_bases, self.triple_meter,
               self.meter_cap, *self.read_parts,
               self.read_eq, self.read_cap, self.odd_tag, self.pivot_ring,
               self.chip82_ring, self.pivot_lab, self.once_lab, self.twice_lab,
               self.eq3, self.r1_big, self.r0_big]
        # triple-5 tokens physically move to card 5 (never duplicated)
        move5 = []
        for lvl, m in enumerate(TRIPLE5["reordered"]):
            side = "L" if lvl == 0 else "R"
            tgt = ExpBadge(str(m), side, TRIPLE_CHIP_SIZE).move_to(
                [TRIPLE_XS[5], TRIPLE_LEVEL_Y[lvl], 0.0])
            move5.append(Transform(self.tokens[m], tgt,
                                   path_arc=0.30 if lvl % 2 == 0 else -0.30))

        row_new = [*self.triple_frames, *self.triple_digits,
                   *self.triple_torque_labs, *self.note_tokens.values(),
                   self.switched_tag,
                   *self.coin_frames, *self.coin_digits, *self.coin_titles]
        new_tokens = [t for t in self.triple_row_tokens]
        self._play_at(max(self._now() + 0.02, t_a + 0.04),
                      *[FadeOut(o) for o in old],
                      *[FadeIn(o, scale=0.95) for o in row_new],
                      *[FadeIn(t, scale=0.88) for t in new_tokens],
                      *[FadeIn(t, scale=0.88) for toks in self.coin_tokens_list
                        for t in toks],
                      *move5,
                      run_time=0.66)
        live = [int(m["exp"]) for i in range(5)
                for m in DATA["triples"][i]["before_note_bottom_to_top"]]
        live += GROUPS["triple5"] + GROUPS["coin9"] + GROUPS["coin10"]
        self._audit("pay tableau: six triples + two coins", live)

        # ---- L4b: One note: 28 - 24 = 4
        t_b = SEG["S18_L4b"]["start"]
        self.note0_ring = RoundedRectangle(
            width=1.08, height=0.50, corner_radius=0.11,
            stroke_color=GREEN, stroke_width=2.4, fill_opacity=0.0,
        ).move_to([TRIPLE_XS[0], NOTE_Y, 0.0])
        self._reg(self.note0_ring, "overlay")
        self._play_at(max(self._now() + 0.02, t_b + 0.02),
                      FadeIn(self.note0_ring),
                      self._bump(self.note_tokens[0], 1.10),
                      self._bump(self.triple_frames[0], 1.04),
                      run_time=0.30)
        self.eq4a_l = MathTex(str(R1), "-", str(FLIP_DELTA), font_size=48)
        self.eq4a_l[0].set_color(INK)
        self.eq4a_l[1].set_color(MUTED)
        self.eq4a_l[2].set_color(MUTED)
        self.eq4a_r = MathTex("=", str(AFTER_NOTES), font_size=48)
        self.eq4a_r[0].set_color(MUTED)
        self.eq4a_r[1].set_color(GOLD)
        eq4a = VGroup(self.eq4a_l, self.eq4a_r).arrange(RIGHT, buff=0.16)
        eq4a.move_to([EQ4_X, EQ4_Y1, 0.0])
        self._reg(self.eq4a_l)
        self._reg(self.eq4a_r)
        self.eq4a_l.set_opacity(0.0)
        self.eq4a_r.set_opacity(0.0)
        self.add(self.eq4a_l, self.eq4a_r)
        t_28 = self._cue("S18_L4b", ["28"], 0.36)
        self._play_at(max(self._now() + 0.02, t_28 - 0.04),
                      self.eq4a_l.animate.set_opacity(1.0),
                      run_time=0.30)
        # flip note 0 and the triple-0 chips (same physical tokens)
        self.note0_neg = self._make_banknote([TRIPLE_XS[0], NOTE_Y, 0.0],
                                             f"-{DELTA}", RIGHT_C, "#2E1A16")
        self._reg(self.note0_neg)
        flips = []
        for lvl, mem in enumerate(TRIPLE0["after_note_bottom_to_top"]):
            m = int(mem["exp"])
            tgt = ExpBadge(str(m), str(mem["side"]), TRIPLE_CHIP_SIZE).move_to(
                [TRIPLE_XS[0], TRIPLE_LEVEL_Y[lvl], 0.0])
            flips.append(Transform(self.tokens[m], tgt,
                                   path_arc=0.22 if lvl % 2 == 0 else -0.22))
        self.torque0_neg = MathTex(str(int(TRIPLE0["after_torque"])),
                                   font_size=28, color=RIGHT_C).move_to(
            [TRIPLE_XS[0], TRIPLE_TORQUE_Y, 0.0])
        self._reg(self.torque0_neg)
        t_24 = self._cue("S18_L4b", ["24"], 0.46)
        self._play_at(max(self._now() + 0.02, t_24 - 0.10),
                      Transform(self.note_tokens[0], self.note0_neg),
                      *flips,
                      Transform(self.triple_torque_labs[0], self.torque0_neg),
                      FadeOut(self.note0_ring),
                      run_time=0.48)
        t_4 = self._cue("S18_L4b", ["4"], 0.68)
        self._play_at(max(self._now() + 0.02, t_4 - 0.08),
                      self.eq4a_r.animate.set_opacity(1.0),
                      self.global_meter.anim_to(AFTER_NOTES, 0.48),
                      self._bump(self.eq4a_l, 1.06),
                      run_time=0.48)
        self._audit("note flipped: 28 - 24 = 4", live)

        # ---- L4c: And four is ten minus six:
        t_c = SEG["S18_L4c"]["start"]
        c0_abs = abs(int(COINS[0]["torque"]))
        c1_abs = abs(int(COINS[1]["torque"]))
        self.eq4b = MathTex(str(AFTER_NOTES), "=", str(c0_abs), "-", str(c1_abs),
                            font_size=40)
        self.eq4b[0].set_color(GOLD)
        self.eq4b[1].set_color(MUTED)
        self.eq4b[2].set_color(INK)
        self.eq4b[3].set_color(MUTED)
        self.eq4b[4].set_color(INK)
        self.eq4b.move_to([EQ4_X, EQ4_Y2, 0.0])
        self._reg(self.eq4b)
        self._play_at(max(self._now() + 0.02, t_c + 0.03),
                      FadeIn(self.eq4b, shift=UP * 0.04), run_time=0.30)
        # coin 9 re-orders to its final order (69 R, 73 L, 71 L, 75 R)
        c0_targets = []
        for lvl, mem in enumerate(COINS[0]["final_bottom_to_top"]):
            m = int(mem["exp"])
            tgt = CoinPiece(str(m), str(mem["side"]), COIN_CHIP_SIZE).move_to(
                [COIN_XS[0], COIN_LEVEL_Y[lvl], 0.0])
            c0_targets.append(Transform(self.tokens[m], tgt,
                                        path_arc=0.32 if lvl % 2 == 0 else -0.32))
        self.coin_meter0 = TorqueMeter(
            int(COINS[0]["torque"]), vmin=-16, vmax=16, radius=0.42,
            label="", readout_fs=32,
        ).move_to([COIN_XS[0] + COIN_METER_DX, COIN_METER_Y, 0.0])
        self._reg(self.coin_meter0)
        t_10 = self._cue("S18_L4c", ["10"], 0.14)
        self._play_at(max(self._now() + 0.02, t_10 - 0.20),
                      *c0_targets, run_time=0.72)
        self._play_at(max(self._now() + 0.02, t_10 + 0.66),
                      FadeIn(self.coin_meter0, scale=0.88),
                      *[self._bump(t, 1.08) for t in self.coin_tokens_list[0]],
                      run_time=0.30)

        # ---- L4d: one coin at minus ten, one at plus six.
        t_d = SEG["S18_L4d"]["start"]
        self._play_at(max(self._now() + 0.02, t_d + 0.02),
                      self._bump(self.coin_meter0, 1.08),
                      self._bump(self.coin_titles[0], 1.05), run_time=0.30)
        # equation chain 4 - 10 + 6 (then = 0)
        self.eq4c_l = MathTex(str(AFTER_NOTES), "-", str(c0_abs), "+", str(c1_abs),
                              font_size=44)
        self.eq4c_l[0].set_color(GOLD)
        self.eq4c_l[1].set_color(MUTED)
        self.eq4c_l[2].set_color(RIGHT_C)
        self.eq4c_l[3].set_color(MUTED)
        self.eq4c_l[4].set_color(BLUE)
        self.eq4c_r = MathTex("=", "0", font_size=44)
        self.eq4c_r[0].set_color(MUTED)
        self.eq4c_r[1].set_color(GREEN)
        eq4c = VGroup(self.eq4c_l, self.eq4c_r).arrange(RIGHT, buff=0.16)
        eq4c.move_to([EQ4_X, EQ4_Y3, 0.0])
        self._reg(self.eq4c_l)
        self._reg(self.eq4c_r)
        self.eq4c_l.set_opacity(0.0)
        self.eq4c_r.set_opacity(0.0)
        self.add(self.eq4c_l, self.eq4c_r)
        self._play_at(max(self._now() + 0.02, t_d + 0.32),
                      self.eq4c_l.animate.set_opacity(1.0),
                      run_time=0.26)
        t_minus10 = self._cue("S18_L4d", ["minus"], 0.30)
        self._play_at(max(self._now() + 0.02, t_minus10 - 0.05),
                      self.global_meter.anim_to(AFTER_NOTES + int(COINS[0]["torque"]), 0.50),
                      self._bump(self.eq4c_l, 1.04),
                      run_time=0.50)
        # coin 10 re-orders to (81 R, 77 L, 83 L, 79 R) and pays +6
        c1_targets = []
        for lvl, mem in enumerate(COINS[1]["final_bottom_to_top"]):
            m = int(mem["exp"])
            tgt = CoinPiece(str(m), str(mem["side"]), COIN_CHIP_SIZE).move_to(
                [COIN_XS[1], COIN_LEVEL_Y[lvl], 0.0])
            c1_targets.append(Transform(self.tokens[m], tgt,
                                        path_arc=-0.32 if lvl % 2 == 0 else 0.32))
        self.coin_meter1 = TorqueMeter(
            int(COINS[1]["torque"]), vmin=-16, vmax=16, radius=0.42,
            label="", readout_fs=32,
        ).move_to([COIN_XS[1] + COIN_METER_DX, COIN_METER_Y, 0.0])
        self._reg(self.coin_meter1)
        t_one2 = self._cue("S18_L4d", ["1"], 0.65, occ=1)
        self._play_at(max(self._now() + 0.02, t_one2 - 0.04),
                      *c1_targets, run_time=0.62)
        t_6 = self._cue("S18_L4d", ["6"], 0.90)
        self._play_at(max(self._now() + 0.02, t_6 - 0.06),
                      self.global_meter.anim_to(0, 0.46),
                      FadeIn(self.coin_meter1, scale=0.88),
                      *[self._bump(t, 1.08) for t in self.coin_tokens_list[1]],
                      run_time=0.46)

        # ---- L4e: Zero.
        t_e = SEG["S18_L4e"]["start"]
        self._play_at(max(self._now() + 0.02, t_e - 0.02),
                      self.eq4c_r.animate.set_opacity(1.0),
                      self._bump(self.global_meter, 1.08),
                      self._bump(self.coin_meter0, 1.08),
                      self._bump(self.coin_meter1, 1.08),
                      self._bump(self.eq4a_r, 1.06),
                      self._bump(self.eq4b, 1.06),
                      self._bump(self.eq4c_l, 1.06),
                      run_time=0.34)
        self._audit("coins paid: global meter 0", live)
        self._wait_to(SEG["S18_L5a"]["start"] - 0.05)

    # -------------------------------------------------------------------- L5
    def _build_growth(self):
        # axes
        self.ax_x = Arrow(AX_O, AX_X_END, buff=0.0, stroke_color=INK,
                          stroke_width=2.4, stroke_opacity=0.75,
                          tip_length=0.16, max_tip_length_to_length_ratio=0.05)
        self.ax_y = Arrow(AX_O, AX_Y_END, buff=0.0, stroke_color=INK,
                          stroke_width=2.4, stroke_opacity=0.75,
                          tip_length=0.16, max_tip_length_to_length_ratio=0.05)
        self.ax_xlab = caption("board size n", size=22, color=MUTED).move_to(
            [0.55, -2.95, 0.0])
        self.ax_ylab = caption("torque", size=22, color=MUTED).rotate(PI / 2).move_to(
            [-5.92, 0.55, 0.0])
        self._reg(self.ax_x)
        self._reg(self.ax_y)
        self._reg(self.ax_xlab)
        self._reg(self.ax_ylab)

        self.ill_pill = RoundedRectangle(
            width=2.15, height=0.44, corner_radius=0.22,
            stroke_color=PURPLE, stroke_width=1.8, fill_color="#2A2131",
            fill_opacity=0.95,
        ).move_to([-5.85, 2.55, 0.0])
        self.ill_txt = caption("ILLUSTRATION", size=17, color=PURPLE,
                               weight="BOLD").move_to(self.ill_pill)
        self.sketch_title = caption("growth sketch", size=26, color=INK,
                                    weight="BOLD").move_to([-3.45, 2.55, 0.0])
        self._reg(self.ill_pill, "backdrop")
        self._reg(self.ill_txt, "badge")
        self._reg(self.sketch_title)

        # linear bill line
        self.lin_end = np.array([0.75, -0.88, 0.0])
        self.bill_line = Line(AX_O, self.lin_end, stroke_color=BLUE, stroke_width=4.0)
        self._reg(self.bill_line)
        self.bill_lab = caption("bill ≤ c·n  (linear)", size=22, color=BLUE).move_to(
            [0.25, -1.58, 0.0])
        self._reg(self.bill_lab)

        # quadratic notes curve
        pts = []
        for u in np.linspace(0.0, 0.92, 48):
            pts.append(np.array([AX_O[0] + 6.9 * u, AX_O[1] + 4.15 * (u / 0.90) ** 2, 0.0]))
        self.notes_curve = VMobject(stroke_color=GOLD, stroke_width=4.0)
        self.notes_curve.set_points_smoothly(pts)
        self._reg(self.notes_curve)
        self.notes_lab = MathTex(r"\text{notes}\sim n^2", font_size=34, color=GOLD).move_to(
            [-0.15, 1.74, 0.0])
        self._reg(self.notes_lab)

        # doubling markers between u = 0.30 and u = 0.60
        xu = lambda u: AX_O[0] + 6.9 * u
        yu = lambda u: AX_O[1] + 4.15 * (u / 0.90) ** 2
        self.u1, self.u2 = 0.30, 0.60
        self.dbl1 = DashedLine([xu(self.u1), AX_O[1], 0.0], [xu(self.u1), yu(self.u1), 0.0],
                               stroke_color=GOLD, stroke_width=1.8,
                               dash_length=0.08).set_stroke(opacity=0.55)
        self.dbl2 = DashedLine([xu(self.u2), AX_O[1], 0.0], [xu(self.u2), yu(self.u2), 0.0],
                               stroke_color=GOLD, stroke_width=1.8,
                               dash_length=0.08).set_stroke(opacity=0.55)
        self.dbl_arrow = Line([xu(self.u1) + 0.05, -2.80, 0.0],
                              [xu(self.u2) - 0.05, -2.80, 0.0],
                              stroke_color=GOLD, stroke_width=2.2)
        self.dbl_lab = caption("board ×2", size=20, color=GOLD, weight="BOLD").move_to(
            [(xu(self.u1) + xu(self.u2)) / 2, -3.06, 0.0])
        for o in (self.dbl1, self.dbl2, self.dbl_arrow, self.dbl_lab):
            self._reg(o)

        # growth numbers (exact 4096 -> 8192)
        g = GROWTH
        self.growth_T = caption(
            f"triples T: {g['4096']['T']} → {g['8192']['T']}  (×2)",
            size=19, color=GREEN, weight="BOLD").move_to([-3.05, 1.63, 0.0])
        self.growth_D = caption(
            f"each note Δ: {g['4096']['Delta']} → {g['8192']['Delta']}  (×2)",
            size=19, color=GOLD, weight="BOLD").move_to([-3.05, 1.22, 0.0])
        self._reg(self.growth_T)
        self._reg(self.growth_D)

        # callouts for ×4 / ×2
        self.x4_pill = RoundedRectangle(
            width=2.65, height=0.58, corner_radius=0.28,
            stroke_color=GREEN, stroke_width=2.0, fill_color="#18251C",
            fill_opacity=0.95,
        ).move_to([-3.35, -0.35, 0.0])
        self.x4_txt = caption("buying power ×4", size=23, color=GREEN,
                              weight="BOLD").move_to(self.x4_pill)
        self.x2_txt = caption("bill: ×2 only", size=22, color=BLUE,
                              weight="BOLD").move_to([0.10, -0.80, 0.0])
        self._reg(self.x4_pill, "backdrop")
        self._reg(self.x4_txt, "badge")
        self._reg(self.x2_txt)
        # bill label shift is handled by small bump; keep both in place

    def _check_card(self, center, title, title_color, formula, numbers, sub):
        w, h = CARD_W, (1.72 if center[1] > 0 else 1.80)
        frame = RoundedRectangle(
            width=w, height=h, corner_radius=0.16,
            stroke_color=title_color, stroke_width=2.2, fill_color="#1F1F1F",
            fill_opacity=0.92,
        ).move_to(center)
        ttl = caption(title, size=27, color=title_color, weight="BOLD").move_to(
            [center[0], center[1] + h / 2 - 0.24, 0.0])
        fm = MathTex(formula, font_size=32, color=INK).move_to(
            [center[0], center[1] + h * 0.06, 0.0])
        num = MathTex(numbers, font_size=26, color=INK).move_to(
            [center[0], center[1] - h * 0.17, 0.0])
        sub_t = caption(sub, size=17, color=GREEN, weight="BOLD").move_to(
            [center[0], center[1] - h / 2 + 0.21, 0.0])
        tick_c = np.array([center[0] + w / 2 - 0.36, center[1] + h / 2 - 0.30, 0.0])
        ring = Circle(radius=0.16, stroke_color=GREEN, stroke_width=2.4,
                      fill_color="#17251B", fill_opacity=1.0).move_to(tick_c)
        tick = check_path(center=tick_c, scale=0.11, color=GREEN, stroke_width=3.6)
        for o in (frame, ttl, fm, num, sub_t, ring, tick):
            self._reg(o)
        return {"frame": frame, "title": ttl, "formula": fm, "numbers": num,
                "sub": sub_t, "ring": ring, "tick": tick}

    def _s_l5(self):
        t_a = SEG["S18_L5a"]["start"]
        # fade out the whole L4 tableau; keep header + global meter (now 0)
        self._build_growth()
        old = [*self.triple_frames, *self.triple_digits, *self.triple_torque_labs,
               *self.triple_row_tokens,
               *[self.tokens[m] for m in GROUPS["triple5"]],
               *self.note_tokens.values(), self.switched_tag,
               *self.coin_frames, *self.coin_digits,
               *self.coin_titles, *[t for toks in self.coin_tokens_list for t in toks],
               self.coin_meter0, self.coin_meter1, self.eq4a_l, self.eq4a_r,
               self.eq4b, self.eq4c_l, self.eq4c_r]
        growth_base = [self.ax_x, self.ax_y, self.ax_xlab, self.ax_ylab,
                       self.ill_pill, self.ill_txt, self.sketch_title]
        self._play_at(max(self._now() + 0.02, t_a + 0.04),
                      *[FadeOut(o) for o in old],
                      *[FadeIn(o) for o in growth_base],
                      run_time=0.46)
        self._audit("growth sketch opens")

        # L5b: Double the size of the board and we get roughly twice as many triples,
        t_b = SEG["S18_L5b"]["start"]
        self._play_at(max(self._now() + 0.02, t_b + 0.06),
                      Create(self.bill_line), FadeIn(self.bill_lab),
                      run_time=0.62)
        t_board = self._cue("S18_L5b", ["board"], 0.30)
        self._play_at(max(self._now() + 0.02, t_board - 0.06),
                      Create(self.notes_curve), FadeIn(self.notes_lab),
                      run_time=0.72)
        self._play_at(max(self._now() + 0.02, t_board + 0.55),
                      Create(self.dbl1), Create(self.dbl2),
                      Create(self.dbl_arrow), FadeIn(self.dbl_lab),
                      run_time=0.40)
        t_twice = self._cue("S18_L5b", ["twice"], 0.46)
        self._play_at(max(self._now() + 0.02, t_twice - 0.06),
                      FadeIn(self.growth_T, shift=UP * 0.03),
                      self._bump(self.notes_curve, 1.02),
                      run_time=0.32)

        # L5c: each worth roughly twice as much.
        t_c = SEG["S18_L5c"]["start"]
        t_twice2 = self._cue("S18_L5c", ["twice"], 0.22)
        self._play_at(max(self._now() + 0.02, t_twice2 - 0.06),
                      FadeIn(self.growth_D, shift=UP * 0.03),
                      self._bump(self.growth_T, 1.05),
                      run_time=0.32)

        # L5d: four times the buying power ... bill grows at most linearly
        t_d = SEG["S18_L5d"]["start"]
        t_four = self._cue("S18_L5d", ["four"], 0.14)
        self._play_at(max(self._now() + 0.02, t_four - 0.06),
                      FadeIn(self.x4_pill, scale=0.86),
                      FadeIn(self.x4_txt),
                      self._bump(self.notes_curve, 1.03),
                      self._bump(self.notes_lab, 1.07),
                      run_time=0.34)
        t_bill = self._cue("S18_L5d", ["bill"], 0.25)
        self._play_at(max(self._now() + 0.02, t_bill - 0.06),
                      FadeIn(self.x2_txt, shift=UP * 0.03),
                      self._bump(self.bill_line, 1.02),
                      run_time=0.32)
        t_lin = self._cue("S18_L5d", ["linearly"], 0.72)
        self._play_at(max(self._now() + 0.02, t_lin - 0.06),
                      self._bump(self.bill_lab, 1.08),
                      self._bump(self.x2_txt, 1.06),
                      run_time=0.32)

        # L5e: The proof checks the exact bounds,
        t_e = SEG["S18_L5e"]["start"]
        fc = ROOM["flip_capacity"]
        cs = ROOM["coin_supply"]
        self.fc = fc
        self.cs = cs
        self.card1 = self._check_card(
            CARD1_C, "flip capacity", GREEN,
            r"|R_1| < (T-1)\,\Delta",
            f"{fc['lhs']} < {fc['rhs']}",
            f"T·Δ = {fc['t_delta']} ≥ 45N = {fc['fortyfive_n']}",
        )
        show1 = [self.card1["frame"], self.card1["title"], self.card1["formula"]]
        self._play_at(max(self._now() + 0.02, t_e + 0.04),
                      *[FadeIn(o, scale=0.94) for o in show1],
                      run_time=0.34)
        t_bounds = self._cue("S18_L5e", ["bounds"], 0.68)
        self._play_at(max(self._now() + 0.02, t_bounds - 0.06),
                      FadeIn(self.card1["numbers"], scale=0.9),
                      FadeIn(self.card1["sub"]),
                      FadeIn(self.card1["ring"], scale=0.8),
                      Create(self.card1["tick"]),
                      self._bump(self.card1["frame"], 1.03),
                      run_time=0.34)

        # L5f: including enough small change,
        t_f = SEG["S18_L5f"]["start"]
        self.card2 = self._check_card(
            CARD2_C, "coin supply", GOLD,
            r"\Delta + 20 \le 10\cdot\#\text{coins}",
            f"{cs['lhs']} \le {cs['rhs']}",
            f"change needs {ROOM['change_coins_needed']} of {cs['coins']} coins",
        )
        show2 = [self.card2["frame"], self.card2["title"], self.card2["formula"]]
        self._play_at(max(self._now() + 0.02, t_f + 0.04),
                      *[FadeIn(o, scale=0.94) for o in show2],
                      run_time=0.34)
        t_change = self._cue("S18_L5f", ["change"], 0.68)
        self._play_at(max(self._now() + 0.02, t_change - 0.06),
                      FadeIn(self.card2["numbers"], scale=0.9),
                      FadeIn(self.card2["sub"]),
                      FadeIn(self.card2["ring"], scale=0.8),
                      Create(self.card2["tick"]),
                      self._bump(self.card2["frame"], 1.03),
                      run_time=0.34)

        # L5g: from four thousand ninety-six on.
        t_g = SEG["S18_L5g"]["start"]
        self.from_cap = caption(f"exact bounds, from n = {ROOM_N} on",
                                size=22, color=GREEN, weight="BOLD").move_to(
            [CARD2_C[0], -2.20, 0.0])
        self._reg(self.from_cap)
        t_4096 = self._cue("S18_L5g", ["4096"], 0.15)
        self._play_at(max(self._now() + 0.02, t_4096 - 0.06),
                      FadeIn(self.from_cap, shift=UP * 0.03),
                      self._bump(self.card1["frame"], 1.03),
                      self._bump(self.card2["frame"], 1.03),
                      run_time=0.34)
        self._audit("final growth sketch")


if __name__ == "__main__":
    pass
