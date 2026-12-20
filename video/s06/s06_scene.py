#!/usr/bin/env python3
"""S06 preview: "The prime 2 is a torque" (revised 22-scene script).

Continues from the S04/S05 mathematical state: three columns (1, 3, 5) of
base tiles, each base carrying its exponent as an ExpBadge (every number 1..22
is one physical token, tracked by video/tile_invariants.TileLedger).

Beats, following research/beautiful/EXPLAINER_SCRIPT.md section S06 and
research/beautiful/explainer/CUES.md:

  L1  step 3 -> 6 -> 12; 12 = 3 x 2 x 2 = 3 * 2^2; 12^11 carries 2 x 11 = 22
      twos; generalise to level j x exponent e ("height times exponent");
  L2  "Distance times weight": column 3 rotates 90 degrees into a lever
      (pivot at the odd number 3, marks at distances 1, 2); exponents become
      weights (blue / left pulls down, red / right pulls up); a TorqueMeter
      dial appears;
  L3  column 3 counted one weight at a time: 7 at pivot = 0, 18 R at arm 1
      = -18, 11 L at arm 2 = +22 -> torque +4;
  L4  column 5 lever beside it: 9 at pivot = 0, 22 L at arm 1 = +22, 13 R at
      arm 2 = -26 -> torque -4;
  L5  the two meters slide together: +4 + (-4) = 0, with the 3 s pause;
  L6  column 1 lever (5 cells): 14 at the pivot; 17 R at 1, 15 L at 2, 21 L
      at 3, 19 R at 4, cumulative -17, +13, +76, 0; 14 at the pivot adds 0;
      grand meter 4 - 4 + 0 = 0; the dim "137 = 137" from S03 becomes a full
      check.

All integers are loaded from data/s06_data.json (re-derived from the verified
Lean literal data_n11.json).  Paint order is enforced explicitly with z_index
(backdrops < bases < annotations < badges); no duplicate token is ever created.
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
    check_path, caption,
)
from tile_invariants import TileConservationError, TileLedger  # noqa: E402

TIMING_PATH = Path(os.environ.get("S06_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s06/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s06_data.json"
DATA = json.loads(DATA_PATH.read_text())
LEAN_PATH = ROOT / "research/beautiful/explainer/data_n11.json"
LEAN = json.loads(LEAN_PATH.read_text())

if int(DATA["n"]) != 11 or int(DATA["N"]) != 22:
    raise SystemExit("S06 expects the n = 11, N = 22 board")
if DATA["grand"]["sum"] != 0 or DATA["grand"]["terms"] != [4, -4, 0]:
    raise SystemExit(f"unexpected grand torque data: {DATA['grand']}")
if DATA["twos"] != {"left": 137, "right": 137}:
    raise SystemExit(f"unexpected twos count: {DATA['twos']}")
if int(LEAN["checks"]["prime_exponents"]["2"]["left"]) != 137:
    raise SystemExit("137 twos mismatch against the verified Lean literal")

COLS = DATA["columns"]
BASES = list(DATA["bases"])
EXPS = list(DATA["exponents"])
if sorted(BASES + EXPS) != list(range(1, 23)):
    raise SystemExit("n = 11 tokens are not a permutation of 1..22")

EXP_OF_BASE: dict[int, int] = {}
BASE_OF_EXP: dict[int, int] = {}
SIDE_OF_EXP: dict[int, str] = {}
LEVEL_OF_BASE: dict[int, int] = {}
for _k in ("1", "3", "5"):
    for _c in COLS[_k]["cells"]:
        EXP_OF_BASE[int(_c["cell"])] = int(_c["exp"])
        BASE_OF_EXP[int(_c["exp"])] = int(_c["cell"])
        SIDE_OF_EXP[int(_c["exp"])] = _c["side"]
        LEVEL_OF_BASE[int(_c["cell"])] = int(_c["level"])
if sorted(BASE_OF_EXP) != sorted(EXPS) or sorted(EXP_OF_BASE) != sorted(BASES):
    raise SystemExit("column data taxonomies are inconsistent")

# ---- geometry ----------------------------------------------------------------
TILE = 0.56
BADGE_S = 0.38
BADGE_DX, BADGE_DY = 0.24, 0.18
COL_X = {1: -6.38, 3: -5.60, 5: -4.82}
Y0 = -1.45
DY = 0.66
LEVEL_Y = [Y0 + j * DY for j in range(5)]
LABEL_Y = -1.95
AXIS_X = -6.86

ARM = 0.87
BEAM_Y3, PIV3 = 1.05, -5.45
BEAM_Y5, PIV5 = 1.05, -0.75
BEAM_Y1, PIV1 = -1.55, -5.45
LEVER_TILE = 0.46
LEVER_BADGE = 0.38
WEIGHT_DY = 0.74

M3 = (-2.35, 2.60)
M5 = (2.90, 2.60)
M1 = (0.55, -1.25)
COMBINED = (0.20, 2.90)
GRAND = (4.55, 1.20)
TWOS_BADGE_POS = (5.05, 3.02)

PIVOT_RING = {3: PIV3, 5: PIV5, 1: PIV1}

Z_BACK = -4.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2
Z_BADGE = 1.6


def col_pos(k: int, level: int):
    return np.array([COL_X[k], LEVEL_Y[level], 0.0])


def badge_pos(k: int, level: int):
    return col_pos(k, level) + np.array([BADGE_DX, BADGE_DY, 0.0])


def lever_x(pivot_x: float, level: int) -> float:
    return pivot_x + level * ARM


class S06Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.max_late = 0.0
        self.audit_log = []
        self.layer = {}
        self.role = {}
        self.tokens = {}
        self.backdrops = []
        self.annots = []
        self.levers = {}
        self.dist_labels = {}
        self.arrows = {}
        self.pivot_rings = {}
        self._active_ring = None
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._build_columns()
        self._s_l1()
        self._s_l2()
        self._s_l3()
        self._s_l4()
        self._s_l5()
        self._s_l6()

        drift = self.clock - TOTAL
        if abs(drift) > 0.10:
            print(f"[S06] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S06] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s, "
                  f"drift {drift:+.3f}s, max late {self.max_late:.3f}s")
        self._write_audit(drift)
        print(f"[S06] tile conservation checks passed: {len(self.audit_log)}")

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
        elif dt < -0.06:
            late = -dt
            self.max_late = max(self.max_late, late)
            print(f"[S06] late by {late:.3f}s at t={target:.2f} (actual {now:.2f})")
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
            elif getattr(mob, "is_badge", False):
                mob.set_z_index(Z_BADGE, family=True)
            else:
                mob.set_z_index(Z_EXP, family=True)

    def _tile(self, m: int, state: str, size: float, pos, layer: str | None = None):
        t = NumberTile(m, size=size, state=state)
        t.token_num = int(m)
        t.is_badge = False
        t.move_to(pos)
        if layer is None:
            layer = "base" if state == "base" else "exp"
        self.layer[int(m)] = layer
        self.tokens[int(m)] = t
        return t

    def _badge(self, label: int, side: str, size: float, pos):
        b = ExpBadge(str(label), side, size)
        b.token_num = int(label)
        b.is_badge = True
        b.move_to(pos)
        self.layer[int(label)] = "exp"
        self.tokens[int(label)] = b
        return b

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
        expected = list(range(1, 23))
        missing = [n for n in expected if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(expected))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": 22, "ok": True})
        print(f"[S06] tile OK ({tag}): 22 unique tokens | {self.ledger.summary()}")

    def _audit_roles(self, tag: str):
        b = sorted(n for n, r in self.role.items() if r == "base")
        e = sorted(n for n, r in self.role.items() if r == "exp")
        if b != sorted(BASES) or e != sorted(EXPS):
            raise AssertionError(f"role mismatch at {tag}: base={b} exp={e}")

    def _write_audit(self, drift: float):
        out = {
            "ok": True,
            "scene": "S06",
            "n11": {"bases": BASES, "exponents": EXPS},
            "torques": {
                "3": COLS["3"]["torque"],
                "5": COLS["5"]["torque"],
                "1": COLS["1"]["torque"],
                "grand": DATA["grand"]["terms"],
                "sum": DATA["grand"]["sum"],
            },
            "twos": DATA["twos"],
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": sorted(n for n, r in self.role.items() if r == "base"),
                "exp": sorted(n for n, r in self.role.items() if r == "exp"),
            },
            "timing": {
                "clock": round(self.clock, 4),
                "total": round(TOTAL, 4),
                "drift": round(drift, 4),
                "max_late": round(self.max_late, 4),
                "ok": abs(drift) <= 0.10,
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    def _ring_around(self, mob, color, buff=0.07, sw=2.6):
        r = SurroundingRectangle(mob, color=color, buff=buff, corner_radius=0.09,
                                 stroke_width=sw)
        self._reg(r)
        return r

    def _switch_ring(self, when: float, mob, color, buff=0.07, sw=2.6):
        """Replace the active highlight ring with one around ``mob``."""
        r = self._ring_around(mob, color, buff=buff, sw=sw)
        prev = self._active_ring
        self._active_ring = r
        anims = [Create(r)]
        if prev is not None:
            anims.append(FadeOut(prev))
        self._play_at(when, *anims, run_time=0.30)
        return r

    # --------------------------------------------------------------- header + board
    def _header(self):
        self.chapter = caption("06  ·  THE PRIME 2 IS A TORQUE", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.n11_label = MathTex("n", "=", "11", font_size=44)
        self.n11_label[0].set_color(BLUE)
        self.n11_label[1].set_color(MUTED)
        self.n11_label[2].set_color(GOLD)
        self.n11_label.move_to([5.70, 3.62, 0])
        self._reg(self.n11_label)
        self.add(self.chapter, self.n11_label)

        # Dim "137 = 137" check echoed from S03; brightened at the end of L6.
        chip = FactorChip(2, TWOS, size=0.30, filled=True, text_color=INK)
        eq = MathTex("137", "=", "137", font_size=30)
        eq[0].set_color(TWOS)
        eq[1].set_color(MUTED)
        eq[2].set_color(TWOS)
        ring = Circle(radius=0.17, stroke_color=GREEN, stroke_width=2.4,
                      fill_color="#17251B", fill_opacity=1.0)
        tick = check_path(center=ring.get_center(), scale=0.11, color=GREEN,
                          stroke_width=3.6)
        self.twos_chip = chip
        self.twos_eq = eq
        self.twos_check = VGroup(ring, tick)
        self.twos_badge = VGroup(chip, eq, self.twos_check).arrange(RIGHT, buff=0.15)
        self.twos_badge.move_to([TWOS_BADGE_POS[0], TWOS_BADGE_POS[1], 0.0])
        self.twos_badge.set_opacity(0.30)
        self._reg(self.twos_badge)
        self.add(self.twos_badge)

    def _build_columns(self):
        self.axis_labels = [
            MathTex(str(j), font_size=22, color=MUTED).move_to([AXIS_X, LEVEL_Y[j], 0])
            for j in range(5)
        ]
        self.level_cap = caption("level", size=18, color=MUTED).move_to(
            [AXIS_X + 0.24, LEVEL_Y[4] + 0.44, 0])
        self.axis_group = VGroup(*self.axis_labels, self.level_cap)
        self._reg(self.axis_group)
        self.col_labels = {}
        for k in (1, 3, 5):
            lab = MathTex(str(k), font_size=26, color=INK).move_to([COL_X[k], LABEL_Y, 0])
            self._reg(lab)
            self.col_labels[k] = lab
        self.add(self.axis_group, *self.col_labels.values())

        for k in ("1", "3", "5"):
            for c in COLS[k]["cells"]:
                cell, lvl = int(c["cell"]), int(c["level"])
                t = self._tile(cell, "base", TILE, col_pos(int(k), lvl), "base")
                self.role[cell] = "base"
                self.add(t)
            for c in COLS[k]["cells"]:
                exp, lvl, side = int(c["exp"]), int(c["level"]), c["side"]
                b = self._badge(exp, side, BADGE_S, badge_pos(int(k), lvl))
                self.role[exp] = "exp"
                self.add(b)

        self.ledger = TileLedger(range(1, 23))
        for exp in EXPS:
            self.ledger.move(exp, f"badge:{BASE_OF_EXP[exp]}")
        self._audit("open (S04 state)")
        self._audit_roles("open")

    # ---------------------------------------------------------------- helpers: lever
    def _lever_frame(self, k: int, pivot_x: float, beam_y: float, max_level: int):
        beam = Line([pivot_x - 0.52, beam_y, 0.0],
                    [lever_x(pivot_x, max_level) + 0.55, beam_y, 0.0],
                    stroke_color=INK, stroke_width=4.0, stroke_opacity=0.85)
        tri = Polygon(
            [pivot_x - 0.17, beam_y - 0.03, 0.0],
            [pivot_x + 0.17, beam_y - 0.03, 0.0],
            [pivot_x, beam_y - 0.40, 0.0],
            stroke_color=INK, stroke_width=2.2,
            fill_color="#7A7A7A", fill_opacity=0.95,
        )
        self._reg(beam, "backdrop")
        self._reg(tri, "backdrop")
        self.levers[int(k)] = {"beam": beam, "tri": tri}
        return beam, tri

    def _make_dist_labels(self, k: int, pivot_x: float, beam_y: float):
        labs = {}
        for c in COLS[str(k)]["cells"]:
            lvl = int(c["level"])
            x = lever_x(pivot_x, lvl)
            if lvl == 0:
                y = beam_y + 0.40
            else:
                y = beam_y + (0.40 if c["side"] == "L" else -0.40)
            m = MathTex(str(lvl), font_size=22, color=MUTED).move_to([x, y, 0.0])
            self._reg(m)
            labs[lvl] = m
        self.dist_labels[int(k)] = labs
        return labs

    def _make_weight_arrows(self, k: int, pivot_x: float, beam_y: float):
        arrs = []
        for c in COLS[str(k)]["cells"]:
            lvl = int(c["level"])
            ax = lever_x(pivot_x, lvl) + 0.36
            if c["side"] == "L":
                a = Arrow([ax, beam_y - 0.17, 0.0], [ax, beam_y - 0.48, 0.0],
                          buff=0.0, stroke_color=BLUE, stroke_width=2.6,
                          tip_length=0.12, max_tip_length_to_length_ratio=0.6)
            else:
                a = Arrow([ax, beam_y + 0.17, 0.0], [ax, beam_y + 0.48, 0.0],
                          buff=0.0, stroke_color=RED, stroke_width=2.6,
                          tip_length=0.12, max_tip_length_to_length_ratio=0.6)
            self._reg(a)
            arrs.append(a)
        self.arrows[int(k)] = arrs
        return arrs

    def _form_lever_tokens(self, k: str, pivot_x: float, beam_y: float,
                           path_arc: float = -PI / 2):
        anims = []
        for c in COLS[k]["cells"]:
            lvl, cell, exp, side = int(c["level"]), int(c["cell"]), int(c["exp"]), c["side"]
            x = lever_x(pivot_x, lvl)
            tb = NumberTile(cell, size=LEVER_TILE, state="base").move_to([x, beam_y, 0.0])
            anims.append(Transform(self.tokens[cell], tb, path_arc=path_arc))
            wy = beam_y - WEIGHT_DY if side == "L" else beam_y + WEIGHT_DY
            eb = ExpBadge(str(exp), side, LEVER_BADGE).move_to([x, wy, 0.0])
            anims.append(Transform(self.tokens[exp], eb, path_arc=path_arc))
        return anims

    def _dim_weights(self, k: str, opacity: float = 0.5):
        return [self.tokens[int(c["exp"])].animate.set_opacity(opacity)
                for c in COLS[k]["cells"]]

    # ------------------------------------------------------------------ L1
    def _math_row(self, parts, colors, font_size: float, pos, buff: float = 0.13):
        mobs = []
        for txt, col in zip(parts, colors):
            m = MathTex(txt, font_size=font_size)
            m.set_color(col)
            mobs.append(m)
        g = VGroup(*mobs).arrange(RIGHT, buff=buff)
        g.move_to(pos)
        return g, mobs

    def _s_l1(self):
        c12 = DATA["steps_3_6_12"]["cell12"]
        twos_22 = int(c12["twos"])
        j12 = int(c12["level"])
        e12 = int(c12["exp"])
        if (j12, e12, twos_22) != (2, 11, 22):
            raise SystemExit("unexpected 12^11 data")

        # L1a: balanced threes and fives -> frame columns 3 (TEAL) and 5 (ORANGE)
        self.col3_rect = RoundedRectangle(
            width=0.92, height=2.08, corner_radius=0.12,
            stroke_color=TEAL, stroke_width=2.6, fill_opacity=0.0,
        ).move_to([COL_X[3], -0.79, 0])
        self.col5_rect = RoundedRectangle(
            width=0.92, height=2.08, corner_radius=0.12,
            stroke_color=ORANGE, stroke_width=2.6, fill_opacity=0.0,
        ).move_to([COL_X[5], -0.79, 0])
        for r in (self.col3_rect, self.col5_rect):
            self._reg(r)

        seg = "S06_L1a"
        t_a = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t_a + 0.04),
                      Create(self.col3_rect), Create(self.col5_rect),
                      self._bump(self.col_labels[3], 1.10),
                      self._bump(self.col_labels[5], 1.10),
                      run_time=0.42)
        w3 = self._cue(seg, ["threes", "3"], 0.40)
        self._play_at(max(self._now() + 0.02, w3 - 0.06),
                      self._bump(self.col3_rect, 1.03),
                      self._bump(self.col_labels[3], 1.10),
                      *[self._bump(self.tokens[m], 1.06) for m in (3, 6, 12)],
                      run_time=0.36)
        w5 = self._cue(seg, ["fives", "5"], 0.68)
        self._play_at(max(self._now() + 0.02, w5 - 0.06),
                      self._bump(self.col5_rect, 1.03),
                      self._bump(self.col_labels[5], 1.10),
                      *[self._bump(self.tokens[m], 1.06) for m in (5, 10, 20)],
                      run_time=0.36)

        # L1b: why haven't we balanced the twos? -> the dim 137 badge pulses
        seg = "S06_L1b"
        t_b = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t_b + 0.02),
                      FadeOut(self.col3_rect), FadeOut(self.col5_rect),
                      run_time=0.30)
        w_twos = self._cue(seg, ["twos", "22", "2"], 0.58)
        self._play_at(max(self._now() + 0.02, w_twos - 0.08),
                      self._bump(self.twos_badge, 1.10),
                      run_time=0.40)

        # L1c: Look at twelve -> ring the 12 cell (level 2 of column 3)
        seg = "S06_L1c"
        t_c = SEG[seg]["start"]
        w12 = self._cue(seg, ["12", "twelve"], 0.55)
        self.ring12 = self._ring_around(self.tokens[12], TWOS, buff=0.07, sw=2.8)
        self._play_at(max(self._now() + 0.02, w12 - 0.05),
                      Create(self.ring12), self._bump(self.tokens[12], 1.14),
                      run_time=0.34)

        # L1d: step from 3 to 6 to 12 (two doublings)
        seg = "S06_L1d"
        t_d = SEG[seg]["start"]
        self.steps_eq = MathTex("3", r"\xrightarrow{\times 2}", "6",
                                r"\xrightarrow{\times 2}", "12", font_size=46)
        for idx, col in ((0, INK), (1, GOLD), (2, INK), (3, GOLD), (4, TWOS)):
            self.steps_eq[idx].set_color(col)
        self.steps_eq.move_to([1.15, 1.80, 0])
        self._reg(self.steps_eq)
        self._play_at(max(self._now() + 0.02, t_d + 0.00),
                      FadeIn(self.steps_eq, shift=UP * 0.03),
                      self._bump(self.tokens[3], 1.14),
                      run_time=0.26)
        w_two = self._cue(seg, ["two", "doublings"], 0.22)
        self._play_at(max(self._now() + 0.02, w_two - 0.04),
                      self._bump(self.tokens[6], 1.14), run_time=0.34)
        w_three = self._cue(seg, ["three"], 0.76)
        self._play_at(max(self._now() + 0.02, w_three - 0.04),
                      self._bump(self.tokens[12], 1.16), run_time=0.34)

        # L1e: 12 = 3 x 2 x 2 = 3 * 2^2
        seg = "S06_L1e"
        t_e = SEG[seg]["start"]
        parts = ["12", "=", "3", r"\times", "2", r"\times", "2", "=", "3",
                 r"\cdot", "2^2"]
        colors = [INK, MUTED, INK, MUTED, TWOS, MUTED, TWOS, MUTED, INK,
                  MUTED, TWOS]
        self.eq12, self.eq12_parts = self._math_row(parts, colors, 44,
                                                    [1.10, 1.00, 0])
        self._reg(self.eq12)
        self._play_at(max(self._now() + 0.02, t_e + 0.02),
                      FadeIn(self.eq12, shift=UP * 0.03), run_time=0.40)
        self.j2_label = caption(f"level j = {j12}", size=22, color=TWOS)
        self.j2_label.next_to(self.eq12_parts[-1], DOWN, buff=0.16)
        self._reg(self.j2_label)
        w_tw = self._cue(seg, ["twos", "2"], 0.72)
        self._play_at(max(self._now() + 0.02, w_tw - 0.06),
                      FadeIn(self.j2_label, scale=0.85),
                      self._bump(self.tokens[12], 1.10),
                      run_time=0.34)

        # L1f: 12^11 -> 2 x 11 = 22 twos
        seg = "S06_L1f"
        t_f = SEG[seg]["start"]
        self.line1211, self.line1211_parts = self._math_row(
            ["12^{11}", ":", "2", r"\times", "11", "=", str(twos_22)],
            [INK, MUTED, TWOS, MUTED, GOLD, MUTED, TWOS],
            44, [0.95, 0.10, 0],
        )
        self.twos_word = caption("twos", size=34, color=TWOS)
        self.twos_word.next_to(self.line1211, RIGHT, buff=0.18)
        self.line1211_full = VGroup(self.line1211, self.twos_word)
        self._reg(self.line1211)
        self._reg(self.twos_word)
        self._play_at(max(self._now() + 0.02, t_f + 0.02),
                      FadeIn(self.line1211, shift=UP * 0.03),
                      FadeIn(self.twos_word, shift=UP * 0.03),
                      self._bump(self.tokens[12], 1.10),
                      self._bump(self.tokens[e12], 1.12),
                      run_time=0.40)
        w22 = self._cue(seg, ["22", "two"], 0.60)
        self._play_at(max(self._now() + 0.02, w22 - 0.04),
                      self._bump(self.line1211_full, 1.06),
                      self._bump(self.tokens[e12], 1.08),
                      run_time=0.34)

        # L1g: we can read that straight off the board
        seg = "S06_L1g"
        t_g = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t_g + 0.05),
                      self._bump(self.tokens[12], 1.12),
                      self._bump(self.tokens[e12], 1.12),
                      run_time=0.40)

        # L1h: height times exponent -> general j x e
        seg = "S06_L1h"
        t_h = SEG[seg]["start"]
        self.gen_cap = caption("height × exponent", size=32, color=INK).move_to(
            [1.10, -0.55, 0])
        self.gen_eq, self.gen_eq_parts = self._math_row(
            ["j", r"\times", "e", "=", str(j12), r"\times", str(e12), "=",
             f"{twos_22}"],
            [INK, MUTED, INK, MUTED, TWOS, MUTED, GOLD, MUTED, TWOS],
            42, [1.10, -1.28, 0],
        )
        self.gen_twos = caption("twos", size=32, color=TWOS)
        self.gen_twos.next_to(self.gen_eq, RIGHT, buff=0.16)
        self.gen_full = VGroup(self.gen_eq, self.gen_twos)
        self._reg(self.gen_cap)
        self._reg(self.gen_eq)
        self._reg(self.gen_twos)
        self._play_at(max(self._now() + 0.02, t_h - 0.42),
                      FadeIn(self.gen_cap, shift=UP * 0.04),
                      FadeIn(self.gen_eq, shift=UP * 0.04),
                      FadeIn(self.gen_twos, shift=UP * 0.04),
                      run_time=0.38)
        w_h = self._cue(seg, ["height"], 0.10)
        self._play_at(max(self._now() + 0.02, w_h - 0.04),
                      self._bump(self.tokens[12], 1.12), run_time=0.32)
        w_e = self._cue(seg, ["exponent"], 0.42)
        self._play_at(max(self._now() + 0.02, w_e - 0.04),
                      self._bump(self.tokens[e12], 1.14),
                      self._bump(self.gen_full, 1.05), run_time=0.32)
        self._audit("L1 callout: 12 = 3 x 2 x 2 -> 22 twos; j x e")
        self._audit_roles("L1 done")
        self.l1_objs = [self.steps_eq, self.eq12, self.j2_label, self.line1211,
                        self.twos_word, self.gen_cap, self.gen_eq, self.gen_twos,
                        self.ring12]

    # ------------------------------------------------------------------ L2
    def _s_l2(self):
        # L2a: distance times weight (bridge caption); clear the L1 callout
        seg = "S06_L2a"
        t_a = SEG[seg]["start"]
        self.dist_cap = caption("distance × weight", size=40, color=INK).move_to(
            [1.10, 1.50, 0])
        self._reg(self.dist_cap)
        self._play_at(max(self._now() + 0.02, t_a + 0.02),
                      *[FadeOut(o) for o in self.l1_objs],
                      FadeIn(self.dist_cap, shift=UP * 0.04),
                      run_time=0.38)

        # L2b: "That sounds like a lever." -> empty lever frame for column 3
        seg = "S06_L2b"
        t_b = SEG[seg]["start"]
        beam3, tri3 = self._lever_frame(3, PIV3, BEAM_Y3, 2)
        self.lever3_label = caption("column 3", size=24, color=MUTED,
                                    weight="BOLD").move_to([PIV3, 2.15, 0])
        self._reg(self.lever3_label)
        self._play_at(max(self._now() + 0.02, t_b + 0.02),
                      FadeOut(self.dist_cap), FadeOut(self.col_labels[3]),
                      Create(beam3), FadeIn(tri3), FadeIn(self.lever3_label),
                      run_time=0.44)

        # L2c: tip column 3 sideways into the lever (pivot at the odd number 3)
        seg = "S06_L2c"
        t_c = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t_c + 0.02),
                      *self._form_lever_tokens("3", PIV3, BEAM_Y3, path_arc=-PI / 2),
                      self._bump(self.lever3_label, 1.08),
                      run_time=0.90)
        self._play(*self._dim_weights("3", 0.50), run_time=0.22)
        labs3 = self._make_dist_labels(3, PIV3, BEAM_Y3)
        self._play_at(max(self._now() + 0.02, t_c + 1.16),
                      *[FadeIn(m, scale=0.8) for m in labs3.values()],
                      run_time=0.28)
        self._audit("lever 3 formed")
        self._audit_roles("lever 3")

        self.pivot_rings[3] = self._ring_around(self.tokens[3], GOLD, buff=0.06, sw=2.4)
        w_piv = self._cue(seg, ["pivot"], 0.55)
        self._play_at(max(self._now() + 0.02, w_piv - 0.06),
                      Create(self.pivot_rings[3]),
                      self._bump(self.tokens[3], 1.16),
                      self._bump(self.levers[3]["tri"], 1.08),
                      run_time=0.38)
        w_odd = self._cue(seg, ["odd", "number"], 0.80)
        self._play_at(max(self._now() + 0.02, w_odd - 0.05),
                      self._bump(self.tokens[3], 1.14),
                      self._bump(self.pivot_rings[3], 1.10),
                      run_time=0.34)

        # L2d: two sides push in opposite directions -> arrows + legend
        seg = "S06_L2d"
        t_d = SEG[seg]["start"]
        arrows3 = self._make_weight_arrows(3, PIV3, BEAM_Y3)
        self._build_legend()
        self._play_at(max(self._now() + 0.02, t_d + 0.02),
                      *[FadeIn(a) for a in arrows3],
                      FadeIn(self.legend, shift=UP * 0.04),
                      run_time=0.40)
        w_push = self._cue(seg, ["push", "opposite"], 0.50)
        self._play_at(max(self._now() + 0.02, w_push - 0.05),
                      *[self._bump(a, 1.14) for a in arrows3],
                      run_time=0.32)
        w_opp = self._cue(seg, ["opposite", "directions"], 0.74)
        self._play_at(max(self._now() + 0.02, w_opp - 0.05),
                      *[self._bump(self.tokens[int(c["exp"])], 1.09)
                        for c in COLS["3"]["cells"]],
                      run_time=0.34)

        # L2e: "We'll call the net turning effect torque." -> meter 3 appears
        seg = "S06_L2e"
        t_e = SEG[seg]["start"]
        self.meters = {}
        self.meter3 = TorqueMeter(0, vmin=-20, vmax=20, label="torque").move_to(
            [M3[0], M3[1], 0])
        self._reg(self.meter3)
        self.meters[3] = self.meter3
        self._play_at(max(self._now() + 0.02, t_e + 0.03),
                      FadeIn(self.meter3, scale=0.85), run_time=0.38)
        w_tor = self._cue(seg, ["torque"], 0.66)
        self._play_at(max(self._now() + 0.02, w_tor - 0.05),
                      self._bump(self.meter3, 1.08), run_time=0.34)

        # L2f: balanced altogether = twos matched
        seg = "S06_L2f"
        t_f = SEG[seg]["start"]
        self.bal_cap = caption("balanced:  torque 0  =  twos matched", size=30,
                               color=INK).move_to([1.05, -0.30, 0])
        self._reg(self.bal_cap)
        self._play_at(max(self._now() + 0.02, t_f + 0.05),
                      FadeIn(self.bal_cap, shift=UP * 0.04), run_time=0.38)
        w_tw = self._cue(seg, ["twos"], 0.86)
        self._play_at(max(self._now() + 0.02, w_tw - 0.05),
                      self._bump(self.twos_badge, 1.10), run_time=0.36)

    def _build_legend(self):
        arrL = Arrow([0.95, 0.72, 0.0], [0.95, 0.46, 0.0], buff=0.0,
                     stroke_color=BLUE, stroke_width=2.6, tip_length=0.12,
                     max_tip_length_to_length_ratio=0.6)
        txtL = caption("left side (blue) pulls down   +", size=21, color=BLUE)
        txtL.next_to(arrL, RIGHT, buff=0.14)
        arrR = Arrow([0.95, 0.00, 0.0], [0.95, 0.26, 0.0], buff=0.0,
                     stroke_color=RED, stroke_width=2.6, tip_length=0.12,
                     max_tip_length_to_length_ratio=0.6)
        txtR = caption("right side (red) pulls up   −", size=21, color=RIGHT_C)
        txtR.next_to(arrR, RIGHT, buff=0.14)
        self.legend = VGroup(arrL, txtL, arrR, txtR)
        self._reg(self.legend)

    # ------------------------------------------------------------------ L3
    def _s_l3(self):
        # formula under meter 3: 0 - 18 + 22 = +4 (revealed piece by piece)
        self.formula3, self.f3 = self._math_row(
            ["0", "-18", "+22", "= +4"],
            [MUTED, RIGHT_C, BLUE, INK], 32, [M3[0], 1.92, 0], buff=0.18,
        )
        for p in self.f3:
            p.set_opacity(0.0)
        self._reg(self.formula3)
        self.add(self.formula3)

        seg = "S06_L3a"
        t_a = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t_a + 0.02),
                      FadeOut(self.bal_cap),
                      self.f3[0].animate.set_opacity(1.0),
                      run_time=0.22)
        w3 = self._cue(seg, ["3", "three"], 0.08)
        self._play_at(max(self._now() + 0.02, w3 - 0.05),
                      self._bump(self.lever3_label, 1.08),
                      self._bump(self.pivot_rings[3], 1.08),
                      run_time=0.32)
        w7 = self._cue(seg, ["7"], 0.40)
        when = max(self._now() + 0.02, w7 - 0.06)
        self._switch_ring(when, self.tokens[7], BLUE)
        self._wait_to(self._now())
        self.tokens[7].set_opacity(1.0)
        self._play(self._bump(self.tokens[7], 1.12),
                   self._bump(self.meters[3], 1.05), run_time=0.30)
        w0 = self._cue(seg, ["0", "zero", "counts"], 0.78)
        self._play_at(max(self._now() + 0.02, w0 - 0.05),
                      self._bump(self.meter3, 1.05), run_time=0.30)

        seg = "S06_L3b"
        t_b = SEG[seg]["start"]
        w18 = self._cue(seg, ["18"], 0.06)
        when = max(self._now() + 0.02, w18 - 0.05)
        self._switch_ring(when, self.tokens[18], RED)
        self._wait_to(self._now())
        self.tokens[18].set_opacity(1.0)
        self._play(self._bump(self.tokens[18], 1.12),
                   self._bump(self.dist_labels[3][1], 1.30), run_time=0.30)
        w_arm = self._cue(seg, ["arm"], 0.38)
        self._play_at(max(self._now() + 0.02, w_arm - 0.05),
                      self._bump(self.dist_labels[3][1], 1.25), run_time=0.30)
        w_minus = self._cue(seg, ["minus"], 0.55)
        self._play_at(max(self._now() + 0.02, w_minus - 0.05),
                      self.meter3.anim_to(-18, 0.58),
                      self.f3[1].animate.set_opacity(1.0),
                      run_time=0.58)

        seg = "S06_L3c"
        t_c = SEG[seg]["start"]
        w11 = self._cue(seg, ["11"], 0.06)
        when = max(self._now() + 0.02, w11 - 0.05)
        self._switch_ring(when, self.tokens[11], BLUE)
        self._wait_to(self._now())
        self.tokens[11].set_opacity(1.0)
        self._play(self._bump(self.tokens[11], 1.12),
                   self._bump(self.dist_labels[3][2], 1.30), run_time=0.30)
        w_arm = self._cue(seg, ["arm"], 0.36)
        self._play_at(max(self._now() + 0.02, w_arm - 0.05),
                      self._bump(self.dist_labels[3][2], 1.25), run_time=0.30)
        w_plus = self._cue(seg, ["plus"], 0.50)
        self._play_at(max(self._now() + 0.02, w_plus - 0.05),
                      self.meter3.anim_to(4, 0.60),
                      self.f3[2].animate.set_opacity(1.0),
                      run_time=0.60)

        seg = "S06_L3d"
        t_d = SEG[seg]["start"]
        self.cap3 = VGroup(
            caption("torque", size=24, color=MUTED),
            MathTex("+4", font_size=34, color=BLUE),
        ).arrange(RIGHT, buff=0.12).move_to([M3[0], 1.48, 0])
        self._reg(self.cap3)
        w4 = self._cue(seg, ["four"], 0.35)
        self.f3[3].set_opacity(1.0)
        self._play_at(max(self._now() + 0.02, w4 - 0.06),
                      FadeIn(self.cap3, scale=0.9),
                      self._bump(self.meter3, 1.07),
                      self._bump(self.formula3, 1.04),
                      run_time=0.36)
        self._audit("lever 3 torque +4")
        self._audit_roles("lever 3 counted")

    # ------------------------------------------------------------------ L4
    def _s_l4(self):
        self.formula5, self.f5 = self._math_row(
            ["0", "+22", "-26", "= -4"],
            [MUTED, BLUE, RIGHT_C, INK], 32, [M5[0], 1.92, 0], buff=0.18,
        )
        for p in self.f5:
            p.set_opacity(0.0)
        self._reg(self.formula5)
        self.add(self.formula5)

        seg = "S06_L4a"
        t_a = SEG[seg]["start"]
        beam5, tri5 = self._lever_frame(5, PIV5, BEAM_Y5, 2)
        self.lever5_label = caption("column 5", size=24, color=MUTED,
                                    weight="BOLD").move_to([0.12, -0.30, 0])
        self._reg(self.lever5_label)
        labs5 = self._make_dist_labels(5, PIV5, BEAM_Y5)
        arrows5 = self._make_weight_arrows(5, PIV5, BEAM_Y5)
        self._play_at(max(self._now() + 0.02, t_a + 0.02),
                      *[FadeOut(o) for o in (self._active_ring, self.legend) if o is not None],
                      FadeOut(self.col_labels[5]),
                      Create(beam5), FadeIn(tri5), FadeIn(self.lever5_label),
                      *self._form_lever_tokens("5", PIV5, BEAM_Y5, path_arc=-PI / 2),
                      run_time=0.66)
        self._active_ring = None
        self._play(*self._dim_weights("5", 0.50),
                   *[FadeIn(m, scale=0.8) for m in labs5.values()],
                   *[FadeIn(a) for a in arrows5], run_time=0.16)
        self._audit("lever 5 formed")
        self._audit_roles("lever 5")

        self.pivot_rings[5] = self._ring_around(self.tokens[5], GOLD, buff=0.06, sw=2.4)
        self.meter5 = TorqueMeter(0, vmin=-30, vmax=30, label="torque").move_to(
            [M5[0], M5[1], 0])
        self._reg(self.meter5)
        self.meters[5] = self.meter5
        self._play_at(max(self._now() + 0.02, t_a + 0.90),
                      FadeIn(self.meter5, scale=0.85),
                      Create(self.pivot_rings[5]),
                      self.f5[0].animate.set_opacity(1.0),
                      run_time=0.22)
        w9 = self._cue(seg, ["9"], 0.38)
        when = max(self._now() + 0.02, w9 - 0.05)
        self._switch_ring(when, self.tokens[9], RED)
        self._wait_to(self._now())
        self.tokens[9].set_opacity(1.0)
        self._play(self._bump(self.tokens[9], 1.12),
                   self._bump(self.meter5, 1.05), run_time=0.26)

        seg = "S06_L4b"
        t_b = SEG[seg]["start"]
        w22 = self._cue(seg, ["22"], 0.06)
        when = max(self._now() + 0.02, w22 - 0.05)
        self._switch_ring(when, self.tokens[22], BLUE)
        self._wait_to(self._now())
        self.tokens[22].set_opacity(1.0)
        self._play(self._bump(self.tokens[22], 1.12),
                   self._bump(self.dist_labels[5][1], 1.30), run_time=0.30)
        w_arm = self._cue(seg, ["arm"], 0.38)
        self._play_at(max(self._now() + 0.02, w_arm - 0.05),
                      self._bump(self.dist_labels[5][1], 1.25), run_time=0.30)
        w_plus = self._cue(seg, ["plus"], 0.65)
        self._play_at(max(self._now() + 0.02, w_plus - 0.05),
                      self.meter5.anim_to(22, 0.58),
                      self.f5[1].animate.set_opacity(1.0),
                      run_time=0.58)

        seg = "S06_L4c"
        t_c = SEG[seg]["start"]
        w13 = self._cue(seg, ["13"], 0.06)
        when = max(self._now() + 0.02, w13 - 0.05)
        self._switch_ring(when, self.tokens[13], RED)
        self._wait_to(self._now())
        self.tokens[13].set_opacity(1.0)
        self._play(self._bump(self.tokens[13], 1.12),
                   self._bump(self.dist_labels[5][2], 1.30), run_time=0.30)
        w_arm = self._cue(seg, ["arm"], 0.36)
        self._play_at(max(self._now() + 0.02, w_arm - 0.05),
                      self._bump(self.dist_labels[5][2], 1.25), run_time=0.30)
        w_minus = self._cue(seg, ["minus"], 0.55)
        self._play_at(max(self._now() + 0.02, w_minus - 0.05),
                      self.meter5.anim_to(-4, 0.60),
                      self.f5[2].animate.set_opacity(1.0),
                      run_time=0.60)

        seg = "S06_L4d"
        t_d = SEG[seg]["start"]
        self.cap5 = VGroup(
            caption("torque", size=24, color=MUTED),
            MathTex("-4", font_size=34, color=RIGHT_C),
        ).arrange(RIGHT, buff=0.12).move_to([M5[0], 1.48, 0])
        self._reg(self.cap5)
        w4 = self._cue(seg, ["four"], 0.45)
        self.f5[3].set_opacity(1.0)
        self._play_at(max(self._now() + 0.02, w4 - 0.06),
                      FadeIn(self.cap5, scale=0.9),
                      self._bump(self.meter5, 1.07),
                      self._bump(self.formula5, 1.04),
                      run_time=0.36)
        self._audit("lever 5 torque -4")
        self._audit_roles("lever 5 counted")

    # ------------------------------------------------------------------ L5
    def _s_l5(self):
        seg = "S06_L5a"
        t_a = SEG[seg]["start"]
        w4 = self._cue(seg, ["4"], 0.06)
        self._play_at(max(self._now() + 0.02, w4 - 0.05),
                      self._bump(self.formula3[3], 1.12),
                      self._bump(self.formula5[3], 1.12),
                      self._bump(self.cap3[1], 1.14),
                      self._bump(self.cap5[1], 1.14),
                      run_time=0.34)
        w_minus = self._cue(seg, ["minus"], 0.45)
        self._play_at(max(self._now() + 0.02, w_minus - 0.05),
                      self._bump(self.meter5, 1.06),
                      self._bump(self.formula5[3], 1.10),
                      run_time=0.32)

        seg = "S06_L5b"
        t_b = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t_b + 0.02),
                      self.meter3.animate.move_to([-0.26, COMBINED[1], 0]),
                      self.meter5.animate.move_to([0.66, COMBINED[1], 0]),
                      *[FadeOut(o) for o in (self.active_ring_or_none(), self.formula3,
                                             self.formula5, self.cap3, self.cap5)
                        if o is not None],
                      run_time=0.52)
        self._active_ring = None
        self.combined_meter = TorqueMeter(0, vmin=-10, vmax=10, label="").move_to(
            [COMBINED[0], COMBINED[1], 0])
        self._reg(self.combined_meter)
        self.combined_eq, self.ceq_parts = self._math_row(
            ["+4", "+", "(-4)", "=", "0"],
            [BLUE, MUTED, RIGHT_C, MUTED, INK], 34, [COMBINED[0], 3.58, 0],
            buff=0.16,
        )
        self._reg(self.combined_eq)
        self._play_at(max(self._now() + 0.02, t_b + 0.58),
                      FadeOut(self.meter3), FadeOut(self.meter5),
                      FadeIn(self.combined_meter, scale=0.85),
                      FadeIn(self.combined_eq, shift=UP * 0.03),
                      run_time=0.40)
        self._audit("meters cancel: +4 + (-4) = 0")
        self._audit_roles("L4+L5 done")

        # gentle pulse in the middle of the 3 s pause
        pause_pulse = min(self._now() + 1.10, SEG["S06_L6a"]["start"] - 1.10)
        self._play_at(max(self._now() + 0.02, pause_pulse),
                      self._bump(self.combined_meter, 1.06),
                      self._bump(self.combined_eq, 1.04),
                      run_time=0.46)

    def active_ring_or_none(self):
        return self._active_ring

    # ------------------------------------------------------------------ L6
    def _s_l6(self):
        self.formula1, self.f1 = self._math_row(
            ["-17", "+30", "+63", "-76", "= 0"],
            [RIGHT_C, BLUE, BLUE, RIGHT_C, INK], 28, [0.75, -2.02, 0], buff=0.14,
        )
        for p in self.f1:
            p.set_opacity(0.0)
        self._reg(self.formula1)
        self.add(self.formula1)

        seg = "S06_L6a"
        t_a = SEG[seg]["start"]
        beam1, tri1 = self._lever_frame(1, PIV1, BEAM_Y1, 4)
        self.lever1_label = caption("column 1", size=24, color=MUTED,
                                    weight="BOLD").move_to([PIV1, -0.55, 0])
        self._reg(self.lever1_label)
        labs1 = self._make_dist_labels(1, PIV1, BEAM_Y1)
        arrows1 = self._make_weight_arrows(1, PIV1, BEAM_Y1)
        self._play_at(max(self._now() + 0.02, t_a + 0.03),
                      FadeOut(self.axis_group), FadeOut(self.col_labels[1]),
                      Create(beam1), FadeIn(tri1), FadeIn(self.lever1_label),
                      *self._form_lever_tokens("1", PIV1, BEAM_Y1, path_arc=-PI / 2),
                      run_time=0.95)
        self._play(*self._dim_weights("1", 0.50),
                   *[FadeIn(m, scale=0.8) for m in labs1.values()],
                   *[FadeIn(a) for a in arrows1], run_time=0.22)
        self.pivot_rings[1] = self._ring_around(self.tokens[1], GOLD, buff=0.06, sw=2.4)
        self.meter1 = TorqueMeter(0, vmin=-80, vmax=80, label="torque").move_to(
            [M1[0], M1[1], 0])
        self._reg(self.meter1)
        self.meters[1] = self.meter1
        self._play_at(max(self._now() + 0.02, t_a + 1.32),
                      FadeIn(self.meter1, scale=0.85),
                      Create(self.pivot_rings[1]),
                      run_time=0.28)
        self._audit("lever 1 formed")
        self._audit_roles("lever 1")

        w_two = self._cue(seg, ["powers", "2"], 0.72)
        self._play_at(max(self._now() + 0.02, w_two - 0.05),
                      self._bump(self.lever1_label, 1.08),
                      self._bump(self.twos_badge, 1.08),
                      run_time=0.32)

        # L6b: the four upper cells counted one by one
        seg = "S06_L6b"
        t_b = SEG[seg]["start"]
        upper = [c for c in COLS["1"]["cells"] if int(c["level"]) >= 1]
        cues = {
            "17": self._cue(seg, ["17"], 0.25),
            "15": self._cue(seg, ["15"], 0.46),
            "21": self._cue(seg, ["21"], 0.64),
            "19": self._cue(seg, ["19"], 0.84),
        }
        cum = [int(c["term"]) for c in upper]
        running = 0
        prev_ring = None
        for idx, c in enumerate(upper):
            lvl, exp, side = int(c["level"]), int(c["exp"]), c["side"]
            running += cum[idx]
            when = cues[str(exp)]
            ring = self._ring_around(self.tokens[exp],
                                     BLUE if side == "L" else RED, buff=0.06, sw=2.4)
            self.tokens[exp].set_opacity(1.0)
            anims = [
                Create(ring),
                self._bump(self.tokens[exp], 1.12),
                self._bump(self.dist_labels[1][lvl], 1.30),
                self.meter1.anim_to(running, 0.55),
                self.f1[idx].animate.set_opacity(1.0),
            ]
            if prev_ring is not None:
                anims.append(FadeOut(prev_ring))
            self._play_at(max(self._now() + 0.02, when - 0.05),
                          *anims, run_time=0.55)
            prev_ring = ring
            self._active_ring = ring

        # L6c: they balance to exactly zero
        seg = "S06_L6c"
        t_c = SEG[seg]["start"]
        w_zero = self._cue(seg, ["zero"], 0.55)
        self.f1[4].set_opacity(1.0)
        ring_fade = [FadeOut(prev_ring)] if prev_ring is not None else []
        self._play_at(max(self._now() + 0.02, w_zero - 0.06),
                      self._bump(self.meter1, 1.08),
                      self._bump(self.formula1, 1.04),
                      *ring_fade,
                      run_time=0.40)
        self._active_ring = None
        self._audit("lever 1 torque 0")
        self._audit_roles("lever 1 counted")

        # L6d: 14 at the pivot adds nothing
        seg = "S06_L6d"
        t_d = SEG[seg]["start"]
        w14 = self._cue(seg, ["14"], 0.06)
        self._switch_ring(max(self._now() + 0.02, w14 - 0.05), self.tokens[14], GOLD)
        self._wait_to(self._now())
        self.tokens[14].set_opacity(1.0)
        self._play(self._bump(self.tokens[14], 1.14),
                   self._bump(self.meter1, 1.04), run_time=0.30)
        w_piv = self._cue(seg, ["pivot"], 0.60)
        self._play_at(max(self._now() + 0.02, w_piv - 0.05),
                      self._bump(self.tokens[1], 1.14),
                      self._bump(self.lever1_label, 1.08),
                      run_time=0.32)
        self.cap14 = caption("arm 0  →  0 torque", size=24, color=MUTED).move_to(
            [PIV1, -2.78, 0])
        self._reg(self.cap14)
        w_nothing = self._cue(seg, ["nothing"], 0.78)
        self._play_at(max(self._now() + 0.02, w_nothing - 0.06),
                      FadeIn(self.cap14, shift=UP * 0.04),
                      self._bump(self.meter1, 1.05),
                      run_time=0.34)

        # L6e: grand meter 4 - 4 + 0 = 0
        seg = "S06_L6e"
        t_e = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t_e + 0.02),
                      self.combined_meter.animate.move_to([GRAND[0], GRAND[1], 0]),
                      FadeOut(self.combined_eq),
                      FadeOut(self.cap14),
                      FadeOut(self._active_ring) if self._active_ring is not None else VMobject(),
                      run_time=0.66)
        self._active_ring = None
        self.grand_eq, self.geq_parts = self._math_row(
            ["4", "-", "4", "+", "0", "=", "0"],
            [BLUE, MUTED, RIGHT_C, MUTED, MUTED, MUTED, INK], 34,
            [GRAND[0], 0.22, 0], buff=0.14,
        )
        self._reg(self.grand_eq)
        self.grand_cap = caption("total torque", size=20, color=MUTED).move_to(
            [GRAND[0], 1.82, 0])
        self._reg(self.grand_cap)
        w_zero = self._cue(seg, ["zero"], 0.55)
        self._play_at(max(self._now() + 0.02, w_zero - 0.08),
                      FadeIn(self.grand_eq, shift=UP * 0.03),
                      FadeIn(self.grand_cap, shift=UP * 0.03),
                      self._bump(self.combined_meter, 1.08),
                      run_time=0.40)
        self._audit("grand total 4 - 4 + 0 = 0")
        self._audit_roles("grand meter")

        # L6f: the dim "137 = 137" becomes a full check
        seg = "S06_L6f"
        t_f = SEG[seg]["start"]
        w_137 = self._cue(seg, ["137", "hundred"], 0.38)
        self.twos_glow = SurroundingRectangle(
            self.twos_badge, color=TWOS, buff=0.11, corner_radius=0.12,
            stroke_width=2.8,
        )
        self._reg(self.twos_glow)
        self._play_at(max(self._now() + 0.02, w_137 - 0.12),
                      self.twos_badge.animate.set_opacity(1.0),
                      Create(self.twos_glow),
                      run_time=0.46)
        w_tw = self._cue(seg, ["twos"], 0.80)
        self._play_at(max(self._now() + 0.02, w_tw - 0.06),
                      self._bump(self.twos_badge, 1.06),
                      self._bump(self.grand_eq, 1.04),
                      run_time=0.36)
        self._audit("final tableau: 137 = 137 checked")
        self._audit_roles("final")

        # hold, then gentle fade
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.80))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.66)
        self._wait_to(TOTAL)
