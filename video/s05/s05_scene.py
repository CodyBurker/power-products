#!/usr/bin/env python3
"""S05 preview: "Two ladders, and a count".

Continues from the mathematical state of S04 (columns 1, 3, 5 hold the eleven
bases; the eleven exponents are being assigned) and studies the complete set of
available exponents.  The scene:

  1. returns the six assigned exponents to the pool, showing all 22 numbers
     accounted for exactly once (11 bases + 11 exponents);
  2. sends the exponent tokens back to their short odd-part columns, motivates
     the cutoff 4k <= 22 (k <= 5.5) with concrete columns 5 and 7;
  3. forms the odd ladder 7..21 and the even ladder 14, 18, 22 by doubling the
     eligible bottom rungs; shows +2 / +4 steps and the cutoff 26 > 22;
  4. counts 11 bases and 11 exponents, then lines them into 11 one-to-one
     pairs explicitly marked "for counting only, not the powers";
  5. lets n sweep 9 -> 15 with a moving quarter line, live counters, columns
     crossing from exponents to bases, and the exact d = bases - n readout;
  6. shows four concrete example cards (12, 13, 14, 15) before the mod-4
     table, and closes with ladders right / d-table left and |bases - n| <= 1.

All numbers for n = 11 and for the sweep come from data/s05_data.json (exact
integer arithmetic, n = 11 cross-checked against the verified Lean literal
data_n11.json).  Every number on the board is a single physical token; an audit
asserts each active number appears on exactly one visible token at checkpoints.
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
sys.path.insert(0, str(HERE))
from components import (  # noqa: E402
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, TEAL, ORANGE, GREEN,
    SILVER, SLATE, TWOS, NumberTile, FactorChip, ExpBadge, check_path, caption,
    side_label,
)

TIMING_PATH = Path(os.environ.get("S05_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s05/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s05_data.json"
DATA = json.loads(DATA_PATH.read_text())
N11 = DATA["n11"]
if int(N11["n"]) != 11 or int(N11["N"]) != 22:
    raise SystemExit("S05 expects the n = 11 board as the main example")
if N11["count_bases"] != 11 or N11["count_exps"] != 11 or N11["d"] != 0:
    raise SystemExit("n = 11 count check failed")
if sorted(N11["bases"] + N11["exponents"]) != list(range(1, 23)):
    raise SystemExit("n = 11 board is not a permutation of 1..22")
if N11["ladder_O"] != [7, 9, 11, 13, 15, 17, 19, 21]:
    raise SystemExit("unexpected ladder O")
if N11["ladder_V"] != [14, 18, 22]:
    raise SystemExit("unexpected ladder V")
SWEEP = {int(b["n"]): b for b in DATA["sweep"]}
for _n in range(9, 16):
    if _n not in SWEEP:
        raise SystemExit(f"missing sweep data for n={_n}")
CARDS = {int(c["n"]): c for c in DATA["cards"]}

# ---- geometry (n = 11 board) -------------------------------------------------
TILE = 0.60
BADGE_S = 0.40
BADGE_DX, BADGE_DY = 0.29, 0.21
COL_KEYS = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21]
PITCH = 0.72
X0 = -6.40
COL_X = {k: X0 + i * PITCH for i, k in enumerate(COL_KEYS)}
Y0 = -1.78
DY = 0.69
LEVEL_Y = [Y0 + j * DY for j in range(5)]
LABEL_Y = -2.28

POOL_BOX_C = np.array([4.00, 0.25, 0.0])
POOL_W, POOL_H = 4.90, 3.50
POOL_TITLE_Y = 1.66
POOL_ROWS_Y = [0.86, -0.04, -0.94]
POOL_COL_X = [2.50, 3.50, 4.50, 5.50]
POOL_SLOTS = {
    7: (0, 0), 9: (0, 1), 11: (0, 2), 13: (0, 3),
    14: (1, 0), 15: (1, 1), 17: (1, 2), 18: (1, 3),
    19: (2, 0), 21: (2, 1), 22: (2, 2),
}
POOL_SIZE = 0.58
BADGE_ASSIGN = {3: (7, "L"), 6: (18, "R"), 12: (11, "L"),
                5: (9, "R"), 10: (22, "L"), 20: (13, "R")}

RUNG = 0.50
RUNG_STEP = 0.60
LAD_O_X = 2.35
LAD_V_X = 4.65
LAD_Y0 = -1.76


def lad_o_y(m: int) -> float:
    return LAD_Y0 + ((m - 7) // 2) * RUNG_STEP


SW_TILE = 0.48
SW_PITCH = 0.56
SW_X0 = -6.45
SW_Y0 = -1.72
SW_DY = 0.62


def sw_x(k: int) -> float:
    return SW_X0 + ((k - 1) // 2) * SW_PITCH


def sw_y(level: int) -> float:
    return SW_Y0 + level * SW_DY


Z_BACK = -4.0
Z_RAIL = -2.5
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2
Z_BADGE = 1.6


def odd_level(m: int):
    j = 0
    while m % 2 == 0:
        m //= 2
        j += 1
    return m, j


def col_pos(k: int, level: int):
    return np.array([COL_X[k], LEVEL_Y[level], 0.0])


def badge_pos(k: int, level: int):
    return col_pos(k, level) + np.array([BADGE_DX, BADGE_DY, 0.0])


def pool_pos(m: int):
    r, c = POOL_SLOTS[m]
    return np.array([POOL_COL_X[c], POOL_ROWS_Y[r], 0.0])


def pair_x(i: int):
    return -6.15 + i * 0.61


class S05Preview(Scene):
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
        self._s_open()
        self._s_short_columns()
        self._s_quarter()
        self._s_odd_ladder()
        self._s_even_ladder()
        self._s_steps()
        self._s_count()
        self._s_pairing()
        self._s_sweep()
        self._s_cards()
        self._s_table()
        self._s_close()

        if abs(self.clock - TOTAL) > 0.15:
            print(f"[S05] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S05] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s")
        self._write_audit()
        print(f"[S05] tile conservation checks passed: {len(self.audit_log)}")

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
            print(f"[S05] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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

    def _audit(self, tag: str, expected):
        counts = Counter()
        seen = set()

        def walk(mob):
            if id(mob) in seen:
                return
            seen.add(id(mob))
            n = getattr(mob, "token_num", None)
            if n is not None:
                counts[int(n)] += 1
            for sm in getattr(mob, "submobjects", ()):  # nested groups
                walk(sm)

        for mob in self.mobjects:
            walk(mob)
        exp = list(expected)
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": len(exp), "ok": True})
        print(f"[S05] tile OK ({tag}): {len(exp)} unique tokens")

    def _audit_roles(self, tag: str, bases, exps):
        b = [n for n, r in self.role.items() if r == "base"]
        e = [n for n, r in self.role.items() if r == "exp"]
        if sorted(b) != sorted(bases) or sorted(e) != sorted(exps):
            raise AssertionError(f"role mismatch at {tag}: base={sorted(b)} exp={sorted(e)}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S05",
            "n11": {"bases": N11["bases"], "exponents": N11["exponents"]},
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    def _clear_except(self, keep=(), run_time: float = 0.45):
        keep_ids = {id(k) for k in keep}
        targets = [m for m in self.mobjects if id(m) not in keep_ids]
        if targets:
            self._play(*[FadeOut(m) for m in targets], run_time=run_time)

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("05  ·  TWO LADDERS, AND A COUNT", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.n11_label = MathTex("n", "=", "11", font_size=44)
        self.n11_label[0].set_color(BLUE)
        self.n11_label[1].set_color(MUTED)
        self.n11_label[2].set_color(GOLD)
        self.n11_label.move_to([5.70, 3.62, 0])
        self._reg(self.n11_label)
        self.add(self.chapter, self.n11_label)

    # ------------------------------------------------------- 1. reconstruct board
    def _s_open(self):
        cols = N11["columns"]
        self.base_tokens = []
        for k in (1, 3, 5):
            for m in cols[str(k)]:
                _, j = odd_level(m)
                t = self._tile(m, "base", TILE, col_pos(k, j), "base")
                self.role[m] = "base"
                self.add(t)
                self.base_tokens.append(t)
        self.axis_labels = [
            MathTex(str(j), font_size=22, color=MUTED).move_to([-6.92, LEVEL_Y[j], 0])
            for j in range(5)
        ]
        self.col_labels = {}
        for k in COL_KEYS:
            lab = MathTex(str(k), font_size=26, color=INK).move_to([COL_X[k], LABEL_Y, 0])
            self.col_labels[k] = lab
        self.base_labels = [self.col_labels[k] for k in (1, 3, 5)]
        for o in list(self.axis_labels) + self.base_labels:
            self._reg(o)
        self.add(*self.axis_labels, *self.base_labels)

        self.pool_box = RoundedRectangle(
            width=POOL_W, height=POOL_H, corner_radius=0.24,
            stroke_color=GOLD, stroke_width=2.6, fill_color="#231C14",
            fill_opacity=0.55,
        ).move_to(POOL_BOX_C)
        self.pool_title = caption("exponents", size=34, color=GOLD, weight="BOLD")
        self.pool_title.move_to([POOL_BOX_C[0], POOL_TITLE_Y, 0])
        self._reg(self.pool_box, "backdrop")
        self._reg(self.pool_title)
        self.add(self.pool_box, self.pool_title)

        for m in (14, 15, 17, 19, 21):
            t = self._tile(m, "exponent", POOL_SIZE, pool_pos(m), "exp")
            self.role[m] = "exp"
            self.add(t)
        self.badges = {}
        for base, (exp, side) in BADGE_ASSIGN.items():
            k, j = odd_level(base)
            b = self._badge(exp, side, BADGE_S, badge_pos(k, j))
            self.role[exp] = "exp"
            self.badges[exp] = b
            self.add(b)

        self._audit("open (S04 state)", range(1, 23))
        self._audit_roles("open", N11["bases"], N11["exponents"])

        # ---- L1a: six assigned exponents return to the pool
        t_back = self._cue("S05_L1a", ["assigned"], 0.32)
        for i, exp in enumerate([7, 9, 11, 13, 18, 22]):
            target = NumberTile(exp, size=POOL_SIZE, state="exponent").move_to(pool_pos(exp))
            when = max(self._now() + 0.03, t_back - 0.10 + i * 0.34)
            self._play_at(when,
                          Transform(self.badges[exp], target,
                                    path_arc=0.24 if i % 2 == 0 else -0.24),
                          run_time=0.40)
        self._audit("all 11 exponents back in pool", range(1, 23))
        self._audit_roles("pool complete", N11["bases"], N11["exponents"])

        # ---- L1b: 22 numbers once each; 11 bases, 11 exponents
        t_all = self._cue("S05_L1b", ["22"], 0.05)
        strip_y = 2.66
        pill_b = RoundedRectangle(width=2.05, height=0.62, corner_radius=0.31,
                                  stroke_color=BLUE, stroke_width=2.0,
                                  fill_color="#162A31", fill_opacity=0.95).move_to([-2.15, strip_y, 0])
        txt_b = caption("bases 11", size=30, color=BLUE, weight="BOLD").move_to(pill_b)
        pill_e = RoundedRectangle(width=2.55, height=0.62, corner_radius=0.31,
                                  stroke_color=GOLD, stroke_width=2.0,
                                  fill_color="#2E2317", fill_opacity=0.95).move_to([0.45, strip_y, 0])
        txt_e = caption("exponents 11", size=30, color=GOLD, weight="BOLD").move_to(pill_e)
        once = caption("all 22 numbers, once each ✓", size=27, color=GREEN).move_to([-1.05, 2.08, 0])
        for o in (pill_b, txt_b, pill_e, txt_e, once):
            self._reg(o)
        elevens = self._word_times("S05_L1b", "11")
        if len(elevens) >= 2:
            t_b, t_e = elevens[0], elevens[1]
        else:
            t_b, t_e = self._frac("S05_L1b", 0.5), self._frac("S05_L1b", 0.8)
        self._play_at(max(self._now() + 0.02, t_all - 0.30),
                      FadeIn(once, shift=UP * 0.05),
                      self._bump(self.pool_box, 1.02), run_time=0.40)
        self._play_at(max(self._now() + 0.02, t_b - 0.06),
                      FadeIn(pill_b, scale=0.85), FadeIn(txt_b),
                      *[self._bump(t, 1.04) for t in self.base_tokens], run_time=0.45)
        self._play_at(max(self._now() + 0.02, t_e - 0.05),
                      FadeIn(pill_e, scale=0.85), FadeIn(txt_e),
                      *[self._bump(self.tokens[m], 1.04) for m in N11["exponents"]],
                      run_time=0.45)
        self.strip = VGroup(pill_b, txt_b, pill_e, txt_e, once)
        self._wait_to(SEG["S05_L2a"]["start"] - 0.12)

    # ---------------------------------------------- 2. short columns + cutoff
    def _s_short_columns(self):
        self._play(FadeOut(self.strip), run_time=0.35)

        self.ghost_by_m = {}
        for k in (7, 9, 11, 13, 15, 17, 19, 21):
            for m in N11["columns"][str(k)]:
                _, j = odd_level(m)
                g = RoundedRectangle(width=TILE * 0.94, height=TILE * 0.94,
                                     corner_radius=0.17 * TILE,
                                     stroke_color=GOLD, stroke_width=1.8,
                                     fill_opacity=0.0).move_to(col_pos(k, j))
                g.set_stroke(opacity=0.32)
                self._reg(g, "backdrop")
                self.ghost_by_m[m] = g
        self.ghosts = list(self.ghost_by_m.values())
        self.short_col_labels = [self.col_labels[k] for k in (7, 9, 11, 13, 15, 17, 19, 21)]
        for lab in self.short_col_labels:
            lab.set_opacity(0.0)
            self._reg(lab)
            self.add(lab)

        t2a = SEG["S05_L2a"]["start"]
        self._play_at(max(self._now() + 0.02, t2a + 0.05),
                      *[self._bump(self.tokens[m], 1.08) for m in N11["exponents"]],
                      run_time=0.55)

        self._play_at(max(self._now() + 0.02, SEG["S05_L2b"]["start"]),
                      FadeOut(self.pool_box), FadeOut(self.pool_title),
                      *[FadeIn(g) for g in self.ghosts],
                      *[lab.animate.set_opacity(0.85) for lab in self.short_col_labels],
                      run_time=0.42)
        fly = []
        for i, m in enumerate(N11["exponents"]):
            k, j = odd_level(m)
            target = NumberTile(m, size=TILE, state="exponent").move_to(col_pos(k, j))
            fly.append(Transform(self.tokens[m], target,
                                 path_arc=0.18 if i % 2 == 0 else -0.18))
        self._play_at(max(self._now() + 0.02, SEG["S05_L2b"]["start"] + 0.30),
                      *fly, run_time=1.10)
        self._audit("board reconstructed (22 in odd-part columns)", range(1, 23))
        self._audit_roles("board reconstructed", N11["bases"], N11["exponents"])

        self.cap_short = caption("short columns (fewer than 3 cells) = exponents",
                                 size=27, color=GOLD).move_to([-0.9, 2.60, 0])
        self._reg(self.cap_short)
        self._play_at(max(self._now() + 0.02, SEG["S05_L2b"]["start"] + 1.05),
                      FadeIn(self.cap_short, shift=UP * 0.04), run_time=0.35)

        # L2c: quarter line at 22/4 = 5.5 between columns 5 and 7
        x_line = (COL_X[5] + COL_X[7]) / 2
        self.thr_line = DashedLine([x_line, -2.0, 0], [x_line, 1.36, 0],
                                   stroke_color=GOLD, stroke_width=2.6,
                                   dash_length=0.12).set_stroke(opacity=0.9)
        self.thr_txt = MathTex(r"\frac{22}{4}=5.5", font_size=34, color=GOLD)
        self.thr_txt.move_to([x_line, 1.64, 0])
        self._reg(self.thr_line, "backdrop")
        self._reg(self.thr_txt)
        t2c = SEG["S05_L2c"]["start"]
        self._play_at(max(self._now() + 0.02, t2c + 0.10),
                      FadeOut(self.cap_short),
                      Create(self.thr_line), FadeIn(self.thr_txt, shift=UP * 0.04),
                      run_time=0.50)
        self.leg_l = caption("long columns → bases", size=25, color=BLUE).move_to([-5.65, 1.80, 0])
        self.leg_r = caption("short columns → exponents", size=25, color=GOLD).move_to([-1.95, 1.80, 0])
        for o in (self.leg_l, self.leg_r):
            self._reg(o)
        self._play_at(max(self._now() + 0.02, t2c + 0.55),
                      FadeIn(self.leg_l), FadeIn(self.leg_r), run_time=0.35)
        t7 = self._cue("S05_L2c", ["7"], 0.56)
        t9 = self._cue("S05_L2c", ["9"], 0.64)
        t21 = self._cue("S05_L2c", ["21"], 0.88)
        self._play_at(max(self._now() + 0.04, t7 - 0.06),
                      self._bump(self.tokens[7], 1.15), run_time=0.34)
        self._play_at(max(self._now() + 0.03, t9 - 0.06),
                      self._bump(self.tokens[9], 1.15), run_time=0.34)
        for i, m in enumerate([11, 13, 15, 17, 19]):
            tt = t9 + 0.28 + i * max(0.10, (t21 - t9 - 0.45) * 0.65 / 5)
            self._play_at(max(self._now() + 0.01, tt),
                          self._bump(self.tokens[m], 1.12), run_time=0.20)
        self._play_at(max(self._now() + 0.02, t21 - 0.05),
                      self._bump(self.tokens[21], 1.15), run_time=0.34)

        # L2d: doubles 14, 18, 22
        seg = "S05_L2d"
        t14 = self._cue(seg, ["14"], 0.63)
        t18 = self._cue(seg, ["18"], 0.86)
        t22 = max(self._cue(seg, ["22"], 0.88) + 0.34, t18 + 0.38)
        for tt, m in ((t14, 14), (t18, 18), (t22, 22)):
            self._play_at(max(self._now() + 0.02, tt - 0.06),
                          self._bump(self.tokens[m], 1.16), run_time=0.34)
        self.cap_x2 = caption("twice an odd number, if it still fits ≤ 22", size=25,
                              color=GOLD).move_to([-0.35, 2.14, 0])
        self._reg(self.cap_x2)
        self._play_at(max(self._now() + 0.02, t18 + 0.10),
                      FadeIn(self.cap_x2, shift=UP * 0.04), run_time=0.35)
        self._wait_to(SEG["S05_L3a"]["start"])

    # ------------------------------------------------------------ 3. why a quarter
    def _s_quarter(self):
        """Move the real tokens of columns 5 and 7 into two enlarged call-outs.

        No duplicate number tiles are ever drawn: the same physical tokens are
        lifted from their columns (leaving dashed empty frames) and put back at
        the end of the beat.
        """
        t3a = SEG["S05_L3a"]["start"]
        dim_m = [m for m in N11["bases"] + N11["exponents"] if m not in (5, 10, 20, 7, 14)]
        self._play_at(max(self._now() + 0.02, t3a + 0.05),
                      self._bump(self.thr_txt, 1.10),
                      *[self.tokens[m].animate.set_opacity(0.42) for m in dim_m],
                      run_time=0.45)

        # dashed empty frames left behind in columns 5 and 7
        self.quarter_ghosts = {}
        for m in (5, 10, 20, 7, 14):
            k, j = odd_level(m)
            gf = RoundedRectangle(width=TILE * 0.94, height=TILE * 0.94,
                                  corner_radius=0.17 * TILE, stroke_color=MUTED,
                                  stroke_width=1.8, fill_opacity=0.0).move_to(col_pos(k, j))
            gf.set_stroke(opacity=0.45)
            self._reg(gf, "backdrop")
            self.quarter_ghosts[m] = gf
        self.add(*self.quarter_ghosts.values())
        for g in self.quarter_ghosts.values():
            g.set_opacity(0.0)
        self._play_at(max(self._now() + 0.02, SEG["S05_L3b"]["start"] - 0.08),
                      *[g.animate.set_opacity(1.0) for g in self.quarter_ghosts.values()],
                      run_time=0.25)

        # enlarged call-out column 5: k, 2k, 4k  (x = -3.90)
        mini_x5, mini_x7 = -3.90, -1.35
        ys = {0: 1.62, 1: 2.20, 2: 2.78}
        self.call5 = {}
        for m, lvl in ((5, 0), (10, 1), (20, 2)):
            target = NumberTile(m, size=0.52, state="base").move_to([mini_x5, ys[lvl], 0])
            self._play_at(max(self._now() + 0.02, SEG["S05_L3b"]["start"] - 0.05),
                          Transform(self.tokens[m], target), run_time=0.30)
            lab = MathTex({0: "k", 1: "2k", 2: "4k"}[lvl], font_size=28, color=MUTED)
            lab.move_to([mini_x5 + 0.52, ys[lvl], 0])
            lab.set_opacity(0.0)
            self._reg(lab)
            self.add(lab)
            self.call5[m] = lab
        t_k = self._cue("S05_L3b", ["k"], 0.24)
        t_2k = self._cue("S05_L3b", ["2k"], 0.64)
        t_4k = self._cue("S05_L3b", ["4k"], 0.83)
        self._play_at(max(self._now() + 0.02, t_k - 0.05),
                      self.call5[5].animate.set_opacity(1.0),
                      self._bump(self.tokens[5], 1.14), run_time=0.30)
        self._play_at(max(self._now() + 0.02, t_2k - 0.05),
                      self.call5[10].animate.set_opacity(1.0),
                      self._bump(self.tokens[10], 1.14), run_time=0.30)
        self._play_at(max(self._now() + 0.02, t_4k - 0.05),
                      self.call5[20].animate.set_opacity(1.0),
                      self._bump(self.tokens[20], 1.14), run_time=0.30)

        self.ok5 = caption("3 cells ✓", size=27, color=GREEN).move_to([mini_x5, 1.20, 0])
        self._reg(self.ok5)
        self._play_at(max(self._now() + 0.02, self._cue("S05_L3c", ["third"], 0.12) - 0.06),
                      FadeIn(self.ok5, scale=0.8), run_time=0.32)
        self.formula = MathTex(r"3\ \mathrm{cells}\iff 4k\le 22\iff k\le 5.5",
                               font_size=38, color=INK)
        self.formula.move_to([3.55, 2.55, 0])
        self._reg(self.formula)
        t4k22 = self._cue("S05_L3c", ["22"], 0.40)
        t_k55 = self._cue("S05_L3c", ["half"], 0.95)
        self._play_at(max(self._now() + 0.02, t4k22 - 0.15),
                      FadeIn(self.formula, shift=UP * 0.05), run_time=0.40)
        self._play_at(max(self._now() + 0.02, t_k55 - 0.35),
                      self.formula.animate.set_color(GOLD), run_time=0.35)

        # enlarged call-out column 7: k, 2k, and a dashed 4k = 28 ghost
        self.call7 = {}
        for m, lvl in ((7, 0), (14, 1)):
            target = NumberTile(m, size=0.52, state="exponent").move_to([mini_x7, ys[lvl], 0])
            self._play_at(max(self._now() + 0.02, t_k55 + 0.08),
                          Transform(self.tokens[m], target), run_time=0.30)
            lab = MathTex({0: "k", 1: "2k"}[lvl], font_size=28, color=MUTED)
            lab.move_to([mini_x7 + 0.52, ys[lvl], 0])
            lab.set_opacity(0.0)
            self._reg(lab)
            self.add(lab)
            self.call7[m] = lab
        ghost28 = RoundedRectangle(width=0.52, height=0.52, corner_radius=0.09,
                                   stroke_color=RIGHT_C, stroke_width=2.0,
                                   fill_opacity=0.0).move_to([mini_x7, ys[2], 0])
        ghost28d = DashedVMobject(ghost28, num_dashes=9, dashed_ratio=0.55)
        g28_txt = MathTex("28", font_size=28, color=RIGHT_C).move_to([mini_x7, ys[2], 0])
        g28_lab = MathTex("4k = 28 > 22", font_size=27, color=RIGHT_C).move_to([mini_x7 + 1.02, ys[2], 0])
        for o in (ghost28d, g28_txt, g28_lab):
            o.set_opacity(0.0)
            self._reg(o)
            self.add(o)
        self.call7["ghost28"] = ghost28d
        self.call7["g28_txt"] = g28_txt
        self.call7["g28_lab"] = g28_lab
        t3d = SEG["S05_L3d"]["start"]
        self._play_at(max(self._now() + 0.02, t_k55 + 0.38),
                      self.call7[7].animate.set_opacity(0.9),
                      self.call7[14].animate.set_opacity(0.9), run_time=0.22)
        self._play_at(max(self._now() + 0.02, t3d + 0.08),
                      ghost28d.animate.set_opacity(0.95),
                      g28_txt.animate.set_opacity(0.95),
                      g28_lab.animate.set_opacity(0.95), run_time=0.40)
        self.xmark = VGroup(
            Line([mini_x7 - 0.18, ys[2] - 0.18, 0], [mini_x7 + 0.18, ys[2] + 0.18, 0],
                 stroke_color=RIGHT_C, stroke_width=4.0),
            Line([mini_x7 - 0.18, ys[2] + 0.18, 0], [mini_x7 + 0.18, ys[2] - 0.18, 0],
                 stroke_color=RIGHT_C, stroke_width=4.0),
        )
        self._reg(self.xmark)
        self.two_cells = caption("only 2 cells ✗", size=27, color=RIGHT_C).move_to([mini_x7, 1.20, 0])
        self._reg(self.two_cells)
        self._play_at(max(self._now() + 0.02, self._cue("S05_L3d", ["off"], 0.65) - 0.10),
                      FadeIn(self.xmark, scale=0.7), FadeIn(self.two_cells, scale=0.85),
                      run_time=0.34)
        self._wait_to(SEG["S05_L4a"]["start"])

    # --------------------------------------------------------- 4. the odd ladder
    def _s_odd_ladder(self):
        # put the five example tokens back into their columns, drop the call-outs
        cleanup = [self.cap_x2, self.leg_l, self.leg_r, self.ok5, self.two_cells,
                   self.formula, self.xmark,
                   self.call5[5], self.call5[10], self.call5[20],
                   self.call7[7], self.call7[14],
                   self.call7["ghost28"], self.call7["g28_txt"], self.call7["g28_lab"],
                   *self.quarter_ghosts.values()]
        dim_restore = [self.tokens[m] for m in N11["bases"] + N11["exponents"]
                       if m not in (5, 10, 20, 7, 14)]
        back = []
        for m in (5, 10, 20):
            k, j = odd_level(m)
            back.append(Transform(self.tokens[m],
                                  NumberTile(m, size=TILE, state="base").move_to(col_pos(k, j))))
        for m in (7, 14):
            k, j = odd_level(m)
            back.append(Transform(self.tokens[m],
                                  NumberTile(m, size=TILE, state="exponent").move_to(col_pos(k, j))))
        self._play_at(SEG["S05_L4a"]["start"] - 0.22,
                      *[FadeOut(o) for o in cleanup],
                      *back,
                      *[t.animate.set_opacity(1.0) for t in dim_restore],
                      run_time=0.32)

        # ladder O rail + title
        self.rail_o = Line([LAD_O_X, -2.10, 0], [LAD_O_X, 2.62, 0],
                           stroke_color=INK, stroke_width=2.4, stroke_opacity=0.42)
        self.title_o = caption("odd ladder", size=30, color=INK, weight="BOLD")
        self.title_o.move_to([LAD_O_X, 3.02, 0])
        self._reg(self.rail_o, "backdrop")
        self._reg(self.title_o)
        self._play_at(max(self._now() + 0.02, SEG["S05_L4a"]["start"] + 0.15),
                      Create(self.rail_o), FadeIn(self.title_o, shift=UP * 0.04),
                      run_time=0.45)

        # L4b: odd tiles fly to ladder O as each number is spoken
        seg = "S05_L4b"
        for i, m in enumerate([7, 9, 11, 13, 15, 17, 19, 21]):
            tt = self._cue(seg, [str(m)], 0.12 + i * 0.12)
            target = NumberTile(m, size=RUNG, state="exponent").move_to(
                [LAD_O_X, lad_o_y(m), 0])
            self._play_at(max(self._now() + 0.02, tt - 0.16),
                          Transform(self.tokens[m], target,
                                    path_arc=0.16 if i % 2 == 0 else -0.16),
                          FadeOut(self.ghost_by_m[m]),
                          run_time=0.34)

        # L4c: each rung is +2
        t4c = SEG["S05_L4c"]["start"]
        self.arrow2_l4 = Arrow([LAD_O_X - 0.53, lad_o_y(7), 0],
                               [LAD_O_X - 0.53, lad_o_y(9), 0],
                               buff=0.05, stroke_color=INK, stroke_width=3.0,
                               tip_length=0.14, max_tip_length_to_length_ratio=0.3)
        self.lab2_l4 = MathTex("+2", font_size=30, color=INK).move_to(
            [LAD_O_X - 0.80, (lad_o_y(7) + lad_o_y(9)) / 2, 0])
        self.cap_rung = caption("each rung: +2", size=27, color=INK).move_to([-1.6, 2.58, 0])
        for o in (self.arrow2_l4, self.lab2_l4, self.cap_rung):
            self._reg(o)
        self._play_at(max(self._now() + 0.02, self._cue("S05_L4c", ["rung"], 0.15) - 0.05),
                      Create(self.arrow2_l4), FadeIn(self.lab2_l4),
                      FadeIn(self.cap_rung, shift=UP * 0.04), run_time=0.40)
        t_two = self._cue("S05_L4c", ["two"], 0.40)
        for i, m in enumerate([7, 9, 11, 13, 15, 17, 19, 21]):
            self._play_at(max(self._now() + 0.005, t_two + 0.05 + i * 0.09),
                          self._bump(self.tokens[m], 1.10), run_time=0.16)
        self._wait_to(SEG["S05_L5a"]["start"])

    # -------------------------------------------------------- 5. the even ladder
    def _s_even_ladder(self):
        t5a = SEG["S05_L5a"]["start"]
        self._play_at(max(self._now() + 0.02, t5a + 0.05),
                      *[self._bump(self.tokens[m], 1.10) for m in (7, 9, 11, 14, 18, 22)],
                      run_time=0.50)

        self.x2_connectors = []
        seg = "S05_L5b"
        for m, o in ((14, 7), (18, 9), (22, 11)):
            tt = self._cue(seg, [str(m)], 0.15 + [14, 18, 22].index(m) * 0.3)
            target = NumberTile(m, size=RUNG, state="exponent").move_to(
                [LAD_V_X, lad_o_y(o), 0])
            self._play_at(max(self._now() + 0.02, tt - 0.12),
                          Transform(self.tokens[m], target,
                                    path_arc=-0.14 if m % 4 == 2 else 0.14),
                          FadeOut(self.ghost_by_m[m]),
                          run_time=0.40)
            y = lad_o_y(o)
            dline = DashedLine([LAD_O_X + 0.27, y, 0], [LAD_V_X - 0.27, y, 0],
                               stroke_color=GOLD, stroke_width=1.8,
                               dash_length=0.09).set_stroke(opacity=0.65)
            x2 = MathTex(r"\times 2", font_size=26, color=GOLD).move_to(
                [(LAD_O_X + LAD_V_X) / 2, y + 0.20, 0])
            self._reg(dline, "backdrop")
            self._reg(x2)
            self._play_at(max(self._now() + 0.02, tt + 0.26),
                          Create(dline), FadeIn(x2, scale=0.8), run_time=0.26)
            self.x2_connectors.extend([dline, x2])

        # L5c: second ladder, +4
        t5c = SEG["S05_L5c"]["start"]
        self.rail_v = Line([LAD_V_X, -2.10, 0], [LAD_V_X, 0.40, 0],
                           stroke_color=TWOS, stroke_width=2.4, stroke_opacity=0.55)
        self.title_v = caption("even ladder", size=30, color=TWOS, weight="BOLD")
        self.title_v.move_to([LAD_V_X, 3.02, 0])
        self._reg(self.rail_v, "backdrop")
        self._reg(self.title_v)
        self.arrow4_l5 = Arrow([LAD_V_X - 0.47, lad_o_y(7), 0],
                               [LAD_V_X - 0.47, lad_o_y(9), 0],
                               buff=0.05, stroke_color=TWOS, stroke_width=3.0,
                               tip_length=0.14, max_tip_length_to_length_ratio=0.3)
        self.lab4_l5 = MathTex("+4", font_size=30, color=TWOS).move_to(
            [LAD_V_X - 0.78, (lad_o_y(7) + lad_o_y(9)) / 2, 0])
        self.cap_second = caption("second ladder: +4", size=27, color=TWOS).move_to([-1.5, 2.58, 0])
        for o in (self.arrow4_l5, self.lab4_l5, self.cap_second):
            self._reg(o)
        self._play_at(max(self._now() + 0.02, t5c - 0.05),
                      Create(self.rail_v), FadeIn(self.title_v, shift=UP * 0.04),
                      Create(self.arrow4_l5), FadeIn(self.lab4_l5),
                      FadeIn(self.cap_second, shift=UP * 0.04), run_time=0.48)
        self._play_at(max(self._now() + 0.02, self._cue("S05_L5c", ["four"], 0.82) - 0.10),
                      *[self._bump(self.tokens[m], 1.10) for m in (14, 18, 22)],
                      run_time=0.38)

        # L5d: next double 26 is past 22
        t26 = self._cue("S05_L5d", ["26"], 0.20)
        y26 = lad_o_y(13)
        ghost26 = RoundedRectangle(width=RUNG * 0.86, height=RUNG * 0.86,
                                   corner_radius=0.15 * RUNG, stroke_color=RIGHT_C,
                                   stroke_width=2.0, fill_opacity=0.0).move_to([LAD_V_X, y26, 0])
        self.ghost26 = DashedVMobject(ghost26, num_dashes=8, dashed_ratio=0.55)
        self.g26_txt = MathTex("26", font_size=28, color=RIGHT_C).move_to([LAD_V_X, y26, 0])
        self.g26_lab = caption("26 > 22", size=25, color=RIGHT_C).move_to([LAD_V_X + 0.80, y26, 0])
        for o in (self.ghost26, self.g26_txt, self.g26_lab):
            self._reg(o)
        self._play_at(max(self._now() + 0.02, t26 - 0.08),
                      self._bump(self.tokens[13], 1.12),
                      FadeIn(self.ghost26), FadeIn(self.g26_txt), FadeIn(self.g26_lab),
                      run_time=0.40)
        # cleanup board ghosts, cutoff line, old captions/arrows
        self._play_at(max(self._now() + 0.02, SEG["S05_L5d"]["end"] - 0.15),
                      FadeOut(self.thr_line), FadeOut(self.thr_txt),
                      *[FadeOut(g) for g in self.ghost_by_m.values()
                        if any(g is x for x in self.mobjects)],
                      *[FadeOut(lab) for lab in self.short_col_labels
                        if any(lab is x for x in self.mobjects)],
                      FadeOut(self.arrow2_l4), FadeOut(self.lab2_l4), FadeOut(self.cap_rung),
                      FadeOut(self.arrow4_l5), FadeOut(self.lab4_l5), FadeOut(self.cap_second),
                      *[FadeOut(o) for o in self.x2_connectors],
                      run_time=0.45)
        self._wait_to(SEG["S05_L6a"]["start"])

    # ------------------------------------------------------------------ 6. steps
    def _s_steps(self):
        t6a = SEG["S05_L6a"]["start"]
        self.cap_two = caption("two ladders", size=35, color=GOLD, weight="BOLD").move_to(
            [-1.55, 2.58, 0])
        self._reg(self.cap_two)
        self._play_at(max(self._now() + 0.02, t6a + 0.02),
                      FadeIn(self.cap_two, shift=UP * 0.04),
                      self._bump(self.title_o, 1.06), self._bump(self.title_v, 1.06),
                      run_time=0.42)

        t6b = SEG["S05_L6b"]["start"]
        self.arrow_o = Arrow([LAD_O_X + 0.55, lad_o_y(7), 0],
                             [LAD_O_X + 0.55, lad_o_y(21), 0],
                             buff=0.05, stroke_color=INK, stroke_width=3.2,
                             tip_length=0.18, max_tip_length_to_length_ratio=0.12)
        self.lab_o = MathTex("+2", font_size=34, color=INK).move_to(
            [LAD_O_X + 0.82, 1.85, 0])
        self._reg(self.arrow_o)
        self._reg(self.lab_o)
        self._play_at(max(self._now() + 0.02, t6b + 0.15),
                      Create(self.arrow_o), FadeIn(self.lab_o), run_time=0.45)
        for i, m in enumerate([7, 9, 11, 13, 15, 17, 19, 21]):
            self._play_at(max(self._now() + 0.005, t6b + 0.60 + i * 0.085),
                          self._bump(self.tokens[m], 1.10), run_time=0.15)

        t6c = SEG["S05_L6c"]["start"]
        self.arrow_v = Arrow([LAD_V_X + 0.55, lad_o_y(7), 0],
                             [LAD_V_X + 0.55, lad_o_y(9), 0],
                             buff=0.05, stroke_color=TWOS, stroke_width=3.2,
                             tip_length=0.16, max_tip_length_to_length_ratio=0.3)
        self.lab_v = MathTex("+4", font_size=34, color=TWOS).move_to(
            [LAD_V_X + 0.86, (lad_o_y(7) + lad_o_y(9)) / 2, 0])
        self._reg(self.arrow_v)
        self._reg(self.lab_v)
        self._play_at(max(self._now() + 0.02, t6c + 0.12),
                      Create(self.arrow_v), FadeIn(self.lab_v), run_time=0.42)
        self._play_at(max(self._now() + 0.02, t6c + 0.62),
                      *[self._bump(self.tokens[m], 1.10) for m in (14, 18, 22)],
                      run_time=0.42)

        t6d = SEG["S05_L6d"]["start"]
        self._play_at(max(self._now() + 0.02, t6d + 0.25),
                      self._bump(self.rail_o, 1.02), self._bump(self.rail_v, 1.02),
                      self._bump(self.title_o, 1.06), self._bump(self.title_v, 1.06),
                      run_time=0.55)
        self._wait_to(SEG["S05_L7a"]["start"])

    # ------------------------------------------------------------------ 7. count
    def _s_count(self):
        self._play_at(SEG["S05_L7a"]["start"] - 0.10,
                      FadeOut(self.cap_two), run_time=0.28)

        card_b = RoundedRectangle(width=2.25, height=1.25, corner_radius=0.20,
                                  stroke_color=BLUE, stroke_width=2.2,
                                  fill_color="#17272E", fill_opacity=0.92).move_to([-2.85, 1.42, 0])
        lab_b = caption("bases", size=27, color=BLUE, weight="BOLD").move_to([-2.85, 1.78, 0])
        card_e = RoundedRectangle(width=2.45, height=1.25, corner_radius=0.20,
                                  stroke_color=GOLD, stroke_width=2.2,
                                  fill_color="#2A2118", fill_opacity=0.92).move_to([-0.35, 1.42, 0])
        lab_e = caption("exponents", size=27, color=GOLD, weight="BOLD").move_to([-0.35, 1.78, 0])
        for o in (card_b, lab_b, card_e, lab_e):
            self._reg(o)

        self.tb = ValueTracker(0)
        self.te = ValueTracker(0)
        self.num_b = DecimalNumber(0, num_decimal_places=0, font_size=52, color=BLUE)
        self.num_b.move_to([-2.85, 1.18, 0])
        self.num_b.add_updater(lambda m: m.set_value(int(self.tb.get_value())))
        self.num_e = DecimalNumber(0, num_decimal_places=0, font_size=52, color=GOLD)
        self.num_e.move_to([-0.35, 1.18, 0])
        self.num_e.add_updater(lambda m: m.set_value(int(self.te.get_value())))
        self._reg(self.num_b)
        self._reg(self.num_e)
        self.count_objs = [card_b, lab_b, card_e, lab_e, self.num_b, self.num_e]
        self._play_at(max(self._now() + 0.02, SEG["S05_L7a"]["start"] + 0.02),
                      FadeIn(card_b, scale=0.92), FadeIn(lab_b),
                      FadeIn(card_e, scale=0.92), FadeIn(lab_e),
                      FadeIn(self.num_b), FadeIn(self.num_e),
                      run_time=0.40)

        seg = "S05_L7b"
        t_b = self._cue(seg, ["bases"], 0.52)
        t_e = self._cue(seg, ["exponents"], 0.80)
        bases_sorted = sorted(N11["bases"])
        exps_sorted = sorted(N11["exponents"])
        self._play_at(max(self._now() + 0.02, t_b - 0.08),
                      self.tb.animate.set_value(11),
                      *[self._bump(self.tokens[m], 1.05) for m in bases_sorted],
                      run_time=0.75, rate_func=linear)
        self._play_at(max(self._now() + 0.02, t_e - 0.06),
                      self.te.animate.set_value(11),
                      *[self._bump(self.tokens[m], 1.05) for m in exps_sorted],
                      run_time=0.65, rate_func=linear)
        # perfect: eleven powers
        pill = RoundedRectangle(width=3.55, height=0.62, corner_radius=0.31,
                                stroke_color=GREEN, stroke_width=2.0,
                                fill_color="#18251C", fill_opacity=0.95).move_to([-1.60, 0.47, 0])
        txt = caption("11 powers  ✓", size=31, color=GREEN, weight="BOLD").move_to(pill)
        self._reg(pill)
        self._reg(txt)
        self.count_objs.extend([pill, txt])
        self._play_at(max(self._now() + 0.02, SEG["S05_L7c"]["start"]),
                      FadeIn(pill, scale=0.85), FadeIn(txt),
                      self._bump(self.num_b, 1.12), self._bump(self.num_e, 1.12),
                      run_time=0.40)
        self._audit("count 11 bases + 11 exponents", range(1, 23))
        self._audit_roles("count", N11["bases"], N11["exponents"])
        self._wait_to(SEG["S05_L8a"]["start"])

    # ---------------------------------------------------------------- 8. pairing
    def _s_pairing(self):
        # clear count panel, decorations; move tokens into two counting rows
        self._play_at(SEG["S05_L8a"]["start"] - 0.12,
                      *[FadeOut(o) for o in self.count_objs],
                      FadeOut(self.rail_o), FadeOut(self.rail_v),
                      FadeOut(self.title_o), FadeOut(self.title_v),
                      FadeOut(self.arrow_o), FadeOut(self.lab_o),
                      FadeOut(self.arrow_v), FadeOut(self.lab_v),
                      FadeOut(self.ghost26), FadeOut(self.g26_txt), FadeOut(self.g26_lab),
                      run_time=0.35)

        bases_sorted = sorted(N11["bases"])
        exps_sorted = sorted(N11["exponents"])
        self.pair_bases = bases_sorted
        self.pair_exps = exps_sorted
        anims = []
        for i, m in enumerate(bases_sorted):
            target = NumberTile(m, size=0.52, state="base").move_to([pair_x(i), -1.62, 0])
            anims.append(Transform(self.tokens[m], target,
                                   path_arc=0.16 if i % 2 == 0 else -0.16))
        for i, m in enumerate(exps_sorted):
            target = NumberTile(m, size=0.52, state="exponent").move_to([pair_x(i), -0.52, 0])
            anims.append(Transform(self.tokens[m], target,
                                   path_arc=-0.14 if i % 2 == 0 else 0.14))
        self._play_at(max(self._now() + 0.02, SEG["S05_L8a"]["start"] + 0.08),
                      *anims, run_time=0.90)
        self._audit("pairing rows aligned", range(1, 23))
        self._audit_roles("pairing rows", bases_sorted, exps_sorted)

        cap_lin = caption("lined up for counting", size=28, color=INK).move_to([-3.1, 2.52, 0])
        self._reg(cap_lin)
        self._play_at(max(self._now() + 0.02, self._cue("S05_L8a", ["counting"], 0.20) - 0.05),
                      FadeIn(cap_lin, shift=UP * 0.04), run_time=0.32)
        self.cap_lin = cap_lin

        self.pair_lines = []
        for i in range(11):
            ln = Line([pair_x(i), -1.30, 0], [pair_x(i), -0.84, 0],
                      stroke_color=GOLD, stroke_width=2.0, stroke_opacity=0.0)
            self._reg(ln, "backdrop")
            self.pair_lines.append(ln)
        t_one = self._cue("S05_L8a", ["one"], 0.40)
        self._play_at(max(self._now() + 0.02, t_one),
                      *[ln.animate.set_stroke(opacity=0.78) for ln in self.pair_lines],
                      run_time=1.15)
        self.pair_chip = caption("11 pairs ✓", size=31, color=GREEN, weight="BOLD")
        self.pair_chip.move_to([-3.1, 0.30, 0])
        self._reg(self.pair_chip)
        self._play_at(max(self._now() + 0.02, self._cue("S05_L8a", ["pairs"], 0.62)),
                      FadeIn(self.pair_chip, scale=0.85),
                      *[self._bump(self.tokens[m], 1.06) for m in bases_sorted + exps_sorted],
                      run_time=0.45)

        self.cap_not = caption("a head-count pairing — not the powers", size=29,
                               color=GOLD, weight="BOLD").move_to([-3.1, 2.52, 0])
        self._reg(self.cap_not)
        self._play_at(max(self._now() + 0.02, SEG["S05_L8b"]["start"] + 0.10),
                      FadeOut(cap_lin), FadeIn(self.cap_not, shift=UP * 0.04),
                      run_time=0.42)
        self._play_at(max(self._now() + 0.02, SEG["S05_L8c"]["start"] + 0.05),
                      *[self._bump(ln, 1.0) for ln in self.pair_lines],
                      self._bump(self.pair_chip, 1.08),
                      run_time=0.40)
        self.always = MathTex("\\text{always?}", font_size=58, color=GOLD)
        self.always.move_to([-3.1, 1.40, 0])
        self._reg(self.always)
        self._play_at(max(self._now() + 0.02, SEG["S05_L8d"]["start"] + 0.02),
                      FadeIn(self.always, scale=0.85),
                      self._bump(self.tokens[7], 1.10), self._bump(self.tokens[1], 1.10),
                      run_time=0.38)
        self._wait_to(SEG["S05_L9a"]["start"] - 0.35)
        self._clear_except(keep=[self.chapter], run_time=0.35)

    # ------------------------------------------------------------------ 9. sweep
    def _sw_cols(self, n):
        b = SWEEP[n]
        return b

    def _sw_build_panel(self, n):
        b = SWEEP[n]
        self.sw_n_label = MathTex("n", "=", str(n), font_size=54)
        self.sw_n_label[0].set_color(BLUE)
        self.sw_n_label[1].set_color(MUTED)
        self.sw_n_label[2].set_color(GOLD)
        self.sw_n_label.move_to([3.95, 2.62, 0])
        self._reg(self.sw_n_label)
        self.add(self.sw_n_label)

        self.sw_dots = []
        for i in range(7):
            c = Circle(radius=0.065, stroke_width=0, fill_color=DIM, fill_opacity=0.9)
            c.move_to([2.78 + i * 0.38, 2.10, 0])
            self._reg(c)
            self.sw_dots.append(c)
        self.add(*self.sw_dots)
        self.sw_dots[n - 9].set_fill(GOLD, opacity=1.0)

        cb = RoundedRectangle(width=1.85, height=1.15, corner_radius=0.18,
                              stroke_color=BLUE, stroke_width=2.0,
                              fill_color="#17272E", fill_opacity=0.92).move_to([3.03, 1.18, 0])
        lb = caption("bases", size=25, color=BLUE, weight="BOLD").move_to([3.03, 1.50, 0])
        ce = RoundedRectangle(width=1.95, height=1.15, corner_radius=0.18,
                              stroke_color=GOLD, stroke_width=2.0,
                              fill_color="#2A2118", fill_opacity=0.92).move_to([5.15, 1.18, 0])
        le = caption("exponents", size=25, color=GOLD, weight="BOLD").move_to([5.15, 1.50, 0])
        for o in (cb, lb, ce, le):
            self._reg(o)
        self.sw_cards = [cb, lb, ce, le]

        self.sw_tb = ValueTracker(b["count_bases"])
        self.sw_te = ValueTracker(b["count_exps"])
        self.sw_num_b = DecimalNumber(b["count_bases"], num_decimal_places=0,
                                      font_size=50, color=BLUE).move_to([3.03, 0.96, 0])
        self.sw_num_b.add_updater(lambda m: m.set_value(int(self.sw_tb.get_value())))
        self.sw_num_e = DecimalNumber(b["count_exps"], num_decimal_places=0,
                                      font_size=50, color=GOLD).move_to([5.15, 0.96, 0])
        self.sw_num_e.add_updater(lambda m: m.set_value(int(self.sw_te.get_value())))
        self._reg(self.sw_num_b)
        self._reg(self.sw_num_e)

        self.sw_d_lab = caption("bases − n", size=27, color=MUTED).move_to([3.45, -0.05, 0])
        self.sw_d_val = MathTex("0", font_size=46, color=GREEN).move_to([5.12, -0.05, 0])
        self._reg(self.sw_d_lab)
        self._reg(self.sw_d_val)
        self.sw_status = caption("exact", size=32, color=GREEN, weight="BOLD").move_to(
            [4.10, -0.78, 0])
        self._reg(self.sw_status)
        self.sw_cut = caption("cutoff: odd part k ≤ n/2", size=23, color=MUTED).move_to(
            [4.10, -1.62, 0])
        self._reg(self.sw_cut)
        self.add(cb, lb, ce, le, self.sw_num_b, self.sw_num_e,
                 self.sw_d_lab, self.sw_d_val, self.sw_status, self.sw_cut)

    def _sw_label_text(self, n):
        h = n / 2.0
        val = f"{h:g}"
        return MathTex(rf"\tfrac{{n}}{{2}}={val}", font_size=28, color=GOLD)

    def _sw_line_x(self, n):
        tall = SWEEP[n]["tall_columns"]
        kmax = max(tall)
        return sw_x(kmax) + SW_PITCH / 2

    def _sw_build(self, n):
        self.layer = {}
        self.role = {}
        self.tokens = {}
        self.sw_tokens = {}
        b = SWEEP[n]
        bases = set(b["bases"])
        for m in range(1, 2 * n + 1):
            k, j = odd_level(m)
            state = "base" if m in bases else "exponent"
            role = "base" if m in bases else "exp"
            t = self._tile(m, state, SW_TILE, [sw_x(k), sw_y(j), 0], role)
            self.role[m] = role
            self.sw_tokens[m] = t
            self.tokens[m] = t
            t.set_opacity(0.0)
            self.add(t)
        self.sw_col_labels = {}
        for k in range(1, 2 * n + 1, 2):
            lab = MathTex(str(k), font_size=22, color=INK).move_to([sw_x(k), -2.12, 0])
            lab.set_opacity(0.0)
            self.sw_col_labels[k] = lab
            self._reg(lab)
            self.add(lab)

        # threshold line
        xl = self._sw_line_x(n)
        self.sw_thr = DashedLine([xl, -1.96, 0], [xl, 1.10, 0],
                                 stroke_color=GOLD, stroke_width=2.4,
                                 dash_length=0.10).set_stroke(opacity=0.9)
        self.sw_thr.set_opacity(0.0)
        self._reg(self.sw_thr, "backdrop")
        self.add(self.sw_thr)
        self.sw_thr_txt = self._sw_label_text(n)
        self.sw_thr_txt.move_to([xl, 1.30, 0])
        self.sw_thr_txt.set_opacity(0.0)
        self._reg(self.sw_thr_txt)
        self.add(self.sw_thr_txt)

        self._sw_build_panel(n)
        self.sw_cur = n

    def _sw_fadein(self, run_time=0.55):
        anims = [FadeIn(t) for t in self.sw_tokens.values()]
        anims += [FadeIn(lab) for lab in self.sw_col_labels.values()]
        anims += [FadeIn(self.sw_thr), FadeIn(self.sw_thr_txt),
                  FadeIn(self.sw_n_label),
                  *[FadeIn(o) for o in self.sw_cards],
                  FadeIn(self.sw_num_b), FadeIn(self.sw_num_e),
                  FadeIn(self.sw_d_lab), FadeIn(self.sw_d_val),
                  FadeIn(self.sw_status), FadeIn(self.sw_cut)]
        self._play(*anims, run_time=run_time)

    def _sw_transition(self, n, run_time=0.55):
        prev = self.sw_cur
        b = SWEEP[n]
        bases = set(b["bases"])
        old_bases = set(SWEEP[prev]["bases"])
        anims = []
        for m in range(2 * prev + 1, 2 * n + 1):
            k, j = odd_level(m)
            state = "base" if m in bases else "exponent"
            role = "base" if m in bases else "exp"
            t = self._tile(m, state, SW_TILE, [sw_x(k), sw_y(j), 0], role)
            self.role[m] = role
            self.sw_tokens[m] = t
            self.tokens[m] = t
            self.add(t)
            t.set_opacity(0.0)
            anims.append(FadeIn(t, scale=0.8, shift=UP * 0.12))
        # role flips: exponent -> base
        for m in sorted(bases - old_bases):
            if m in self.sw_tokens:
                k, j = odd_level(m)
                target = NumberTile(m, size=SW_TILE, state="base").move_to([sw_x(k), sw_y(j), 0])
                anims.append(Transform(self.tokens[m], target))
                self.layer[m] = "base"
                self.role[m] = "base"
        # new column label(s)
        for k in range(2 * prev + 1, 2 * n + 1, 2):
            if k in self.sw_col_labels:
                continue
            lab = MathTex(str(k), font_size=22, color=INK).move_to([sw_x(k), -2.12, 0])
            self.sw_col_labels[k] = lab
            self._reg(lab)
            lab.set_opacity(0.0)
            self.add(lab)
            anims.append(FadeIn(lab))
        # threshold and label move
        xl = self._sw_line_x(n)
        new_thr = DashedLine([xl, -1.96, 0], [xl, 1.10, 0],
                             stroke_color=GOLD, stroke_width=2.4,
                             dash_length=0.10).set_stroke(opacity=0.9)
        new_txt = self._sw_label_text(n).move_to([xl, 1.30, 0])
        anims.append(Transform(self.sw_thr, new_thr))
        anims.append(Transform(self.sw_thr_txt, new_txt))
        # n label
        new_n = MathTex("n", "=", str(n), font_size=54)
        new_n[0].set_color(BLUE)
        new_n[1].set_color(MUTED)
        new_n[2].set_color(GOLD)
        new_n.move_to([3.95, 2.62, 0])
        anims.append(Transform(self.sw_n_label, new_n))
        self._play(*anims, run_time=run_time)
        # progress dot
        self.sw_dots[prev - 9].set_fill(GREEN, opacity=0.9)
        self.sw_dots[n - 9].set_fill(GOLD, opacity=1.0)
        self.sw_cur = n
        self._audit(f"sweep n={n}", range(1, 2 * n + 1))
        self._audit_roles(f"sweep n={n}", b["bases"], b["exponents"])

    def _sw_set_counts(self, n, when_b, when_e, when_d, run_time=0.45):
        b = SWEEP[n]
        self._play_at(max(self._now() + 0.02, when_b - 0.06),
                      self.sw_tb.animate.set_value(b["count_bases"]),
                      self._bump(self.sw_cards[0], 1.05),
                      self._bump(self.sw_cards[1], 1.05),
                      run_time=run_time, rate_func=linear)
        self._play_at(max(self._now() + 0.02, when_e - 0.06),
                      self.sw_te.animate.set_value(b["count_exps"]),
                      self._bump(self.sw_cards[2], 1.05),
                      self._bump(self.sw_cards[3], 1.05),
                      run_time=run_time, rate_func=linear)
        d = b["d"]
        dstr = "0" if d == 0 else ("+1" if d > 0 else "-1")
        dcol = GREEN if d == 0 else RIGHT_C
        if d == 0:
            label = "exact"
        elif d == 1:
            label = "one extra"
        else:
            label = "one short"
        new_d = MathTex(dstr, font_size=46, color=dcol).move_to([5.12, -0.05, 0])
        new_st = caption(label, size=32, color=dcol, weight="BOLD").move_to([4.10, -0.78, 0])
        self._play_at(max(self._now() + 0.02, when_d - 0.08),
                      Transform(self.sw_d_val, new_d), Transform(self.sw_status, new_st),
                      run_time=0.35)

    def _s_sweep(self):
        n0 = 9
        self._sw_build(n0)
        t9 = SEG["S05_L9a"]["start"]
        self._sw_fadein(run_time=0.60)

        # progress dots pulse on "from nine up to fifteen"
        t_from = self._cue("S05_L9a", ["9"], 0.28)
        t_to = self._cue("S05_L9a", ["15"], 0.42)
        for i in range(7):
            self._play_at(max(self._now() + 0.005, t_from + 0.02 + i * 0.10),
                          self._bump(self.sw_dots[i], 1.45), run_time=0.16)
        self._play_at(max(self._now() + 0.02, SEG["S05_L9b"]["start"] + 0.10),
                      self._bump(self.sw_thr, 1.0),
                      self._bump(self.sw_thr_txt, 1.08), run_time=0.40)
        self._play_at(max(self._now() + 0.02, self._cue("S05_L9b", ["moves"], 0.68) - 0.06),
                      self.sw_thr.animate.shift(RIGHT * 0.10),
                      self.sw_thr_txt.animate.shift(RIGHT * 0.10), run_time=0.30)
        self._play_at(self._now() + 0.30,
                      self.sw_thr.animate.shift(LEFT * 0.10),
                      self.sw_thr_txt.animate.shift(LEFT * 0.10), run_time=0.30)

        # n = 9 narration
        seg = "S05_L10a"
        self._sw_set_counts(9, self._cue(seg, ["bases"], 0.36),
                            self._cue(seg, ["exponents"], 0.55),
                            self._cue(seg, ["short"], 0.86))

        # n = 10
        seg = "S05_L10b"
        self._wait_to(SEG[seg]["start"] + 0.02)
        self._sw_transition(10, run_time=0.55)
        self._sw_set_counts(10, self._cue(seg, ["bases"], 0.36),
                            self._cue(seg, ["exponents"], 0.56),
                            self._cue(seg, ["extra"], 0.88))
        # n = 11
        seg = "S05_L10c"
        self._sw_transition(11, run_time=0.55)
        self._sw_set_counts(11, self._frac(seg, 0.28), self._frac(seg, 0.56),
                            self._cue(seg, ["exact"], 0.85))
        # n = 12
        seg = "S05_L10d"
        self._sw_transition(12, run_time=0.55)
        self._sw_set_counts(12, self._frac(seg, 0.28), self._frac(seg, 0.56),
                            self._cue(seg, ["exact"], 0.80))
        # n = 13
        seg = "S05_L10e"
        self._sw_transition(13, run_time=0.55)
        self._sw_set_counts(13, self._cue(seg, ["bases"], 0.36),
                            self._cue(seg, ["exponents"], 0.58),
                            self._cue(seg, ["short"], 0.88))
        # n = 14
        seg = "S05_L10f"
        self._sw_transition(14, run_time=0.55)
        self._sw_set_counts(14, self._cue(seg, ["bases"], 0.38),
                            self._cue(seg, ["exponents"], 0.60),
                            self._cue(seg, ["extra"], 0.88))
        # n = 15
        seg = "S05_L10g"
        self._sw_transition(15, run_time=0.55)
        self._sw_set_counts(15, self._frac(seg, 0.30), self._frac(seg, 0.56),
                            self._cue(seg, ["exact"], 0.82))
        self._wait_to(SEG["S05_L11a"]["start"] - 0.30)
        self._clear_except(keep=[self.chapter], run_time=0.35)

    # -------------------------------------------------------------- 10. four cards
    def _make_card(self, c):
        n = int(c["n"])
        exact = c["d"] == 0
        col = GREEN if exact else RIGHT_C
        xcent = {12: -4.95, 13: -1.65, 14: 1.65, 15: 4.95}[n]
        cy = 0.25
        frame = RoundedRectangle(width=2.75, height=2.60, corner_radius=0.22,
                                 stroke_color=col, stroke_width=2.4,
                                 fill_color="#1F1F1F", fill_opacity=0.94).move_to([xcent, cy, 0])
        title = MathTex("n", "=", str(n), font_size=42)
        title[0].set_color(BLUE)
        title[1].set_color(MUTED)
        title[2].set_color(GOLD)
        title.move_to([xcent, cy + 0.97, 0])
        row_b = VGroup(
            caption("bases", size=26, color=BLUE),
            MathTex(str(c["count_bases"]), font_size=38, color=INK),
        ).arrange(RIGHT, buff=0.16).move_to([xcent, cy + 0.34, 0])
        row_e = VGroup(
            caption("exponents", size=26, color=GOLD),
            MathTex(str(c["count_exps"]), font_size=38, color=INK),
        ).arrange(RIGHT, buff=0.16).move_to([xcent, cy - 0.12, 0])
        vpill = RoundedRectangle(width=2.05, height=0.56, corner_radius=0.28,
                                 stroke_color=col, stroke_width=1.9,
                                 fill_color="#18251C" if exact else "#2B1A17",
                                 fill_opacity=0.95).move_to([xcent, cy - 0.84, 0])
        vtxt = caption(c["label"] + ("  ✓" if exact else ""), size=28, color=col,
                       weight="BOLD").move_to(vpill)
        g = VGroup(frame, title, row_b, row_e, vpill, vtxt)
        return g, vpill, vtxt, col

    def _s_cards(self):
        seg = "S05_L11a"
        self.card_groups = []
        self.card_verdicts = {}
        words = {12: ("12", "exact"), 13: ("13", "short"), 14: ("14", "extra"), 15: ("15", "exact")}
        for n in (12, 13, 14, 15):
            c = CARDS[n]
            g, vpill, vtxt, col = self._make_card(c)
            self._reg(g)
            nt, wt = words[n]
            t_card = self._cue(seg, [nt], 0.1 + (n - 12) * 0.18)
            self._play_at(max(self._now() + 0.02, t_card - 0.10),
                          FadeIn(g, scale=0.9, shift=UP * 0.06), run_time=0.40)
            self.card_groups.append(g)
            self.card_verdicts[n] = (vpill, vtxt, col, wt)
        # verdict pulses in reading order
        wt = TIMING.get("word_times", {}).get(seg, [])
        occ = {}
        for w in wt:
            tok = self._norm(w["w"])
            occ.setdefault(tok, []).append(float(SEG[seg]["start"]) + float(w["start"]))
        seq = [("exact", 0, 12), ("short", 0, 13), ("extra", 0, 14), ("exact", 1, 15)]
        for tok, idx, n in seq:
            times = occ.get(tok, [])
            tt = times[idx] if len(times) > idx else self._frac(seg, 0.4 + (n - 12) * 0.15)
            vpill, vtxt, col, _ = self.card_verdicts[n]
            self._play_at(max(self._now() + 0.02, tt - 0.08),
                          self._bump(vpill, 1.08), self._bump(vtxt, 1.06),
                          run_time=0.30)
        # "repeats every four" arrow
        t_rep = self._cue("S05_L11b", ["repeats"], 0.22)
        arr = CurvedArrow([4.75, 1.72, 0], [-4.75, 1.72, 0], angle=-0.42,
                          stroke_color=GOLD, stroke_width=2.8,
                          tip_length=0.20)
        rep = MathTex("\\text{repeats every }4", font_size=34, color=GOLD)
        rep.move_to([0.0, 2.62, 0])
        self._reg(arr)
        self._reg(rep)
        self.repeat_arrow = arr
        self.repeat_label = rep
        self._play_at(max(self._now() + 0.02, t_rep - 0.10),
                      Create(arr), FadeIn(rep, shift=UP * 0.04), run_time=0.45)

        # L12a/b: is that luck? almost.
        self._play_at(max(self._now() + 0.02, SEG["S05_L12a"]["start"]),
                      *[self._bump(g, 1.04) for g in self.card_groups], run_time=0.45)
        self._play_at(max(self._now() + 0.02, SEG["S05_L12b"]["start"]),
                      self._bump(self.repeat_label, 1.06), run_time=0.35)
        self._wait_to(SEG["S05_L12c"]["start"] - 0.10)

    # -------------------------------------------------------------- 11. mod-4 table
    def _s_table(self):
        # fade cards & repeat arrow, build the formal table
        self._play_at(SEG["S05_L12c"]["start"] - 0.12,
                      *[FadeOut(g) for g in self.card_groups],
                      FadeOut(self.repeat_arrow), FadeOut(self.repeat_label),
                      run_time=0.32)

        self.table_title = caption("the count depends only on n mod 4", size=29,
                                   color=MUTED).move_to([0.4, 2.66, 0])
        self._reg(self.table_title)
        cols_x = [-3.2, -0.7, 1.8, 4.3]
        rows = {"head": 1.72, "ex": 0.94, "d": -0.06, "verdict": -0.88}
        elems = [self.table_title]
        # row labels (left)
        lab_head = MathTex(r"n\bmod 4", font_size=36, color=MUTED).move_to([-5.55, rows["head"], 0])
        lab_ex = caption("example", size=25, color=MUTED).move_to([-5.55, rows["ex"], 0])
        lab_d = MathTex(r"\text{bases}-n", font_size=34, color=MUTED).move_to([-5.55, rows["d"], 0])
        elems += [lab_head, lab_ex, lab_d]
        self.t_heads, self.t_examples, self.t_dvals, self.t_verdicts = [], [], [], []
        card_ns = [12, 13, 14, 15]
        for i, x in enumerate(cols_x):
            n = card_ns[i]
            mod = n % 4
            head = MathTex(str(mod), font_size=54, color=INK).move_to([x, rows["head"], 0])
            ex = MathTex("n", "=", str(n), font_size=34)
            ex[0].set_color(BLUE)
            ex[1].set_color(MUTED)
            ex[2].set_color(GOLD)
            ex.move_to([x, rows["ex"], 0])
            d = CARDS[n]["d"]
            dstr = "0" if d == 0 else ("+1" if d > 0 else "-1")
            dcol = GREEN if d == 0 else RIGHT_C
            dv = MathTex(dstr, font_size=52, color=dcol).move_to([x, rows["d"], 0])
            word = {0: "exact", 1: "one short", 2: "one extra", 3: "exact"}[mod]
            vv = caption(word, size=27, color=dcol).move_to([x, rows["verdict"], 0])
            elems += [head, ex, dv, vv]
            self.t_heads.append(head)
            self.t_examples.append(ex)
            self.t_dvals.append(dv)
            self.t_verdicts.append(vv)
        h1 = Line([-4.75, 1.30, 0], [5.45, 1.30, 0], stroke_color=HAIR, stroke_width=1.6)
        h2 = Line([-4.75, 0.48, 0], [5.45, 0.48, 0], stroke_color=HAIR, stroke_width=1.6)
        elems += [h1, h2]
        for o in elems:
            self._reg(o)
        self.table_elems = elems
        self._play_at(max(self._now() + 0.02, SEG["S05_L12c"]["start"] + 0.05),
                      *[FadeIn(o, shift=UP * 0.04) for o in elems], run_time=0.50)

        # highlight boxes per column
        self.t_hl = []
        for x in cols_x:
            box = RoundedRectangle(width=2.15, height=3.10, corner_radius=0.18,
                                   stroke_color=GREEN, stroke_width=2.2,
                                   fill_color=GREEN, fill_opacity=0.0).move_to([x, 0.42, 0])
            box.set_stroke(opacity=0.0)
            self._reg(box, "backdrop")
            self.t_hl.append(box)

        def hl(i, color, when, dur=0.35):
            box = self.t_hl[i]
            box.set_stroke(color=color, opacity=0.0)
            box.set_fill(color=color, opacity=0.0)
            self._play_at(max(self._now() + 0.02, when - 0.05),
                          box.animate.set_stroke(color=color, opacity=1.0).set_fill(color=color, opacity=0.13),
                          self._bump(self.t_dvals[i], 1.08),
                          self._bump(self.t_verdicts[i], 1.06),
                          run_time=dur)

        # approved L12 sentences
        seg = "S05_L12c"
        t0 = self._cue(seg, ["0"], 0.5)
        t3 = self._cue(seg, ["3"], 0.68)
        hl(0, GREEN, t0)
        hl(3, GREEN, t3)
        seg = "S05_L12d"
        t2 = self._cue(seg, ["two"], 0.26)
        hl(2, RIGHT_C, t2)
        seg = "S05_L12e"
        t1 = self._cue(seg, ["one"], 0.14)
        hl(1, RIGHT_C, t1)
        self._wait_to(SEG["S05_L13a"]["start"])

    # ------------------------------------------------------------------ 12. close
    def _s_close(self):
        # off by at most one
        self.off_cap = MathTex(r"|\text{bases}-n|\le 1", font_size=44, color=GOLD)
        self.off_cap.move_to([0.5, -1.78, 0])
        self._reg(self.off_cap)
        self._play_at(max(self._now() + 0.02, SEG["S05_L13a"]["start"] + 0.05),
                      *[FadeOut(b) for b in self.t_hl],
                      FadeIn(self.off_cap, shift=UP * 0.05),
                      self._bump(self.t_heads[0], 1.08), self._bump(self.t_heads[3], 1.08),
                      run_time=0.42)

        # L13b: compress table to the left, bring the two ladders back on the right
        self.table_core = VGroup(*[o for o in self.table_elems if o is not self.table_title])
        t_b = SEG["S05_L13b"]["start"]
        self._play_at(max(self._now() + 0.02, t_b - 0.05),
                      FadeOut(self.table_title), FadeOut(self.off_cap),
                      self.table_core.animate.scale(0.56).move_to([-3.35, 1.25, 0]),
                      run_time=0.55)

        # rebuild base row (left, under table) and ladders (right) as the end tableau
        self.layer = {}
        self.role = {}
        self.tokens = {}
        end_bases = sorted(N11["bases"])
        end_exps = sorted(N11["exponents"])
        bx0 = -6.15
        base_tokens = []
        for i, m in enumerate(end_bases):
            t = self._tile(m, "base", 0.44, [bx0 + i * 0.55, -1.62, 0], "base")
            self.role[m] = "base"
            self.tokens[m] = t
            t.set_opacity(0.0)
            self.add(t)
            base_tokens.append(t)
        lad_objects = []
        # ladder rails & titles
        o_x, v_x = 2.85, 5.00
        y0, step, rr = -1.85, 0.52, 0.44
        def ey(o_m):
            return y0 + ((o_m - 7) // 2) * step
        rail_o = Line([o_x, -2.12, 0], [o_x, ey(21) + 0.25, 0],
                      stroke_color=INK, stroke_width=2.2, stroke_opacity=0.42)
        rail_v = Line([v_x, -2.12, 0], [v_x, ey(13) + 0.05, 0],
                      stroke_color=TWOS, stroke_width=2.2, stroke_opacity=0.55)
        t_o = caption("odd ladder", size=27, color=INK, weight="BOLD").move_to([o_x, 2.32, 0])
        t_v = caption("even ladder", size=27, color=TWOS, weight="BOLD").move_to([v_x, 2.32, 0])
        for o in (rail_o, rail_v, t_o, t_v):
            self._reg(o)
            o.set_opacity(0.0)
            self.add(o)
        lad_objects += [rail_o, rail_v, t_o, t_v]
        exp_tokens = []
        for m in N11["ladder_O"]:
            t = self._tile(m, "exponent", rr, [o_x, ey(m), 0], "exp")
            self.role[m] = "exp"
            self.tokens[m] = t
            self.add(t)
            exp_tokens.append(t)
        for m in N11["ladder_V"]:
            t = self._tile(m, "exponent", rr, [v_x, ey(m // 2), 0], "exp")
            self.role[m] = "exp"
            self.tokens[m] = t
            self.add(t)
            exp_tokens.append(t)
        # ghost 26
        g26 = DashedVMobject(RoundedRectangle(width=rr * 0.88, height=rr * 0.88,
                                              corner_radius=0.14 * rr, stroke_color=RIGHT_C,
                                              stroke_width=1.8, fill_opacity=0.0).move_to(
                                                  [v_x, ey(13), 0]), num_dashes=8, dashed_ratio=0.55)
        g26t = MathTex("26", font_size=24, color=RIGHT_C).move_to([v_x, ey(13), 0])
        for o in (g26, g26t):
            self._reg(o)
            o.set_opacity(0.0)
            self.add(o)
        # arrows +2 / +4 and labels
        a2 = Arrow([o_x + 0.50, ey(7), 0], [o_x + 0.50, ey(21), 0], buff=0.05,
                   stroke_color=INK, stroke_width=2.6, tip_length=0.15,
                   max_tip_length_to_length_ratio=0.12)
        l2 = MathTex("+2", font_size=28, color=INK).move_to([o_x + 0.78, 1.55, 0])
        a4 = Arrow([v_x + 0.48, ey(7), 0], [v_x + 0.48, ey(9), 0], buff=0.05,
                   stroke_color=TWOS, stroke_width=2.6, tip_length=0.14,
                   max_tip_length_to_length_ratio=0.3)
        l4 = MathTex("+4", font_size=28, color=TWOS).move_to([v_x + 0.78, (ey(7) + ey(9)) / 2, 0])
        for o in (a2, l2, a4, l4):
            self._reg(o)
            o.set_opacity(0.0)
            self.add(o)
        lad_objects += [a2, l2, a4, l4, g26, g26t]

        lat_b = caption("bases 11", size=27, color=BLUE, weight="BOLD").move_to([-3.35, -2.30, 0])
        lat_e = caption("exponents 11", size=27, color=GOLD, weight="BOLD").move_to([3.95, -2.42, 0])
        for o in (lat_b, lat_e):
            self._reg(o)
            o.set_opacity(0.0)
            self.add(o)
        self.end_cap = caption("always within one base of the perfect count", size=29,
                               color=GOLD, weight="BOLD").move_to([-3.35, -0.38, 0])
        self.end_cap.set_opacity(0.0)
        self._reg(self.end_cap)
        self.add(self.end_cap)

        self._play_at(max(self._now() + 0.02, t_b + 0.45),
                      *[FadeIn(t, scale=0.85) for t in base_tokens],
                      *[FadeIn(t, scale=0.85) for t in exp_tokens],
                      *[o.animate.set_opacity(1.0) for o in lad_objects],
                      lat_b.animate.set_opacity(1.0), lat_e.animate.set_opacity(1.0),
                      run_time=0.65)
        self._audit("final tableau", range(1, 23))
        self._audit_roles("final tableau", N11["bases"], N11["exponents"])
        self._play_at(max(self._now() + 0.02, self._cue("S05_L13b", ["within"], 0.30) - 0.08),
                      self.end_cap.animate.set_opacity(1.0),
                      self._bump(self.table_core, 1.03),
                      *[self._bump(t, 1.06) for t in base_tokens],
                      *[self._bump(t, 1.06) for t in exp_tokens],
                      run_time=0.50)

        # L13c hold, then gentle fade
        self._play_at(max(self._now() + 0.02, SEG["S05_L13c"]["start"] + 0.05),
                      self._bump(self.end_cap, 1.05),
                      self._bump(t_o, 1.05), self._bump(t_v, 1.05),
                      run_time=0.50)
        self._wait_to(TOTAL - 0.75)
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
