#!/usr/bin/env python3
"""S05 preview: "Two ladders, and a count" (revised 22-scene script).

Continues from the mathematical state of S04 (columns 1, 3, 5 hold the eleven
bases; six exponent badges are assigned and five exponents remain in the pool)
and follows the revised S05 rows of research/beautiful/EXPLAINER_SCRIPT.md:

  1. the six assigned exponents physically return to their pool slots; the
     contrast column 5 (5, 10, 20: three cells) versus column 7
     (7, 14, 28 > 22: only two cells) motivates the 22/4 = 5.5 cutoff; the
     odd ladder 7..21 forms and 7, 9, 11 are traced to their doubles 14, 18, 22;
  2. "+2" and "+4" arrows mark the two ladders, which slide to the right side
     of the screen and stay there;
  3. counters show bases 11, exponents 11, n = 11 with a green check;
  4. the board grows through n = 11..15: five cards show base counts
     11, 12, 12, 15, 15 and bases - n; the pattern repeats every four steps and
     the four residues 0, 1, 2, 3 appear above differences 0, -1, +1, 0.

All numbers for n = 11 and for the n = 11..15 growth beat come from
data/s05_data.json (exact integer arithmetic, n = 11 cross-checked against the
verified Lean literal data_n11.json).  Every number 1..22 is one physical token
tracked by the shared video/tile_invariants.TileLedger: no duplicate tile or
badge is ever FadeIn'd; the six assigned exponents move as the same tokens.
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
GROWTH_NS = [11, 12, 13, 14, 15]
for _n in GROWTH_NS:
    if _n not in SWEEP:
        raise SystemExit(f"missing sweep data for n={_n}")
EXPECTED_BASES = {11: 11, 12: 12, 13: 12, 14: 15, 15: 15}
EXPECTED_D = {11: 0, 12: 0, 13: -1, 14: 1, 15: 0}
for _n in GROWTH_NS:
    if SWEEP[_n]["count_bases"] != EXPECTED_BASES[_n]:
        raise SystemExit(f"unexpected base count for n={_n}: {SWEEP[_n]['count_bases']}")
    if SWEEP[_n]["d"] != EXPECTED_D[_n]:
        raise SystemExit(f"unexpected bases-n for n={_n}: {SWEEP[_n]['d']}")
# The four residue columns are n = 12, 13, 14, 15 (n mod 4 = 0, 1, 2, 3).
if [n % 4 for n in (12, 13, 14, 15)] != [0, 1, 2, 3]:
    raise SystemExit("residue columns are not 0,1,2,3")
if [SWEEP[n]["d"] for n in (12, 13, 14, 15)] != [0, -1, 1, 0]:
    raise SystemExit("residue differences are not 0,-1,+1,0")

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
ASSIGNED_EXPS = sorted(exp for exp, _ in BADGE_ASSIGN.values())
UNASSIGNED_EXPS = sorted(m for m in N11["exponents"] if m not in ASSIGNED_EXPS)
if UNASSIGNED_EXPS != [14, 15, 17, 19, 21]:
    raise SystemExit(f"unexpected initial pool: {UNASSIGNED_EXPS}")

RUNG = 0.50
RUNG_STEP = 0.60
LAD_Y0 = -1.76
LAD_O_X0 = 1.15
LAD_V_X0 = 3.35
LAD_SHIFT = 1.95
LAD_O_X = LAD_O_X0 + LAD_SHIFT   # 3.10
LAD_V_X = LAD_V_X0 + LAD_SHIFT   # 5.30


def lad_o_y(m: int) -> float:
    return LAD_Y0 + ((m - 7) // 2) * RUNG_STEP


# Contrast call-outs (upper band, above the board columns).
CALL_X5, CALL_X7 = -3.90, -1.35
CALL_YS = {0: 1.62, 1: 2.20, 2: 2.78}
CALL_SIZE = 0.52

# Growth cards n = 11..15 (upper-left band, above the board).
GC_XS = [-5.88, -4.38, -2.88, -1.38, 0.12]
GC_Y = 2.19
GC_W, GC_H = 1.34, 1.58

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
        self.ladder_objs = []
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._s_open()
        self._s_contrast()
        self._s_ladders()
        self._s_count()
        self._s_growth()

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

    def _add_ladder_obj(self, *objs):
        seen = {id(o) for o in self.ladder_objs}
        for o in objs:
            if id(o) not in seen:
                self.ladder_objs.append(o)
                seen.add(id(o))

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
        # 1) Shared ledger: every 1..22 in exactly one allowed location.
        try:
            locations = self.ledger.check()
        except TileConservationError as exc:
            raise AssertionError(f"ledger conservation failed at {tag}:\n{exc}") from exc
        # 2) Live scene audit: exactly one visible mobject per number.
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
        print(f"[S05] tile OK ({tag}): 22 unique tokens | {self.ledger.summary()}")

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
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": sorted(n for n, r in self.role.items() if r == "base"),
                "exp": sorted(n for n, r in self.role.items() if r == "exp"),
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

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

    # ------------------------------------------------------- 1. open, return six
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
        self.short_col_labels = []
        for k in COL_KEYS:
            lab = MathTex(str(k), font_size=26, color=INK).move_to([COL_X[k], LABEL_Y, 0])
            self._reg(lab)
            if k not in (1, 3, 5):
                lab.set_opacity(0.35)
                self.short_col_labels.append(lab)
            self.col_labels[k] = lab
        self.add(*self.axis_labels, *self.col_labels.values())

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

        for m in UNASSIGNED_EXPS:
            t = self._tile(m, "exponent", POOL_SIZE, pool_pos(m), "exp")
            self.role[m] = "exp"
            self.add(t)
        for base, (exp, side) in BADGE_ASSIGN.items():
            k, j = odd_level(base)
            b = self._badge(exp, side, BADGE_S, badge_pos(k, j))
            self.role[exp] = "exp"
            self.add(b)

        # Shared tile ledger starts at the exact S04 end state.
        self.ledger = TileLedger(range(1, 23))
        for exp in N11["exponents"]:
            self.ledger.move(exp, "pool")
        for base, (exp, side) in BADGE_ASSIGN.items():
            self.ledger.move(exp, f"badge:{base}")
        self._audit("open (S04 state)")
        self._audit_roles("open", N11["bases"], N11["exponents"])

        # ---- L1a: six assigned exponents return to their pool slots
        seg = "S05_L1a"
        t0 = SEG[seg]["start"] + 0.10
        dur = self._dur(seg)
        step = max(0.16, min(0.30, (dur - 0.45) / len(ASSIGNED_EXPS)))
        for i, exp in enumerate(ASSIGNED_EXPS):
            target = NumberTile(exp, size=POOL_SIZE, state="exponent").move_to(pool_pos(exp))
            when = max(self._now() + 0.02, t0 + i * step)
            self._play_at(when,
                          Transform(self.tokens[exp], target,
                                    path_arc=0.22 if i % 2 == 0 else -0.22),
                          run_time=0.40)
            self.ledger.move(exp, "pool")
            self.layer[exp] = "exp"
            self.tokens[exp].is_badge = False
        self._audit("six assigned exponents returned to pool")
        self._audit_roles("pool complete", N11["bases"], N11["exponents"])

        # ---- L1b: which numbers did we get to choose from?
        self.pool_note = caption("eleven exponents to choose from", size=26, color=GOLD)
        self.pool_note.move_to([4.00, 2.30, 0])
        self._reg(self.pool_note)
        seg = "S05_L1b"
        t1 = SEG[seg]["start"]
        self._play_at(max(self._now() + 0.02, t1 + 0.03),
                      FadeIn(self.pool_note, shift=UP * 0.04),
                      self._bump(self.pool_box, 1.015),
                      self._bump(self.pool_title, 1.08),
                      *[self._bump(self.tokens[m], 1.07) for m in N11["exponents"]],
                      run_time=min(0.70, max(0.35, self._dur(seg) * 0.45)))
        self._wait_to(SEG["S05_L1c"]["start"] - 0.06)

    # ----------------------------------------- 2. contrast columns 5 and 7, cutoff
    def _s_contrast(self):
        t_c = SEG["S05_L1c"]["start"]
        examples = {5, 10, 20, 7, 14}
        other_tokens = [self.tokens[m] for m in range(1, 23) if m not in examples]
        self._play_at(max(self._now() + 0.02, t_c - 0.04),
                      FadeOut(self.pool_note),
                      *[tok.animate.set_opacity(0.30) for tok in other_tokens],
                      run_time=0.40)

        # Ghost slots for the three base tokens lifted out of column 5.
        self.col5_ghosts = []
        for m in (5, 10, 20):
            k, j = odd_level(m)
            gf = RoundedRectangle(width=TILE * 0.94, height=TILE * 0.94,
                                  corner_radius=0.17 * TILE, stroke_color=MUTED,
                                  stroke_width=1.8, fill_opacity=0.0).move_to(col_pos(k, j))
            gf.set_stroke(opacity=0.0)
            self._reg(gf, "backdrop")
            self.col5_ghosts.append(gf)
        self.add(*self.col5_ghosts)

        # Call-out titles.
        self.call5_title = caption("column 5", size=25, color=BLUE, weight="BOLD")
        self.call5_title.move_to([CALL_X5, 3.22, 0])
        self.call7_title = caption("column 7", size=25, color=GOLD, weight="BOLD")
        self.call7_title.move_to([CALL_X7, 3.22, 0])
        for o in (self.call5_title, self.call7_title):
            self._reg(o)

        # L1c: lift the real 5, 10, 20 tokens into the column-5 call-out.
        t_three = self._cue("S05_L1c", ["three"], 0.18)
        moves5 = []
        for m, lvl in ((5, 0), (10, 1), (20, 2)):
            target = NumberTile(m, size=CALL_SIZE, state="base").move_to(
                [CALL_X5, CALL_YS[lvl], 0])
            moves5.append(Transform(self.tokens[m], target, path_arc=-0.12))
        self._play_at(max(self._now() + 0.02, t_three - 0.12),
                      *moves5,
                      *[g.animate.set_stroke(opacity=0.45) for g in self.col5_ghosts],
                      FadeIn(self.call5_title, shift=UP * 0.04),
                      run_time=0.55)

        # x2 labels between consecutive levels of column 5.
        self.x2_5 = VGroup()
        for a, b in ((0, 1), (1, 2)):
            lab = MathTex(r"\times 2", font_size=23, color=GOLD)
            lab.move_to([CALL_X5 + 0.54, (CALL_YS[a] + CALL_YS[b]) / 2, 0])
            self._reg(lab)
            self.x2_5.add(lab)
        t_double = self._cue("S05_L1c", ["double"], 0.70)
        self._play_at(max(self._now() + 0.02, t_double - 0.05),
                      *[FadeIn(o) for o in self.x2_5], run_time=0.32)

        # L1c2: Five makes it.  -> three cells, green tick.
        self.ok5 = caption("3 cells  ✓", size=27, color=GREEN, weight="BOLD")
        self.ok5.move_to([CALL_X5, 1.18, 0])
        self._reg(self.ok5)
        t_c2 = SEG["S05_L1c2"]["start"]
        self._play_at(max(self._now() + 0.02, t_c2 + 0.08),
                      FadeIn(self.ok5, scale=0.85),
                      *[self._bump(self.tokens[m], 1.12) for m in (5, 10, 20)],
                      run_time=0.34)

        # L1c3: Seven doesn't.  -> 7, 14 move from the pool; 28 is off the board.
        t_c3 = SEG["S05_L1c3"]["start"]
        moves7 = []
        for m, lvl in ((7, 0), (14, 1)):
            target = NumberTile(m, size=CALL_SIZE, state="exponent").move_to(
                [CALL_X7, CALL_YS[lvl], 0])
            moves7.append(Transform(self.tokens[m], target, path_arc=0.16 if m == 7 else -0.16))
        self._play_at(max(self._now() + 0.02, t_c3 + 0.02),
                      *moves7,
                      FadeIn(self.call7_title, shift=UP * 0.04),
                      run_time=0.40)
        ghost28 = RoundedRectangle(width=CALL_SIZE, height=CALL_SIZE, corner_radius=0.09,
                                   stroke_color=RIGHT_C, stroke_width=2.0,
                                   fill_opacity=0.0).move_to([CALL_X7, CALL_YS[2], 0])
        self.ghost28 = DashedVMobject(ghost28, num_dashes=9, dashed_ratio=0.55)
        self.g28_txt = MathTex("28", font_size=28, color=RIGHT_C).move_to(
            [CALL_X7, CALL_YS[2], 0])
        self.g28_lab = MathTex("28 > 22", font_size=24, color=RIGHT_C).move_to(
            [CALL_X7 + 0.98, CALL_YS[2], 0])
        self.xmark = VGroup(
            Line([CALL_X7 - 0.16, CALL_YS[2] - 0.16, 0], [CALL_X7 + 0.16, CALL_YS[2] + 0.16, 0],
                 stroke_color=RIGHT_C, stroke_width=4.0),
            Line([CALL_X7 - 0.16, CALL_YS[2] + 0.16, 0], [CALL_X7 + 0.16, CALL_YS[2] - 0.16, 0],
                 stroke_color=RIGHT_C, stroke_width=4.0),
        )
        self.two_cells = caption("only 2 cells  ✗", size=26, color=RIGHT_C, weight="BOLD")
        self.two_cells.move_to([CALL_X7, 1.18, 0])
        for o in (self.ghost28, self.g28_txt, self.g28_lab, self.xmark, self.two_cells):
            self._reg(o)
        self.x2_7 = VGroup()
        for a, b in ((0, 1), (1, 2)):
            lab = MathTex(r"\times 2", font_size=23,
                          color=GOLD if b == 1 else RIGHT_C)
            lab.move_to([CALL_X7 + 0.54, (CALL_YS[a] + CALL_YS[b]) / 2, 0])
            self._reg(lab)
            self.x2_7.add(lab)
        self._play_at(max(self._now() + 0.02, t_c3 + 0.38),
                      FadeIn(self.ghost28), FadeIn(self.g28_txt),
                      FadeIn(self.g28_lab),
                      *[FadeIn(o) for o in self.x2_7], run_time=0.30)
        self._play_at(max(self._now() + 0.02, t_c3 + 0.60),
                      FadeIn(self.xmark, scale=0.7),
                      FadeIn(self.two_cells, scale=0.85),
                      run_time=0.26)

        # L1d1 cleanup returns the example tokens to their column / pool slots.
        t_d1 = SEG["S05_L1d1"]["start"]
        back = []
        for m in (5, 10, 20):
            k, j = odd_level(m)
            back.append(Transform(self.tokens[m],
                                  NumberTile(m, size=TILE, state="base").move_to(col_pos(k, j))))
        for m in (7, 14):
            back.append(Transform(self.tokens[m],
                                  NumberTile(m, size=POOL_SIZE, state="exponent").move_to(
                                      pool_pos(m))))
        cleanup = [self.call5_title, self.call7_title, self.ok5, self.two_cells,
                   self.ghost28, self.g28_txt, self.g28_lab, self.xmark,
                   *self.x2_5, *self.x2_7, *self.col5_ghosts]
        self._play_at(max(self._now() + 0.02, t_d1 + 0.02),
                      *[FadeOut(o) for o in cleanup],
                      *back,
                      *[tok.animate.set_opacity(1.0) for tok in other_tokens],
                      run_time=0.42)

        # cutoff line at 22/4 = 5.5 between columns 5 and 7
        x_line = (COL_X[5] + COL_X[7]) / 2
        self.thr_line = DashedLine([x_line, -2.0, 0], [x_line, 1.36, 0],
                                   stroke_color=GOLD, stroke_width=2.6,
                                   dash_length=0.12).set_stroke(opacity=0.9)
        self.thr_txt = MathTex(r"\frac{22}{4}=5.5", font_size=32, color=GOLD)
        self.thr_txt.move_to([x_line, 1.62, 0])
        self._reg(self.thr_line, "backdrop")
        self._reg(self.thr_txt)
        t_q = self._cue("S05_L1d1", ["quarter"], 0.58)
        self._play_at(max(self._now() + 0.02, t_q - 0.06),
                      Create(self.thr_line), FadeIn(self.thr_txt, shift=UP * 0.04),
                      *[lab.animate.set_opacity(0.95) for lab in self.short_col_labels],
                      run_time=0.45)

        # ---- L1d2: odd ladder 7, 9, ..., 21 forms at the centre-right
        t_d2 = SEG["S05_L1d2"]["start"]
        self.rail_o = Line([LAD_O_X0, -2.10, 0], [LAD_O_X0, 2.62, 0],
                           stroke_color=INK, stroke_width=2.4, stroke_opacity=0.42)
        self.title_o = caption("odd ladder", size=30, color=INK, weight="BOLD")
        self.title_o.move_to([LAD_O_X0, 3.02, 0])
        self._reg(self.rail_o, "backdrop")
        self._reg(self.title_o)
        odd_moves = []
        for i, m in enumerate(N11["ladder_O"]):
            target = NumberTile(m, size=RUNG, state="exponent").move_to(
                [LAD_O_X0, lad_o_y(m), 0])
            odd_moves.append(Transform(self.tokens[m], target,
                                       path_arc=0.14 if i % 2 == 0 else -0.14))
        self._play_at(max(self._now() + 0.02, t_d2 + 0.03),
                      Create(self.rail_o), FadeIn(self.title_o, shift=UP * 0.04),
                      *odd_moves, run_time=0.62)
        for m in N11["ladder_O"]:
            self.ledger.move(m, "ladder:O")
            self.layer[m] = "exp"
            self._add_ladder_obj(self.tokens[m])
        self._add_ladder_obj(self.rail_o, self.title_o)
        self._audit("odd ladder 7..21")
        self._audit_roles("odd ladder", N11["bases"], N11["exponents"])

        # ---- L1e1: doubles 14, 18, 22 fit; trace 7, 9, 11 -> 14, 18, 22
        t_e1 = SEG["S05_L1e1"]["start"]
        self.rail_v = Line([LAD_V_X0, -2.10, 0], [LAD_V_X0, 0.05, 0],
                           stroke_color=TWOS, stroke_width=2.4, stroke_opacity=0.55)
        self.title_v = caption("even ladder", size=30, color=TWOS, weight="BOLD")
        self.title_v.move_to([LAD_V_X0, 0.58, 0])
        self._reg(self.rail_v, "backdrop")
        self._reg(self.title_v)
        even_moves = []
        for i, (m, o) in enumerate(((14, 7), (18, 9), (22, 11))):
            target = NumberTile(m, size=RUNG, state="exponent").move_to(
                [LAD_V_X0, lad_o_y(o), 0])
            even_moves.append(Transform(self.tokens[m], target,
                                        path_arc=-0.14 if i % 2 == 0 else 0.14))
        self._play_at(max(self._now() + 0.02, t_e1 + 0.05),
                      FadeOut(self.pool_box), FadeOut(self.pool_title),
                      Create(self.rail_v), FadeIn(self.title_v, shift=UP * 0.04),
                      *even_moves, run_time=0.55)
        for m in N11["ladder_V"]:
            self.ledger.move(m, "ladder:V")
            self.layer[m] = "exp"
            self._add_ladder_obj(self.tokens[m])
        self._add_ladder_obj(self.rail_v, self.title_v)
        self._audit("doubles 14,18,22 on V")
        self._audit_roles("doubles", N11["bases"], N11["exponents"])

        self.x2_connectors = []
        for m, o in ((14, 7), (18, 9), (22, 11)):
            y = lad_o_y(o)
            dline = DashedLine([LAD_O_X0 + 0.27, y, 0], [LAD_V_X0 - 0.27, y, 0],
                               stroke_color=GOLD, stroke_width=1.8,
                               dash_length=0.09).set_stroke(opacity=0.65)
            x2 = MathTex(r"\times 2", font_size=26, color=GOLD).move_to(
                [(LAD_O_X0 + LAD_V_X0) / 2, y + 0.20, 0])
            self._reg(dline, "backdrop")
            self._reg(x2)
            self.x2_connectors.extend([dline, x2])
            self._add_ladder_obj(dline, x2)
        t_tr = max(self._now() + 0.02, t_e1 + 0.62)
        self._play_at(t_tr,
                      *[Create(self.x2_connectors[i * 2]) for i in range(3)],
                      *[FadeIn(self.x2_connectors[i * 2 + 1], scale=0.8) for i in range(3)],
                      *[self._bump(self.tokens[o], 1.09) for o in (7, 9, 11)],
                      *[self._bump(self.tokens[m], 1.09) for m in (14, 18, 22)],
                      run_time=0.42)

        # L1e2: we get that too.
        t_e2 = SEG["S05_L1e2"]["start"]
        self._play_at(max(self._now() + 0.02, t_e2 + 0.02),
                      self._bump(self.title_o, 1.07), self._bump(self.title_v, 1.07),
                      *[self._bump(self.tokens[m], 1.06)
                        for m in N11["ladder_O"] + N11["ladder_V"]],
                      run_time=0.42)
        self._wait_to(SEG["S05_L2a"]["start"] - 0.04)

    # ------------------------------------------------- 3. two ladders, slide right
    def _s_ladders(self):
        # L2a: Think of these as two ladders.
        self.two_cap = caption("two ladders", size=32, color=GOLD, weight="BOLD")
        self.two_cap.move_to([-2.85, 2.58, 0])
        self._reg(self.two_cap)
        t2a = SEG["S05_L2a"]["start"]
        self._play_at(max(self._now() + 0.02, t2a + 0.03),
                      FadeIn(self.two_cap, shift=UP * 0.04),
                      self._bump(self.title_o, 1.07), self._bump(self.title_v, 1.07),
                      self._bump(self.rail_o, 1.015), self._bump(self.rail_v, 1.015),
                      run_time=0.42)

        # L2b: "+2" arrow on O.
        self.arrow_o = Arrow([LAD_O_X0 - 0.55, lad_o_y(7), 0],
                             [LAD_O_X0 - 0.55, lad_o_y(21), 0],
                             buff=0.05, stroke_color=INK, stroke_width=3.2,
                             tip_length=0.18, max_tip_length_to_length_ratio=0.12)
        self.lab_o = MathTex("+2", font_size=34, color=INK).move_to(
            [LAD_O_X0 - 0.84, 1.84, 0])
        self._reg(self.arrow_o)
        self._reg(self.lab_o)
        self._add_ladder_obj(self.arrow_o, self.lab_o)
        t2b = self._cue("S05_L2b", ["two"], 0.20)
        self._play_at(max(self._now() + 0.02, t2b - 0.04),
                      Create(self.arrow_o), FadeIn(self.lab_o),
                      *[self._bump(self.tokens[m], 1.09) for m in N11["ladder_O"]],
                      run_time=0.44)

        # L2c: "+4" arrow on V.
        self.arrow_v = Arrow([LAD_V_X0 + 0.55, lad_o_y(7), 0],
                             [LAD_V_X0 + 0.55, lad_o_y(9), 0],
                             buff=0.05, stroke_color=TWOS, stroke_width=3.2,
                             tip_length=0.16, max_tip_length_to_length_ratio=0.3)
        self.lab_v = MathTex("+4", font_size=34, color=TWOS).move_to(
            [LAD_V_X0 + 0.84, (lad_o_y(7) + lad_o_y(9)) / 2, 0])
        self._reg(self.arrow_v)
        self._reg(self.lab_v)
        self._add_ladder_obj(self.arrow_v, self.lab_v)
        t2c = self._cue("S05_L2c", ["four"], 0.15)
        self._play_at(max(self._now() + 0.02, t2c - 0.04),
                      Create(self.arrow_v), FadeIn(self.lab_v),
                      *[self._bump(self.tokens[m], 1.09) for m in N11["ladder_V"]],
                      run_time=0.42)

        # L2d: ladders slide to the right side and stay there.
        t2d = self._cue("S05_L2d", ["difference"], 0.14)
        self._play_at(max(self._now() + 0.02, t2d + 0.05),
                      *[o.animate.shift(RIGHT * LAD_SHIFT) for o in self.ladder_objs],
                      FadeOut(self.thr_line), FadeOut(self.thr_txt),
                      run_time=0.95)
        self._audit("ladders slid right")
        self._audit_roles("ladders right", N11["bases"], N11["exponents"])
        self._wait_to(SEG["S05_L3a"]["start"] - 0.05)

    # ------------------------------------------------------------------ 4. count
    def _s_count(self):
        cy = 2.18
        self.card_b = RoundedRectangle(width=2.35, height=1.15, corner_radius=0.20,
                                       stroke_color=BLUE, stroke_width=2.2,
                                       fill_color="#17272E", fill_opacity=0.92).move_to([-5.35, cy, 0])
        self.lab_b = caption("bases", size=27, color=BLUE, weight="BOLD").move_to([-5.35, 2.48, 0])
        self.card_e = RoundedRectangle(width=2.65, height=1.15, corner_radius=0.20,
                                       stroke_color=GOLD, stroke_width=2.2,
                                       fill_color="#2A2118", fill_opacity=0.92).move_to([-2.55, cy, 0])
        self.lab_e = caption("exponents", size=27, color=GOLD, weight="BOLD").move_to([-2.55, 2.48, 0])
        self.card_n = RoundedRectangle(width=2.35, height=1.15, corner_radius=0.20,
                                       stroke_color=SLATE, stroke_width=2.2,
                                       fill_color="#1F1F1F", fill_opacity=0.92).move_to([0.60, cy, 0])
        self.n_label = MathTex("n", "=", "11", font_size=44)
        self.n_label[0].set_color(BLUE)
        self.n_label[1].set_color(MUTED)
        self.n_label[2].set_color(GOLD)
        self.n_label.move_to([0.28, cy, 0])
        self.check_ring = Circle(radius=0.24, stroke_color=GREEN, stroke_width=3.0,
                                 fill_color="#17251B", fill_opacity=1.0).move_to([1.32, cy, 0])
        self.check_tick = check_path(center=self.check_ring.get_center(), scale=0.16,
                                     color=GREEN, stroke_width=4.6)

        self.tb = ValueTracker(0)
        self.te = ValueTracker(0)
        self.num_b = DecimalNumber(0, num_decimal_places=0, font_size=50, color=BLUE)
        self.num_b.move_to([-5.35, 2.01, 0])
        self.num_b.add_updater(lambda m: m.set_value(int(self.tb.get_value())))
        self.num_e = DecimalNumber(0, num_decimal_places=0, font_size=50, color=GOLD)
        self.num_e.move_to([-2.55, 2.01, 0])
        self.num_e.add_updater(lambda m: m.set_value(int(self.te.get_value())))
        self.pill = RoundedRectangle(width=2.75, height=0.56, corner_radius=0.28,
                                     stroke_color=GREEN, stroke_width=2.0,
                                     fill_color="#18251C", fill_opacity=0.95).move_to([0.60, 1.24, 0])
        self.pill_txt = caption("11 powers  ✓", size=30, color=GREEN, weight="BOLD").move_to(self.pill)
        self.count_objs = [self.card_b, self.lab_b, self.card_e, self.lab_e,
                           self.card_n, self.n_label, self.num_b, self.num_e,
                           self.check_ring, self.check_tick, self.pill, self.pill_txt]
        for o in self.count_objs:
            self._reg(o)

        t3a = SEG["S05_L3a"]["start"]
        self._play_at(max(self._now() + 0.02, t3a + 0.02),
                      FadeOut(self.two_cap),
                      FadeIn(self.card_b, scale=0.92), FadeIn(self.lab_b),
                      FadeIn(self.card_e, scale=0.92), FadeIn(self.lab_e),
                      FadeIn(self.card_n, scale=0.92), FadeIn(self.n_label),
                      FadeIn(self.num_b), FadeIn(self.num_e),
                      run_time=0.38)

        seg = "S05_L3b"
        t_b = self._cue(seg, ["bases"], 0.52)
        t_e = self._cue(seg, ["exponents"], 0.82)
        self._play_at(max(self._now() + 0.02, t_b - 0.05),
                      self.tb.animate.set_value(11),
                      *[self._bump(t, 1.05) for t in self.base_tokens],
                      run_time=0.62, rate_func=linear)
        self._play_at(max(self._now() + 0.02, t_e - 0.05),
                      self.te.animate.set_value(11),
                      *[self._bump(self.tokens[m], 1.05)
                        for m in N11["ladder_O"] + N11["ladder_V"]],
                      run_time=0.60, rate_func=linear)

        t3c = SEG["S05_L3c"]["start"]
        self._play_at(max(self._now() + 0.02, t3c + 0.03),
                      FadeIn(self.check_ring, scale=0.8),
                      Create(self.check_tick),
                      self.card_n.animate.set_stroke(GREEN, width=2.6).set_fill("#18251C", opacity=0.95),
                      run_time=0.35)
        t_pow = self._cue("S05_L3c", ["powers"], 0.50)
        self._play_at(max(self._now() + 0.02, t_pow - 0.05),
                      FadeIn(self.pill, scale=0.85), FadeIn(self.pill_txt),
                      self._bump(self.num_b, 1.10), self._bump(self.num_e, 1.10),
                      self._bump(self.n_label, 1.06),
                      run_time=0.36)
        self._audit("count 11 bases + 11 exponents")
        self._audit_roles("count", N11["bases"], N11["exponents"])
        self._wait_to(SEG["S05_L4a"]["start"] - 0.05)

    # ---------------------------------------------- 5. grow the board n=11..15
    def _make_gcard(self, n: int):
        idx = GROWTH_NS.index(n)
        cx = GC_XS[idx]
        b = SWEEP[n]
        count = b["count_bases"]
        d = b["d"]
        dstr = "0" if d == 0 else ("+1" if d > 0 else "-1")
        dcol = GREEN if d == 0 else (ORANGE if d > 0 else RIGHT_C)
        frame = RoundedRectangle(width=GC_W, height=GC_H, corner_radius=0.16,
                                 stroke_color="#B8B8B8", stroke_width=2.0,
                                 fill_color="#1F1F1F", fill_opacity=0.94).move_to([cx, GC_Y, 0])
        n_label = MathTex("n", "=", str(n), font_size=29)
        n_label[0].set_color(BLUE)
        n_label[1].set_color(MUTED)
        n_label[2].set_color(GOLD)
        n_label.move_to([cx, 2.74, 0])
        hair1 = Line([cx - 0.52, 2.53, 0], [cx + 0.52, 2.53, 0],
                     stroke_color=HAIR, stroke_width=1.2)
        bases_lab = caption("bases", size=16, color=MUTED).move_to([cx, 2.37, 0])
        bases_num = MathTex(str(count), font_size=36, color=BLUE).move_to([cx, 2.14, 0])
        hair2 = Line([cx - 0.52, 1.95, 0], [cx + 0.52, 1.95, 0],
                     stroke_color=HAIR, stroke_width=1.2)
        diff_lab = MathTex(r"\text{bases}-n", font_size=20, color=MUTED).move_to([cx, 1.80, 0])
        diff_val = MathTex(dstr, font_size=30, color=dcol).move_to([cx, 1.60, 0])
        parts = [frame, n_label, hair1, bases_lab, bases_num, hair2, diff_lab, diff_val]
        for o in parts:
            self._reg(o)
        return {
            "frame": frame, "n_label": n_label, "hair1": hair1,
            "bases_lab": bases_lab, "bases_num": bases_num, "hair2": hair2,
            "diff_lab": diff_lab, "diff_val": diff_val, "parts": parts,
            "d": d, "count": count,
        }

    def _s_growth(self):
        t4a = SEG["S05_L4a"]["start"]
        self._play_at(max(self._now() + 0.02, t4a - 0.03),
                      *[FadeOut(o) for o in self.count_objs],
                      run_time=0.32)

        self.gcards = {n: self._make_gcard(n) for n in GROWTH_NS}
        # L4a: n = 11 card appears with the question.
        self._play_at(max(self._now() + 0.02, t4a + 0.08),
                      *[FadeIn(p, scale=0.9) for p in self.gcards[11]["parts"]],
                      run_time=0.35)

        # L4b: n = 12, 13, 14, 15 appear in sequence with their base counts.
        seg = "S05_L4b"
        t4b = SEG[seg]["start"]
        dur = self._dur(seg)
        step = max(0.36, min(0.62, (dur - 0.35) / 4))
        for idx, n in enumerate((12, 13, 14, 15)):
            when = max(self._now() + 0.01, t4b + 0.08 + idx * step)
            self._play_at(when,
                          *[FadeIn(p, scale=0.9) for p in self.gcards[n]["parts"]],
                          run_time=0.30)
        self._audit("growth cards n=11..15")

        # L4c: short a base  -> highlight n = 13 (d = -1)
        t4c = SEG["S05_L4c"]["start"]
        g13 = self.gcards[13]
        self._play_at(max(self._now() + 0.02, t4c + 0.05),
                      g13["frame"].animate.set_stroke(RIGHT_C, width=2.8, opacity=1.0),
                      self._bump(g13["diff_val"], 1.16),
                      self._bump(g13["frame"], 1.035),
                      run_time=0.40)

        # L4d: one to spare -> highlight n = 14 (d = +1)
        t4d = SEG["S05_L4d"]["start"]
        g14 = self.gcards[14]
        self._play_at(max(self._now() + 0.02, t4d + 0.05),
                      g14["frame"].animate.set_stroke(ORANGE, width=2.8, opacity=1.0),
                      self._bump(g14["diff_val"], 1.16),
                      self._bump(g14["frame"], 1.035),
                      run_time=0.40)

        # L4e1: The pattern repeats every four steps.
        t_e1 = SEG["S05_L4e1"]["start"]
        self._play_at(max(self._now() + 0.02, t_e1 + 0.04),
                      *[FadeOut(p) for p in self.gcards[11]["parts"]],
                      *[self.gcards[n]["frame"].animate.set_stroke(GOLD, width=2.4, opacity=0.95)
                        for n in (12, 13, 14, 15)],
                      *[self._bump(self.gcards[n]["diff_val"], 1.10)
                        for n in (12, 13, 14, 15)],
                      run_time=0.42)
        # bracket across the four cards
        br_y = 3.13
        br_x0, br_x1 = GC_XS[1] - GC_W / 2 + 0.04, GC_XS[4] + GC_W / 2 - 0.04
        self.bracket = VGroup(
            Line([br_x0, br_y, 0], [br_x1, br_y, 0], stroke_color=GOLD, stroke_width=2.0),
            Line([br_x0, br_y, 0], [br_x0, br_y - 0.12, 0], stroke_color=GOLD, stroke_width=2.0),
            Line([br_x1, br_y, 0], [br_x1, br_y - 0.12, 0], stroke_color=GOLD, stroke_width=2.0),
        )
        self.br_txt = caption("4 steps", size=25, color=GOLD, weight="BOLD")
        self.br_txt.move_to([(br_x0 + br_x1) / 2, br_y + 0.20, 0])
        self._reg(self.bracket)
        self._reg(self.br_txt)
        t_four = self._cue("S05_L4e1", ["four"], 0.55)
        self._play_at(max(self._now() + 0.02, t_four - 0.06),
                      Create(self.bracket), FadeIn(self.br_txt, shift=UP * 0.04),
                      run_time=0.38)

        # L4e2: show residues 0,1,2,3 above differences 0,-1,+1,0.
        t_e2 = SEG["S05_L4e2"]["start"]
        fade_internals = []
        for n in (12, 13, 14, 15):
            g = self.gcards[n]
            fade_internals += [g["n_label"], g["hair1"], g["bases_lab"],
                               g["bases_num"], g["diff_lab"]]
        self.row_lab_mod = MathTex(r"n\bmod 4", font_size=26, color=GOLD).move_to(
            [GC_XS[0], 2.24, 0])
        self.row_lab_diff = MathTex(r"\text{bases}-n", font_size=24, color=MUTED).move_to(
            [GC_XS[0], 1.63, 0])
        self.residues = {}
        for n in (12, 13, 14, 15):
            idx = GROWTH_NS.index(n)
            cx = GC_XS[idx]
            res = MathTex(str(n % 4), font_size=54, color=GOLD).move_to([cx, 2.24, 0])
            self._reg(res)
            self.residues[n] = res
        self._reg(self.row_lab_mod)
        self._reg(self.row_lab_diff)
        self._play_at(max(self._now() + 0.02, t_e2 + 0.03),
                      *[FadeOut(o) for o in fade_internals],
                      FadeIn(self.row_lab_mod), FadeIn(self.row_lab_diff),
                      run_time=0.36)
        t_res = max(self._now() + 0.02, t_e2 + 0.48)
        self._play_at(t_res,
                      *[FadeIn(self.residues[n], scale=0.85) for n in (12, 13, 14, 15)],
                      *[self.gcards[n]["diff_val"].animate.scale(1.25).move_to(
                          [GC_XS[GROWTH_NS.index(n)], 1.63, 0])
                        for n in (12, 13, 14, 15)],
                      run_time=0.44)

        self.one_job = caption("only one number's job changes", size=25,
                               color=GOLD, weight="BOLD").move_to([-2.55, 1.05, 0])
        self._reg(self.one_job)
        t_change = self._cue("S05_L4e2", ["change"], 0.44)
        self._play_at(max(self._now() + 0.02, t_change - 0.08),
                      FadeIn(self.one_job, shift=UP * 0.04),
                      run_time=0.38)
        t_job = self._cue("S05_L4e2", ["job"], 0.76)
        self._play_at(max(self._now() + 0.02, t_job - 0.06),
                      *[self._bump(self.gcards[n]["frame"], 1.035)
                        for n in (12, 13, 14, 15)],
                      *[self._bump(self.residues[n], 1.10) for n in (12, 13, 14, 15)],
                      *[self._bump(self.gcards[n]["diff_val"], 1.10)
                        for n in (12, 13, 14, 15)],
                      run_time=0.38)
        self._audit("growth residues 0,1,2,3 above 0,-1,+1,0")
        self._audit_roles("final", N11["bases"], N11["exponents"])
        self._audit("final tableau")

        # hold, then gentle fade
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.75))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
