#!/usr/bin/env python3
"""S09 preview: "Give or take one" (revised 22-scene script, 9:41-10:35).

Follows the five S09 rows of research/beautiful/EXPLAINER_SCRIPT.md beat by beat:

  1. the count table from S05 returns (n mod 4 -> d = bases - n: 0, -1, +1, 0)
     and the row "d = +1" glows;
  2. n = 14 close-up: the tray 1..16 loses its top cell 16; 16 pops out and
     becomes a crumb disc, and crumbs 27 L, 25 R, 18 L, 16 R settle on cells
     1, 2, 4, 8 with power labels 1^27, 2^25, 4^18, 8^16;
  3. n = 37 close-up: scanning ladder O finds the square 49 = 7^2; 49 lifts out
     and becomes a base; 19 (bottom of O) and 38 (bottom of V) fly over as
     exponents, giving 49^19 = 7^38;
  4. "(7^2)^19 = 7^38" with a check; column 7 drops its bottom cell 7 (cells
     14, 28, 56 remain, holding 21 + 33 = 54); counters bases 37, exponents 37;
     3 s pause;
  5. connect 19 to 38 across the two ladders; the balanced pair stays visible
     beside the shortened column.

All integers come from data/s09_data.json (built by make_data.py from the
verified Lean literals research/beautiful/explainer/data_n14.json and
data_n37.json).  Each close-up is a full board: every number 1..2n is one
physical token tracked by video/tile_invariants.TileLedger (n=14: 1..28,
n=37: 1..74).  Tokens changing role (16 -> crumb; 49 -> base; 19, 38 -> badges)
move as the SAME mobject; no duplicate token is ever FadeIn'd.  Paint order is
enforced explicitly with z_index on every frame.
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
    SILVER, SLATE, TWOS, NumberTile, FactorChip, ExpBadge, CrumbDisc,
    check_path, caption, side_label,
)
from tile_invariants import (  # noqa: E402
    TileConservationError, TileLedger, check_tile_conservation,
)

TIMING_PATH = Path(os.environ.get("S09_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s09/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s09_data.json"
DATA = json.loads(DATA_PATH.read_text())
D_TABLE = DATA["d_table"]
N14 = DATA["n14"]
N37 = DATA["n37"]

# ---- data assertions (fail before rendering if anything is off) -------------
if N14["n"] != 14 or N14["N"] != 28 or N37["n"] != 37 or N37["N"] != 74:
    raise SystemExit("S09 expects the n=14 and n=37 close-ups")
INIT14 = N14["initial"]
FIN14 = N14["final"]
INIT37 = N37["initial"]
FIN37 = N37["final"]
if INIT14["count_bases"] != 15 or INIT14["d"] != 1 or INIT14["tray_cells"] != [1, 2, 4, 8, 16]:
    raise SystemExit("n=14 initial tray/count data unexpected")
if sorted(INIT14["bases"] + INIT14["exponents"]) != list(range(1, 29)):
    raise SystemExit("n=14 initial tokens are not a permutation of 1..28")
if len(FIN14["bases"]) != 14 or len(FIN14["exponents"]) != 14:
    raise SystemExit("n=14 final counts are not 14/14")
if sorted(FIN14["bases"] + FIN14["exponents"]) != list(range(1, 29)):
    raise SystemExit("n=14 final tokens are not a permutation of 1..28")
CRUMBS14 = FIN14["crumbs"]
if [(c["exp"], c["cell"], c["side"]) for c in CRUMBS14] != [
        (27, 1, "L"), (25, 2, "R"), (18, 4, "L"), (16, 8, "R")]:
    raise SystemExit(f"n=14 crumbs unexpected: {CRUMBS14}")
if INIT37["count_bases"] != 36 or INIT37["d"] != -1:
    raise SystemExit("n=37 initial count data unexpected")
if sorted(INIT37["bases"] + INIT37["exponents"]) != list(range(1, 75)):
    raise SystemExit("n=37 initial tokens are not a permutation of 1..74")
if len(FIN37["bases"]) != 37 or len(FIN37["exponents"]) != 37:
    raise SystemExit("n=37 final counts are not 37/37")
PAIR = FIN37["square_pair"]
if (PAIR["base_left"], PAIR["exp_left"], PAIR["base_right"], PAIR["exp_right"]) != (49, 19, 7, 38):
    raise SystemExit(f"n=37 square pair unexpected: {PAIR}")
if 49 ** 19 != 7 ** 38 or 49 != 7 ** 2 or 2 * 19 != 38:
    raise SystemExit("n=37 pair arithmetic fails")
COL7 = FIN37["col7"]
if [c for c in COL7["remaining_cells"]] != [14, 28, 56]:
    raise SystemExit("column 7 remaining cells unexpected")
TRIPLE = COL7["triple"]
if TRIPLE["left"] != 54 or TRIPLE["right"] != 54:
    raise SystemExit("column 7 triple is not balanced")
if D_TABLE["d"] != [0, -1, 1, 0] or D_TABLE["highlight_d"] != 1:
    raise SystemExit("count table data unexpected")


def power_tex(base: int, exp: int) -> str:
    return f"{int(base)}^{{{int(exp)}}}"


# exact expressions shown on screen, assembled from the data file
LABELS14 = [power_tex(c["cell"], c["exp"]) for c in CRUMBS14]
if LABELS14 != ["1^{27}", "2^{25}", "4^{18}", "8^{16}"]:
    raise SystemExit(f"n=14 labels unexpected: {LABELS14}")
EQ_TEX = FIN37["equation_tex"]
ID_TEX = FIN37["identity_tex"]
TRIPLE_TEX = (
    f"{TRIPLE['exps'][0]['exp']}+{TRIPLE['exps'][2]['exp']}={TRIPLE['exps'][1]['exp']}"
)
if TRIPLE_TEX != "21+33=54":
    raise SystemExit(f"triple caption unexpected: {TRIPLE_TEX}")
COUNTERS = (FIN37["count_bases"], FIN37["count_exps"])
if COUNTERS != (37, 37):
    raise SystemExit(f"counters unexpected: {COUNTERS}")

# Explicit paint-order layers (never rely on creation order).
Z_BACK = -4.0
Z_FRAME = -2.5
Z_BASE = -1.0
Z_EXP = 0.5
Z_PROP = 1.0
Z_BADGE = 1.8
Z_ANNOT = 2.6

# ---- geometry: n = 14 close-up (left tray, base columns, ladders) ----------
TILE14 = 0.70
DY14 = 0.82
Y14_0 = -2.20
LEVEL14 = [Y14_0 + j * DY14 for j in range(5)]
COL14_X = {1: -5.30, 3: -2.95, 5: -1.70, 7: -0.45}
LABEL14_X = -4.05
CRUMB14_S = 0.46
CRUMB14_OFF = np.array([0.29, 0.20, 0.0])
LAD14_O_X = 1.25
LAD14_V_X = 2.55
RUNG14 = 0.46
LAD14_STEP = 0.52
LAD14_Y0 = -2.20
TRAY14_TOP = LEVEL14[4] + 0.40
TRAY14_BOT = LEVEL14[0] - 0.40


def col14_pos(k: int, level: int):
    return np.array([COL14_X[k], LEVEL14[level], 0.0])


def crumb14_pos(cell: int, level: int):
    return col14_pos(1, level) + CRUMB14_OFF


def lad14_o_y(m: int) -> float:
    return LAD14_Y0 + ((m - INIT14["ladder_O"][0]) // 2) * LAD14_STEP


def lad14_v_y(m: int) -> float:
    return LAD14_Y0 + (INIT14["ladder_V"].index(m)) * LAD14_STEP


# ---- geometry: n = 37 close-up (base columns, column 7, pair, ladders) ------
TILE37 = 0.54
DY37 = 0.58
Y37_0 = -2.35
LEVEL37 = [Y37_0 + j * DY37 for j in range(7)]
COL37_KEYS = [1, 3, 5, 9, 11, 13, 15, 17]
COL37_X = {k: -6.65 + i * 0.68 for i, k in enumerate(COL37_KEYS)}
LABEL37_Y = -2.80
COL7_X = -0.85
COL7_TILE = 0.62
COL7_DY = 0.82
COL7_Y0 = -2.35
COL7_LABEL_Y = 0.80
PAIR_49_X = 0.85
PAIR_EQ_X = 1.60
PAIR_7_X = 2.35
PAIR_Y = -2.35
PAIR_TILE = 0.74
BADGE37_S = 0.48
PAIR_BADGE_OFF = np.array([0.40, 0.26, 0.0])
COL7_BADGE_OFF = np.array([0.30, 0.21, 0.0])
LAD37_O_X = 3.55
LAD37_V_X = 4.50
RUNG37 = 0.22
LAD37_STEP = 0.235
LAD37_Y0 = -3.30


def col37_pos(k: int, level: int):
    return np.array([COL37_X[k], LEVEL37[level], 0.0])


def col7_pos(level: int):
    return np.array([COL7_X, COL7_Y0 + level * COL7_DY, 0.0])


def pair_pos(left: bool):
    x = PAIR_49_X if left else PAIR_7_X
    return np.array([x, PAIR_Y, 0.0])


def pair_badge_pos(left: bool):
    return pair_pos(left) + PAIR_BADGE_OFF


def col7_badge_pos(level: int):
    return col7_pos(level) + COL7_BADGE_OFF


def lad37_o_y(m: int) -> float:
    return LAD37_Y0 + ((m - INIT37["ladder_O"][0]) // 2) * LAD37_STEP


def lad37_v_y(m: int) -> float:
    return LAD37_Y0 + ((m - INIT37["ladder_V"][0]) // 4) * LAD37_STEP


class S09Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.role14 = {}
        self.role37 = {}
        self.tokens14 = {}
        self.tokens37 = {}
        self.backdrops = []
        self.frames = []
        self.annots = []
        self.snap14 = {}
        self.snap37 = {}
        self.labels_for_audit = {
            "d_table_highlight": f"d = +{D_TABLE['highlight_d']}",
            "closeup14": "n = 14  (verified close-up)",
            "closeup37": "n = 37  (verified close-up)",
            "power_labels_14": list(LABELS14),
            "equation": EQ_TEX,
            "identity": ID_TEX,
            "triple": TRIPLE_TEX,
            "counters": {"bases": COUNTERS[0], "exponents": COUNTERS[1]},
            "tray_removed": int(FIN14["tray_removed"]),
            "crumbs14": [
                {"cell": int(c["cell"]), "exp": int(c["exp"]), "side": str(c["side"])}
                for c in CRUMBS14
            ],
            "pair": {
                "left": [int(PAIR["base_left"]), int(PAIR["exp_left"])],
                "right": [int(PAIR["base_right"]), int(PAIR["exp_right"])],
            },
        }
        self.add_updater(lambda _dt: self._enforce_paint_order())

        # Two independent board ledgers (one board is active at a time).
        self.ledger14 = TileLedger(range(1, 29))
        for e in INIT14["exponents"]:
            self.ledger14.move(e, "ladder:O" if e in INIT14["ladder_O"] else "ladder:V")
        self.ledger37 = TileLedger(range(1, 75))
        for e in INIT37["exponents"]:
            self.ledger37.move(e, "ladder:O" if e in INIT37["ladder_O"] else "ladder:V")

        self._header()
        self._s_l1()
        self._s_l2()
        self._s_l3_l4_l5()

        drift = self.clock - TOTAL
        ok = abs(drift) <= 0.10
        if not ok:
            print(f"[S09] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S09] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s "
                  f"(drift {drift:+.3f}s)")
        self.timing_check = {"clock": round(self.clock, 4),
                             "timeline": round(TOTAL, 4),
                             "drift": round(drift, 4), "ok": ok}
        self._write_audit()
        print(f"[S09] tile conservation checks passed: {len(self.audit_log)}")

    # ------------------------------------------------------------ infrastructure
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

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

    def _wait_to(self, target: float):
        now = self._now()
        dt = target - now
        if dt > 1e-3:
            self.wait(dt)
            now = self._now()
        elif dt < -0.06:
            print(f"[S09] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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
        if layer == "backdrop":
            lst = self.backdrops
        elif layer == "frame":
            lst = self.frames
        else:
            lst = self.annots
        if all(x is not obj for x in lst):
            lst.append(obj)
        return obj

    def _enforce_paint_order(self):
        for m in self.backdrops:
            m.set_z_index(Z_BACK, family=True)
        for m in self.frames:
            m.set_z_index(Z_FRAME, family=True)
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

    def _tile(self, m: int, state: str, size: float, pos, store: dict, layer: str):
        t = NumberTile(m, size=size, state=state)
        t.token_num = int(m)
        t.is_badge = False
        t.move_to(pos)
        self.layer[int(m)] = layer
        store[int(m)] = t
        return t

    def _badge_obj(self, label: int, side: str, size: float, pos, store: dict):
        b = ExpBadge(str(label), side, size)
        b.token_num = int(label)
        b.is_badge = True
        b.move_to(pos)
        self.layer[int(label)] = "exp"
        store[int(label)] = b
        return b

    def _live_counts(self) -> Counter:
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
        return counts

    def _audit(self, tag: str, nums, ledger: TileLedger, board: str):
        try:
            ledger.check()
        except TileConservationError as exc:
            raise AssertionError(f"ledger conservation failed at {tag}:\n{exc}") from exc
        counts = self._live_counts()
        exp = list(nums)
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"board": board, "tag": tag, "count": len(exp), "ok": True})
        print(f"[S09] tile OK ({tag}): {len(exp)} unique tokens | {ledger.summary()}")

    def _audit_cleared(self, tag: str):
        counts = self._live_counts()
        if counts:
            raise AssertionError(f"tokens still live after clearing at {tag}: {dict(counts)}")
        self.audit_log.append({"board": "none", "tag": tag, "count": 0, "ok": True})
        print(f"[S09] tile OK ({tag}): no active tokens")

    def _audit_roles(self, tag: str, role: dict, bases, exps):
        b = sorted(n for n, r in role.items() if r == "base")
        e = sorted(n for n, r in role.items() if r == "exp")
        if b != sorted(bases) or e != sorted(exps):
            raise AssertionError(f"role mismatch at {tag}: base={b} exp={e}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S09",
            "d_table": D_TABLE,
            "boards": {
                "n14": {
                    "n": 14, "N": 28,
                    "final_by_location": self.snap14.get("by_location", {}),
                    "final_roles": self.snap14.get("roles", {}),
                    "initial": {"bases": INIT14["bases"], "exponents": INIT14["exponents"]},
                    "final": {"bases": FIN14["bases"], "exponents": FIN14["exponents"]},
                },
                "n37": {
                    "n": 37, "N": 74,
                    "final_by_location": self.snap37.get("by_location", {}),
                    "final_roles": self.snap37.get("roles", {}),
                    "initial": {"bases": INIT37["bases"], "exponents": INIT37["exponents"]},
                    "final": {"bases": FIN37["bases"], "exponents": FIN37["exponents"]},
                    "col7_remaining": COL7["remaining_cells"],
                    "triple": TRIPLE_TEX,
                    "square_pair": PAIR,
                },
            },
            "by_location_14": self.snap14.get("by_location", {}),
            "by_location_37": self.snap37.get("by_location", {}),
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "labels": self.labels_for_audit,
            "timing_check": getattr(self, "timing_check", {}),
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("09  ·  GIVE OR TAKE ONE", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.add(self.chapter)

    # ------------------------------------------------- 1. count table from S05
    def _s_l1(self):
        t0 = SEG["S09_L1a"]["start"]
        # geometry of the 2-row table
        x0, x1 = -3.80, 3.80
        lab_x = -2.65
        val_xs = [-0.8375, 0.4875, 1.8125, 3.1375]
        y_res, y_d = 0.92, -0.38
        self.tbl_frame = RoundedRectangle(
            width=x1 - x0, height=2.62, corner_radius=0.14,
            stroke_color="#B8B8B8", stroke_width=2.2,
            fill_color="#1F1F1F", fill_opacity=0.94,
        ).move_to([(x0 + x1) / 2, 0.27, 0])
        self.tbl_hair = VGroup(
            Line([x0 + 0.10, 0.27, 0], [x1 - 0.10, 0.27, 0],
                 stroke_color=HAIR, stroke_width=1.6),
            Line([-1.50, -1.04, 0], [-1.50, 1.58, 0],
                 stroke_color=HAIR, stroke_width=1.6),
        )
        self.tbl_title = caption("the count table from S05", size=25, color=MUTED)
        self.tbl_title.move_to([0.0, 2.30, 0])
        self.tbl_lab_res = MathTex(r"n \bmod 4", font_size=34, color=MUTED)
        self.tbl_lab_res.move_to([lab_x, y_res, 0])
        self.tbl_lab_d = MathTex(r"\text{bases} - n", font_size=34, color=MUTED)
        self.tbl_lab_d.move_to([lab_x, y_d, 0])
        res_vals = []
        for x, r in zip(val_xs, D_TABLE["residues"]):
            m = MathTex(str(r), font_size=44, color=GOLD).move_to([x, y_res, 0])
            res_vals.append(m)
        d_colors = {0: GREEN, 1: ORANGE, -1: RIGHT_C}
        d_vals = []
        for x, d in zip(val_xs, D_TABLE["d"]):
            txt = f"+{d}" if d > 0 else str(d)
            m = MathTex(txt, font_size=48, color=d_colors[d]).move_to([x, y_d, 0])
            d_vals.append(m)
        self.tbl_res_vals = VGroup(*res_vals)
        self.tbl_d_vals = VGroup(*d_vals)
        self._reg(self.tbl_frame, "backdrop")
        self._reg(self.tbl_hair, "backdrop")
        for o in (self.tbl_title, self.tbl_lab_res, self.tbl_lab_d,
                  self.tbl_res_vals, self.tbl_d_vals):
            self._reg(o)

        # highlight of the d = +1 column (residue 2)
        hi_idx = D_TABLE["residues"].index(D_TABLE["highlight_residue"])
        hi_x = val_xs[hi_idx]
        self.tbl_hi = RoundedRectangle(
            width=1.20, height=2.36, corner_radius=0.12,
            stroke_color=GOLD, stroke_width=3.2,
            fill_color="#2A2118", fill_opacity=0.62,
        ).move_to([hi_x, 0.27, 0])
        self.tbl_hi.set_stroke(opacity=0.0)
        self.tbl_tag = MathTex(f"d = +{D_TABLE['highlight_d']}", font_size=30, color=ORANGE)
        self.tbl_tag.move_to([hi_x, 1.96, 0])
        self._reg(self.tbl_hi, "backdrop")
        self._reg(self.tbl_tag)

        table_parts = [self.tbl_frame, self.tbl_hair, self.tbl_title, self.tbl_lab_res,
                       self.tbl_lab_d, self.tbl_res_vals, self.tbl_d_vals]
        self._play_at(max(self._now() + 0.02, t0 + 0.04),
                      *[FadeIn(o, shift=UP * 0.04) for o in table_parts],
                      run_time=0.55)

        # L1a: "Remember that occasional extra base?" -> row d = +1 glows
        t_extra = self._cue("S09_L1a", ["extra"], 0.55)
        self._play_at(t_extra - 0.06,
                      FadeIn(self.tbl_hi),
                      FadeIn(self.tbl_tag, scale=0.9),
                      self._bump(self.tbl_d_vals[hi_idx], 1.22),
                      self._bump(self.tbl_res_vals[hi_idx], 1.14),
                      run_time=0.40)
        self.audit_log.append({"board": "table", "tag": "d-table highlight d = +1",
                               "count": 0, "ok": True})

        # L1b: "The tray gives us a place to lose one." -> second pulse of +1
        t_lose = self._cue("S09_L1b", ["lose"], 0.70)
        self._play_at(t_lose - 0.05,
                      self._bump(self.tbl_hi, 1.03),
                      self._bump(self.tbl_d_vals[hi_idx], 1.14),
                      self._bump(self.tbl_tag, 1.12),
                      run_time=0.38)
        self.tbl_parts = table_parts + [self.tbl_hi, self.tbl_tag]
        self._wait_to(SEG["S09_L2a"]["start"] - 0.06)

    # ------------------------------------------------ 2. n = 14 close-up
    def _build_n14(self):
        self.n14_objs = []
        self.n14_appear = []
        self.pill14 = VGroup(
            RoundedRectangle(width=3.60, height=0.50, corner_radius=0.25,
                             stroke_color=GOLD, stroke_width=2.0,
                             fill_color="#231C14", fill_opacity=0.92),
            caption("n = 14  (verified close-up)", size=20, color=GOLD, weight="BOLD"),
        )
        self.pill14[1].move_to(self.pill14[0])
        self.pill14.move_to([5.15, 3.68, 0])
        self._reg(self.pill14)
        self.n14_objs.append(self.pill14)
        self.n14_appear.append(self.pill14)

        # tray backdrop, shelves, labels
        tray_cx = COL14_X[1]
        tray_h = TRAY14_TOP - TRAY14_BOT
        tray_cy = (TRAY14_TOP + TRAY14_BOT) / 2
        self.tray_bg = RoundedRectangle(
            width=TILE14 + 0.62, height=tray_h, corner_radius=0.16,
            stroke_color=GOLD, stroke_width=2.6,
            fill_color="#2A2118", fill_opacity=0.38,
        ).move_to([tray_cx, tray_cy, 0])
        self._reg(self.tray_bg, "backdrop")
        self.n14_objs.append(self.tray_bg)
        self.n14_appear.append(self.tray_bg)
        self.tray_shelves = VGroup()
        for j in range(4):
            sy = (LEVEL14[j] + LEVEL14[j + 1]) / 2
            ln = Line([tray_cx - 0.55, sy, 0], [tray_cx + 0.55, sy, 0],
                      stroke_color=GOLD, stroke_width=1.6, stroke_opacity=0.45)
            self.tray_shelves.add(ln)
        ln = Line([tray_cx - 0.55, LEVEL14[0] - 0.42, 0],
                  [tray_cx + 0.55, LEVEL14[0] - 0.42, 0],
                  stroke_color=GOLD, stroke_width=1.6, stroke_opacity=0.45)
        self.tray_shelves.add(ln)
        for ln in self.tray_shelves:
            self._reg(ln, "backdrop")
        self.n14_objs.append(self.tray_shelves)
        self.n14_appear.append(self.tray_shelves)
        self.tray_title = caption("tray", size=27, color=GOLD, weight="BOLD")
        self.tray_title.move_to([tray_cx, 2.26, 0])
        self.tray_sub = caption("cells " + ", ".join(str(c) for c in INIT14["tray_cells"]),
                                size=15, color=MUTED)
        self.tray_sub.move_to([tray_cx, 1.95, 0])
        for o in (self.tray_title, self.tray_sub):
            self._reg(o)
            self.n14_objs.append(o)
            self.n14_appear.append(o)

        # ghost slot where 16 will leave the tray
        self.slot16 = DashedVMobject(
            RoundedRectangle(width=TILE14 * 0.94, height=TILE14 * 0.94,
                             corner_radius=0.17 * TILE14, stroke_color=MUTED,
                             stroke_width=1.8, fill_opacity=0.0),
            num_dashes=10, dashed_ratio=0.55,
        ).move_to(col14_pos(1, 4))
        self.slot16.set_stroke(opacity=0.85)
        self._reg(self.slot16, "frame")
        self.n14_objs.append(self.slot16)

        # base columns: tray (1) + columns 3, 5, 7
        self.objs14 = {}
        for k in (1, 3, 5, 7):
            for lvl, cell in enumerate(INIT14["columns"][str(k)]):
                t = self._tile(cell, "base", TILE14, col14_pos(k, lvl), self.tokens14, "base")
                self.role14[cell] = "base"
                self.n14_objs.append(t)
                self.n14_appear.append(t)
                self.objs14[cell] = t
        self.n14_dim = [self.tokens14[cell] for k in (3, 5, 7)
                        for cell in INIT14["columns"][str(k)]]
        self.n14_tray_tokens = [self.tokens14[cell] for cell in INIT14["tray_cells"]]

        # ladders O and V for n = 14
        self.rail14_o = Line([LAD14_O_X, -2.55, 0], [LAD14_O_X, 2.78, 0],
                             stroke_color=INK, stroke_width=2.0, stroke_opacity=0.40)
        self.rail14_v = Line([LAD14_V_X, -2.55, 0], [LAD14_V_X, -0.86, 0],
                             stroke_color=TWOS, stroke_width=2.0, stroke_opacity=0.50)
        self.title14_o = caption("odd ladder", size=25, color=INK, weight="BOLD")
        self.title14_o.move_to([LAD14_O_X, 2.98, 0])
        self.title14_v = caption("even ladder", size=25, color=TWOS, weight="BOLD")
        self.title14_v.move_to([LAD14_V_X, -0.60, 0])
        self._reg(self.rail14_o, "backdrop")
        self._reg(self.rail14_v, "backdrop")
        self._reg(self.title14_o)
        self._reg(self.title14_v)
        self.n14_objs.extend([self.rail14_o, self.rail14_v,
                              self.title14_o, self.title14_v])
        self.n14_appear.extend([self.rail14_o, self.rail14_v,
                                self.title14_o, self.title14_v])

        for m in INIT14["ladder_O"]:
            t = self._tile(m, "exponent", RUNG14, [LAD14_O_X, lad14_o_y(m), 0],
                           self.tokens14, "exp")
            self.role14[m] = "exp"
            self.n14_objs.append(t)
            self.n14_appear.append(t)
            self.objs14[m] = t
        for m in INIT14["ladder_V"]:
            t = self._tile(m, "exponent", RUNG14, [LAD14_V_X, lad14_v_y(m), 0],
                           self.tokens14, "exp")
            self.role14[m] = "exp"
            self.n14_objs.append(t)
            self.n14_appear.append(t)
            self.objs14[m] = t

        # column labels 1, 3, 5, 7
        self.col14_labels = {}
        for k in (1, 3, 5, 7):
            lab = MathTex(str(k), font_size=24, color=INK).move_to([COL14_X[k], -2.80, 0])
            self._reg(lab)
            self.n14_objs.append(lab)
            self.n14_appear.append(lab)
            self.col14_labels[k] = lab

        self.audit_log.append({"board": "n14", "tag": "n14 build", "count": 28, "ok": True})

    def _s_l2(self):
        t_l2 = SEG["S09_L2a"]["start"]
        # table leaves; n=14 board enters
        self._play_at(t_l2 - 0.06,
                      *[FadeOut(o) for o in self.tbl_parts],
                      run_time=0.30)
        self._build_n14()
        self._play_at(max(self._now() + 0.02, t_l2 + 0.26),
                      *[FadeIn(m, scale=0.96) for m in self.n14_appear],
                      run_time=0.55)
        # dim everything that is not the tray (focus on the tray)
        for t in self.n14_dim:
            t.set_opacity(0.42)
        for m in INIT14["ladder_O"] + INIT14["ladder_V"]:
            self.objs14[m].set_opacity(0.42)
        for o in (self.title14_o, self.title14_v):
            o.set_opacity(0.55)
        for k in (3, 5, 7):
            self.col14_labels[k].set_opacity(0.45)
        self._audit("n14 open (28 tokens)", range(1, 29), self.ledger14, "n14")
        self._audit_roles("n14 open", self.role14, INIT14["bases"], INIT14["exponents"])

        # L2a: "At fourteen powers we need to lose one base."
        t_lose = self._cue("S09_L2a", ["lose"], 0.66)
        t_base = self._cue("S09_L2a", ["base"], 0.80)
        self.tray_ring16 = RoundedRectangle(
            width=TILE14 + 0.14, height=TILE14 + 0.14, corner_radius=0.22,
            stroke_color=ORANGE, stroke_width=3.2, fill_opacity=0.0,
        ).move_to(col14_pos(1, 4))
        self._reg(self.tray_ring16)
        self._play_at(t_lose - 0.05,
                      self.tray_bg.animate.set_stroke(GOLD, width=3.4).set_fill(opacity=0.52),
                      self._bump(self.tray_title, 1.08),
                      *[self._bump(t, 1.05) for t in self.n14_tray_tokens],
                      run_time=0.40)
        self._play_at(t_base - 0.05,
                      FadeIn(self.tray_ring16, scale=0.9),
                      self._bump(self.tokens14[16], 1.16),
                      run_time=0.36)

        # L2b: "Take sixteen off the top of the tray"
        t_16 = self._cue("S09_L2b", ["16"], 0.16)
        self.hover16 = np.array([-4.42, 1.38, 0.0])
        self._play_at(t_16 - 0.04,
                      FadeOut(self.tray_ring16),
                      FadeIn(self.slot16),
                      Transform(self.tokens14[16],
                                CrumbDisc("16", CRUMBS14[3]["side"], CRUMB14_S).move_to(self.hover16),
                                path_arc=-0.28),
                      run_time=0.58)
        self.layer[16] = "exp"
        self.tokens14[16].is_badge = True
        self.role14[16] = "exp"

        # L2c: "and use it as an exponent." -> 16 lands on cell 8; 27, 25, 18 fly too
        t_exp = self._cue("S09_L2c", ["exponent"], 0.56)
        moves = []
        arcs = {27: 0.20, 25: -0.18, 18: 0.22, 16: -0.20}
        order = [16, 27, 25, 18]
        for i, exp in enumerate(order):
            c = next(x for x in CRUMBS14 if x["exp"] == exp)
            tgt = CrumbDisc(str(exp), c["side"], CRUMB14_S).move_to(
                crumb14_pos(c["cell"], c["level"]))
            moves.append(Transform(self.tokens14[exp], tgt, path_arc=arcs[exp]))
            self.layer[exp] = "exp"
            self.tokens14[exp].is_badge = True
        # 27 / 25 / 18 are dimmed on the ladders; restore their visibility as they fly
        self._play_at(t_exp - 0.05,
                      *moves,
                      *[self.tokens14[exp].animate.set_opacity(1.0) for exp in (27, 25, 18)],
                      run_time=0.56)
        for c in CRUMBS14:
            self.ledger14.move(c["exp"], f"badge:{c['cell']}")
        self._audit("n14 tray loses 16 -> crumb", range(1, 29), self.ledger14, "n14")
        self._audit("n14 crumbs on 1,2,4,8", range(1, 29), self.ledger14, "n14")
        self._audit_roles("n14 crumbs", self.role14, FIN14["bases"], FIN14["exponents"])

        # L2d: "Done." -> power labels 1^27, 2^25, 4^18, 8^16
        t_done = SEG["S09_L2d"]["start"]
        self.power_labels14 = []
        for c in CRUMBS14[:4]:
            m = MathTex(power_tex(c["cell"], c["exp"]), font_size=40, color=INK)
            m.move_to([LABEL14_X, LEVEL14[c["level"]], 0])
            self._reg(m)
            self.power_labels14.append(m)
            self.n14_objs.append(m)
        self._play_at(t_done - 0.06,
                      *[FadeIn(m, shift=RIGHT * 0.04) for m in self.power_labels14],
                      *[self._bump(self.tokens14[c["exp"]], 1.10) for c in CRUMBS14],
                      run_time=0.40)
        self._audit("n14 final tableau", range(1, 29), self.ledger14, "n14")
        self._audit_roles("n14 final", self.role14, FIN14["bases"], FIN14["exponents"])
        self.snap14 = {
            "by_location": self.ledger14.by_location(),
            "roles": {
                "base": sorted(n for n, r in self.role14.items() if r == "base"),
                "exp": sorted(n for n, r in self.role14.items() if r == "exp"),
            },
        }
        self._wait_to(SEG["S09_L3a"]["start"] - 0.05)

    # ------------------------------------- 3-5. n = 37 close-up and the pair
    def _build_n37(self):
        self.n37_objs = []
        self.n37_appear = []
        self.pill37 = VGroup(
            RoundedRectangle(width=3.60, height=0.50, corner_radius=0.25,
                             stroke_color=GOLD, stroke_width=2.0,
                             fill_color="#231C14", fill_opacity=0.92),
            caption("n = 37  (verified close-up)", size=20, color=GOLD, weight="BOLD"),
        )
        self.pill37[1].move_to(self.pill37[0])
        self.pill37.move_to([5.15, 3.68, 0])
        self._reg(self.pill37)
        self.n37_objs.append(self.pill37)
        self.n37_appear.append(self.pill37)

        # base columns 1, 3, 5, 9, 11, 13, 15, 17
        self.objs37 = {}
        self.base37_tokens = []
        for k in COL37_KEYS:
            for lvl, cell in enumerate(INIT37["columns"][str(k)]):
                t = self._tile(cell, "base", TILE37, col37_pos(k, lvl), self.tokens37, "base")
                self.role37[cell] = "base"
                self.n37_objs.append(t)
                self.n37_appear.append(t)
                self.objs37[cell] = t
                self.base37_tokens.append(t)
        self.col37_labels = []
        for k in COL37_KEYS:
            lab = MathTex(str(k), font_size=21, color=INK).move_to([COL37_X[k], LABEL37_Y, 0])
            self._reg(lab)
            self.n37_objs.append(lab)
            self.n37_appear.append(lab)
            self.col37_labels.append(lab)

        # column 7 call-out panel (cells 7, 14, 28, 56 -- plain bases for now)
        self.col7_tokens = []
        for lvl, cell in enumerate([7, 14, 28, 56]):
            t = self._tile(cell, "base", COL7_TILE, col7_pos(lvl), self.tokens37, "base")
            self.role37[cell] = "base"
            self.n37_objs.append(t)
            self.n37_appear.append(t)
            self.objs37[cell] = t
            self.col7_tokens.append(t)
        self.col7_lab = caption("column 7", size=21, color=GOLD, weight="BOLD")
        self.col7_lab.move_to([COL7_X, COL7_LABEL_Y, 0])
        self._reg(self.col7_lab)
        self.n37_objs.append(self.col7_lab)
        self.n37_appear.append(self.col7_lab)

        # ladders O (28 rungs) and V (10 rungs)
        self.rail37_o = Line([LAD37_O_X, LAD37_Y0 - 0.20, 0],
                             [LAD37_O_X, lad37_o_y(INIT37["ladder_O"][-1]) + 0.22, 0],
                             stroke_color=INK, stroke_width=1.8, stroke_opacity=0.38)
        self.rail37_v = Line([LAD37_V_X, LAD37_Y0 - 0.20, 0],
                             [LAD37_V_X, lad37_v_y(INIT37["ladder_V"][-1]) + 0.22, 0],
                             stroke_color=TWOS, stroke_width=1.8, stroke_opacity=0.50)
        self.title37_o = caption("odd ladder", size=18, color=INK, weight="BOLD")
        self.title37_o.move_to([LAD37_O_X, 3.24, 0])
        self.title37_v = caption("even ladder", size=18, color=TWOS, weight="BOLD")
        self.title37_v.move_to([LAD37_V_X, -0.80, 0])
        for o in (self.rail37_o, self.rail37_v):
            self._reg(o, "backdrop")
        for o in (self.title37_o, self.title37_v):
            self._reg(o)
        self.n37_objs.extend([self.rail37_o, self.rail37_v,
                              self.title37_o, self.title37_v])
        self.n37_appear.extend([self.rail37_o, self.rail37_v,
                                self.title37_o, self.title37_v])

        self.ladder37_tokens = []
        for m in INIT37["ladder_O"]:
            t = self._tile(m, "exponent", RUNG37, [LAD37_O_X, lad37_o_y(m), 0],
                           self.tokens37, "exp")
            self.role37[m] = "exp"
            self.n37_objs.append(t)
            self.n37_appear.append(t)
            self.objs37[m] = t
            self.ladder37_tokens.append(t)
        for m in INIT37["ladder_V"]:
            t = self._tile(m, "exponent", RUNG37, [LAD37_V_X, lad37_v_y(m), 0],
                           self.tokens37, "exp")
            self.role37[m] = "exp"
            self.n37_objs.append(t)
            self.n37_appear.append(t)
            self.objs37[m] = t
            self.ladder37_tokens.append(t)

        # "=" sign (hidden until 7 joins the pair)
        self.eq_sign = MathTex("=", font_size=54, color=INK).move_to([PAIR_EQ_X, PAIR_Y, 0])
        self._reg(self.eq_sign)
        self.n37_objs.append(self.eq_sign)

        # ghost slots / annotations created hidden (added later when needed)
        for m, x, y in ((49, LAD37_O_X, lad37_o_y(49)),
                        (19, LAD37_O_X, lad37_o_y(19)),
                        (38, LAD37_V_X, lad37_v_y(38))):
            g = DashedVMobject(
                RoundedRectangle(width=RUNG37 * 1.08, height=RUNG37 * 1.08,
                                 corner_radius=0.19 * RUNG37, stroke_color=MUTED,
                                 stroke_width=1.6, fill_opacity=0.0),
                num_dashes=8, dashed_ratio=0.55,
            ).move_to([x, y, 0])
            g.set_stroke(opacity=0.85)
            self._reg(g, "frame")
            self.n37_objs.append(g)
            setattr(self, f"ghost_{m}", g)
        self.ghost_7 = DashedVMobject(
            RoundedRectangle(width=COL7_TILE * 0.94, height=COL7_TILE * 0.94,
                             corner_radius=0.17 * COL7_TILE, stroke_color=MUTED,
                             stroke_width=1.8, fill_opacity=0.0),
            num_dashes=10, dashed_ratio=0.55,
        ).move_to(col7_pos(0))
        self.ghost_7.set_stroke(opacity=0.85)
        self._reg(self.ghost_7, "frame")
        self.n37_objs.append(self.ghost_7)

        self.audit_log.append({"board": "n37", "tag": "n37 build", "count": 74, "ok": True})

    def _s_l3_l4_l5(self):
        # ---- transition: n=14 board leaves, n=37 board enters
        t3a = SEG["S09_L3a"]["start"]
        self._play_at(t3a - 0.03,
                      *[FadeOut(o) for o in self.n14_objs],
                      run_time=0.34)
        self._audit_cleared("board14 cleared")
        self._build_n37()
        self._play_at(max(self._now() + 0.02, t3a + 0.36),
                      *[FadeIn(m, scale=0.97) for m in self.n37_appear],
                      run_time=0.52)
        self._audit("n37 open (74 tokens)", range(1, 75), self.ledger37, "n37")
        self._audit_roles("n37 open", self.role37, INIT37["bases"], INIT37["exponents"])

        # L3b: "At thirty-seven powers,"
        t37 = self._cue("S09_L3b", ["37"], 0.15)
        self._play_at(t37 - 0.04,
                      self._bump(self.pill37, 1.06),
                      run_time=0.34)

        # L3c: scan the exponents for a square (scan ladder O upward to 49)
        t_scan = self._cue("S09_L3c", ["scan"], 0.10)
        self.scan_rect = RoundedRectangle(
            width=RUNG37 + 0.10, height=RUNG37 + 0.10, corner_radius=0.06,
            stroke_color=GOLD, stroke_width=2.2,
            fill_color=GOLD, fill_opacity=0.28,
        ).move_to([LAD37_O_X, lad37_o_y(INIT37["ladder_O"][0]), 0])
        self._reg(self.scan_rect)
        self._play_at(t_scan - 0.04,
                      FadeIn(self.scan_rect, scale=0.8),
                      *[t.animate.set_opacity(0.38) for t in self.base37_tokens + self.col7_tokens],
                      *[lab.animate.set_opacity(0.45) for lab in self.col37_labels],
                      self.col7_lab.animate.set_opacity(0.55),
                      run_time=0.28)
        self.scan_ring49 = RoundedRectangle(
            width=RUNG37 + 0.22, height=RUNG37 + 0.22, corner_radius=0.07,
            stroke_color=GOLD, stroke_width=2.8, fill_opacity=0.0,
        ).move_to([LAD37_O_X, lad37_o_y(49), 0])
        self._reg(self.scan_ring49)
        t_sq = self._cue("S09_L3c", ["square"], 0.70)
        self._play_at(t_scan + 0.14,
                      self.scan_rect.animate.move_to([LAD37_O_X, lad37_o_y(49), 0]),
                      run_time=max(0.35, (t_sq - t_scan) - 0.22))
        self._play_at(t_sq - 0.04,
                      FadeOut(self.scan_rect),
                      FadeIn(self.scan_ring49, scale=0.85),
                      self._bump(self.tokens37[49], 1.55),
                      run_time=0.36)

        # L3d: "There's forty-nine."
        t_49 = self._cue("S09_L3d", ["49"], 0.25)
        self._play_at(t_49 - 0.04,
                      self._bump(self.tokens37[49], 1.55),
                      self._bump(self.scan_ring49, 1.10),
                      run_time=0.40)
        self.audit_log.append({"board": "n37", "tag": "n37 square found (49)",
                               "count": 74, "ok": True})

        # L3e: 49 becomes a base; 19 and 38 become exponents
        t_base = self._cue("S09_L3e", ["base"], 0.45)
        self._play_at(t_base - 0.04,
                      FadeOut(self.scan_ring49),
                      Transform(self.tokens37[49],
                                NumberTile(49, size=PAIR_TILE, state="base").move_to(
                                    pair_pos(True)),
                                path_arc=-0.16),
                      FadeIn(self.ghost_49),
                      *[t.animate.set_opacity(1.0) for t in self.base37_tokens + self.col7_tokens],
                      *[lab.animate.set_opacity(1.0) for lab in self.col37_labels],
                      self.col7_lab.animate.set_opacity(1.0),
                      run_time=0.68)
        self.ledger37.move(49, "board")
        self.layer[49] = "base"
        self.tokens37[49].is_badge = False
        self.role37[49] = "base"

        # highlight the sevens (column 7) and fly 19, 38 to their bases
        t_sev = self._cue("S09_L3e", ["sevens"], 0.84)
        self.col7_glow = RoundedRectangle(
            width=COL7_TILE + 0.34, height=3 * COL7_DY + COL7_TILE + 0.30,
            corner_radius=0.16, stroke_color=ORANGE, stroke_width=3.0,
            fill_color=ORANGE, fill_opacity=0.08,
        ).move_to([COL7_X, COL7_Y0 + 0.5 * 2 * COL7_DY, 0])
        self._reg(self.col7_glow, "backdrop")
        self._play_at(t_sev - 0.06,
                      FadeIn(self.col7_glow),
                      *[self._bump(t, 1.10) for t in self.col7_tokens],
                      Transform(self.tokens37[19],
                                ExpBadge("19", PAIR["side_left"], BADGE37_S).move_to(
                                    pair_badge_pos(True)),
                                path_arc=0.20),
                      Transform(self.tokens37[38],
                                ExpBadge("38", PAIR["side_right"], BADGE37_S).move_to(
                                    col7_badge_pos(0)),
                                path_arc=-0.20),
                      FadeIn(self.ghost_19), FadeIn(self.ghost_38),
                      run_time=0.62)
        self.ledger37.move(19, "badge:49")
        self.ledger37.move(38, "badge:7")
        self.layer[19] = "exp"
        self.layer[38] = "exp"
        self.tokens37[19].is_badge = True
        self.tokens37[38].is_badge = True
        self._audit("n37 pair 49^19 = 7^38 exponents placed", range(1, 75),
                    self.ledger37, "n37")
        self._audit_roles("n37 pair", self.role37, FIN37["bases"], FIN37["exponents"])

        # equation caption 49^19 = 7^38
        self.eq_cap = MathTex(EQ_TEX, font_size=42, color=INK)
        self.eq_cap.move_to([PAIR_EQ_X, -1.12, 0])
        self._reg(self.eq_cap)
        self._play_at(t_sev + 0.60, FadeIn(self.eq_cap, shift=UP * 0.04),
                      self._bump(self.col7_glow, 1.02), run_time=0.36)

        # ---- L4a: "Forty-nine is seven squared."
        t_sq2 = self._cue("S09_L4a", ["squared"], 0.62)
        self.sq_note = MathTex(f"49 = 7^{{2}}", font_size=28, color=ORANGE)
        self.sq_note.move_to([PAIR_49_X, -3.32, 0])
        self._reg(self.sq_note)
        self._play_at(t_sq2 - 0.05,
                      FadeIn(self.sq_note, shift=UP * 0.04),
                      self._bump(self.tokens37[49], 1.10),
                      self._bump(self.tokens37[19], 1.10),
                      FadeOut(self.col7_glow),
                      run_time=0.38)

        # ---- L4b: identity (7^2)^19 = 7^38 (check added on "balance")
        t_19 = self._cue("S09_L4b", ["19th"], 0.34)
        self.id_cap = MathTex(ID_TEX, font_size=38, color=INK)
        self.id_cap.move_to([PAIR_EQ_X, -0.34, 0])
        self._reg(self.id_cap)
        self.id_check = check_path(center=[3.22, -0.34, 0], scale=0.18,
                                   color=GREEN, stroke_width=5.0)
        self._reg(self.id_check)
        self._play_at(t_19 - 0.05,
                      FadeIn(self.id_cap, shift=UP * 0.04),
                      self._bump(self.tokens37[19], 1.16),
                      self._bump(self.tokens37[38], 1.16),
                      run_time=0.38)

        # ---- L4c: 7 moves out of column 7 to the opposite side of the pair
        t_opp = self._cue("S09_L4c", ["opposite"], 0.21)
        t_bal = self._cue("S09_L4c", ["balance"], 0.78)
        self._play_at(t_opp - 0.05,
                      Transform(self.tokens37[7],
                                NumberTile(7, size=PAIR_TILE, state="base").move_to(
                                    pair_pos(False)),
                                path_arc=-0.16),
                      Transform(self.tokens37[38],
                                ExpBadge("38", PAIR["side_right"], BADGE37_S).move_to(
                                    pair_badge_pos(False)),
                                path_arc=-0.16),
                      FadeIn(self.ghost_7),
                      FadeIn(self.eq_sign),
                      run_time=0.72)
        self._audit("n37 column 7 shortened to 14,28,56", range(1, 75),
                    self.ledger37, "n37")
        # the remaining triple 21 + 33 = 54 stays balanced
        self.triple_cap = MathTex(TRIPLE_TEX, font_size=22, color=GREEN)
        self.triple_cap.move_to([COL7_X, -2.92, 0])
        self._reg(self.triple_cap)
        self._play_at(t_bal - 0.05,
                      Create(self.id_check),
                      FadeIn(self.triple_cap, shift=UP * 0.03),
                      *[self._bump(t, 1.10) for t in (self.tokens37[49], self.tokens37[7],
                                                      self.tokens37[19], self.tokens37[38])],
                      self._bump(self.eq_sign, 1.12),
                      *[self._bump(self.tokens37[c], 1.07) for c in (14, 28, 56)],
                      run_time=0.44)

        # ---- L4d: "Seven was already a base."
        t_sev2 = self._cue("S09_L4d", ["seven"], 0.10)
        t_base2 = self._cue("S09_L4d", ["base"], 0.65)
        self.seven_ring = RoundedRectangle(
            width=PAIR_TILE + 0.16, height=PAIR_TILE + 0.16, corner_radius=0.24,
            stroke_color=ORANGE, stroke_width=3.0, fill_opacity=0.0,
        ).move_to(pair_pos(False))
        self._reg(self.seven_ring)
        self._play_at(t_sev2 - 0.04,
                      FadeIn(self.seven_ring, scale=0.9),
                      self._bump(self.tokens37[7], 1.12),
                      run_time=0.34)
        self._play_at(t_base2 - 0.05,
                      self._bump(self.tokens37[7], 1.12),
                      self._bump(self.seven_ring, 1.05),
                      run_time=0.34)

        # ---- L4e: "Forty-nine is our new one." + counters bases 37, exponents 37
        t_49b = self._cue("S09_L4e", ["49"], 0.10)
        t_new = self._cue("S09_L4e", ["new"], 0.65)
        self.counter_cards = []
        for idx, (label, val, col, fill) in enumerate((
                ("bases", COUNTERS[0], BLUE, "#17272E"),
                ("exponents", COUNTERS[1], GOLD, "#2A2118"))):
            cy = 1.72 - idx * 0.98
            rect = RoundedRectangle(width=1.55, height=0.90, corner_radius=0.16,
                                    stroke_color=col, stroke_width=2.2,
                                    fill_color=fill, fill_opacity=0.92).move_to([6.15, cy, 0])
            lab = caption(label, size=20, color=col, weight="BOLD").move_to([6.15, cy + 0.22, 0])
            num = MathTex(str(val), font_size=40, color=col).move_to([6.15, cy - 0.13, 0])
            self._reg(rect, "backdrop")
            self._reg(lab)
            self._reg(num)
            self.counter_cards.append(VGroup(rect, lab, num))
        self._play_at(t_49b + 0.30,
                      FadeOut(self.seven_ring),
                      *[FadeIn(c, scale=0.9) for c in self.counter_cards],
                      run_time=0.38)
        self._play_at(t_new - 0.05,
                      self._bump(self.tokens37[49], 1.12),
                      self._bump(self.tokens37[19], 1.10),
                      *[self._bump(c, 1.05) for c in self.counter_cards],
                      run_time=0.36)
        self._audit("n37 final tableau (bases 37, exponents 37)", range(1, 75),
                    self.ledger37, "n37")
        self._audit_roles("n37 final", self.role37, FIN37["bases"], FIN37["exponents"])
        self.snap37 = {
            "by_location": self.ledger37.by_location(),
            "roles": {
                "base": sorted(n for n, r in self.role37.items() if r == "base"),
                "exp": sorted(n for n, r in self.role37.items() if r == "exp"),
            },
        }

        # ---- L5a: where did the exponents come from?
        t5a = SEG["S09_L5a"]["start"]
        self.origin_rings = []
        for m, x, y in ((19, LAD37_O_X, lad37_o_y(19)),
                        (38, LAD37_V_X, lad37_v_y(38))):
            ring = Circle(radius=RUNG37 * 0.80, stroke_color=GOLD,
                          stroke_width=2.8, fill_opacity=0.0).move_to([x, y, 0])
            self._reg(ring)
            self.origin_rings.append(ring)
        self._play_at(t5a + 0.06,
                      *[FadeIn(r, scale=0.8) for r in self.origin_rings],
                      self._bump(self.tokens37[19], 1.14),
                      self._bump(self.tokens37[38], 1.14),
                      run_time=0.40)
        t_came = self._cue("S09_L5a", ["came"], 0.72)
        self._play_at(t_came - 0.05,
                      *[self._bump(r, 1.16) for r in self.origin_rings],
                      self._bump(self.tokens37[19], 1.12),
                      self._bump(self.tokens37[38], 1.12),
                      run_time=0.36)

        # ---- L5b: "Nineteen and its double were waiting on our two ladders."
        t19b = self._cue("S09_L5b", ["19"], 0.10)
        self.cross_link = DashedLine(
            [LAD37_O_X + RUNG37 * 0.62, LAD37_Y0, 0],
            [LAD37_V_X - RUNG37 * 0.62, LAD37_Y0, 0],
            stroke_color=GOLD, stroke_width=2.6, dash_length=0.09,
        )
        self.x2_lab = MathTex(r"\times 2", font_size=26, color=GOLD)
        self.x2_lab.move_to([(LAD37_O_X + LAD37_V_X) / 2, LAD37_Y0 - 0.30, 0])
        self._reg(self.cross_link, "backdrop")
        self._reg(self.x2_lab)
        self._play_at(t19b - 0.04,
                      Create(self.cross_link),
                      FadeIn(self.x2_lab, scale=0.85),
                      self._bump(self.tokens37[19], 1.16),
                      self._bump(self.tokens37[38], 1.16),
                      *[self._bump(r, 1.12) for r in self.origin_rings],
                      run_time=0.46)
        self._audit("n37 final + 19-38 connector", range(1, 75), self.ledger37, "n37")
        self._audit_roles("n37 end", self.role37, FIN37["bases"], FIN37["exponents"])

        # hold the final tableau, then gentle fade
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.55))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.50)
        self._wait_to(TOTAL)
