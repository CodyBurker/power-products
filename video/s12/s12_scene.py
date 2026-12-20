#!/usr/bin/env python3
"""S12 preview: "Fives and sixes" (revised 22-scene script).

Continues from the mathematical state after S11 (n = 48 board: 48 base tokens
on twelve odd columns; the six triples' 18 exponents are already attached to
columns 13..23; the other 30 exponents sit on the odd / even ladders) and
follows the six revised S12 rows of research/beautiful/EXPLAINER_SCRIPT.md:

  1. five empty strip slots (3 left, 2 right) and the step cards "+2" (odd)
     and "+4" (even); 5 s scripted pause;
  2. generic strips a, b, c (O) on the left against d (O) and w (V) on the
     right, arrows "+2 +2 +2 = +2 +4", "6 = 6";
  3. the one five at n = 48: "49 + 51 + 53 = 67 + 86" (153 = 153); the five
     exponent tokens physically fly from the ladders to column 5 in the order
     49, 67, 51, 86, 53 (L, R, L, R, L);
  4. the one six: V-domino {50, 54} against O-dominoes {63, 65}, {59, 61};
     "54 - 50 = (65 - 63) + (61 - 59)"; the six exponent tokens fly to
     column 3 in the order 50, 54, 65, 63, 61, 59;
  5. generic sliding families (ILLUSTRATION): five-meters A, A - 2, A - 4, ...
     and six-meters all equal (B);
  6. hold the five and six beside their slots; zoom out to reveal the unused
     rungs (the 19 free exponent tokens left on the ladders).

All integers are loaded from data/s12_data.json, which make_data.py computes
from the verified Lean literal research/beautiful/explainer/data_n48.json.
Every number 1..96 is one physical token tracked by the shared
video/tile_invariants.TileLedger: no duplicate tile or badge is ever FadeIn'd,
and a token changing role physically moves (Transform) from its old place.
Paint order is enforced explicitly with z_index (backdrops < bases < exponents
< annotations < badges).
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
    SILVER, SLATE, TWOS, PURPLE, NumberTile, FactorChip, ExpBadge, MeterCard,
    check_path, caption,
)
from tile_invariants import TileConservationError, TileLedger  # noqa: E402

TIMING_PATH = Path(os.environ.get("S12_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s12/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA = json.loads((HERE / "data/s12_data.json").read_text())
N = int(DATA["n"])
NN = int(DATA["N"])
if N != 48 or NN != 96:
    raise SystemExit("S12 expects the n = 48, N = 96 board")
FIVE = DATA["five"]
SIX = DATA["six"]
if FIVE["lhs_sum"] != FIVE["rhs_sum"] or SIX["lhs_value"] != SIX["rhs_value"]:
    raise SystemExit("data equations do not balance")
if FIVE["column"] != 5 or SIX["column"] != 3:
    raise SystemExit("five/six columns are not 5/3")
if SIX["step_four"] != 4 or SIX["step_two"] != [2, 2]:
    raise SystemExit("six step shape is not 4 against 2 + 2")
if sorted(DATA["bases"] + DATA["exponents"]) != list(range(1, 97)):
    raise SystemExit("tokens are not a permutation of 1..96")
if DATA["family"]["five_torques"][0] != FIVE["torque"]:
    raise SystemExit("five family does not start at the n=48 five torque")
if DATA["family"]["six_torques"][0] != SIX["torque"]:
    raise SystemExit("six family does not start at the n=48 six torque")
if len(set(DATA["family"]["six_torques"])) != 1:
    raise SystemExit("six family torques differ")

# ---- data maps ---------------------------------------------------------------
COL_KEYS = sorted(int(k) for k in DATA["columns"])
BASES = list(DATA["bases"])
EXPS = list(DATA["exponents"])
BASE_POS: dict[int, tuple[int, int]] = {}
BADGE_INFO: dict[int, dict] = {}
for _k, _col in DATA["columns"].items():
    for _c in _col["cells"]:
        BASE_POS[int(_c["cell"])] = (int(_k), int(_c["level"]))
        BADGE_INFO[int(_c["exp"])] = {
            "column": int(_k), "cell": int(_c["cell"]),
            "level": int(_c["level"]), "side": _c["side"],
        }
if sorted(BASE_POS) != BASES:
    raise SystemExit("column cells are not the base set")
LADDER_OF: dict[int, str] = {}
for _name in ("O", "V"):
    for _e in DATA["ladders"][_name]:
        LADDER_OF[int(_e)] = _name
FIVE_MEM = {int(m["exp"]): m for m in FIVE["members"]}
SIX_MEM = {int(m["exp"]): m for m in SIX["members"]}
INIT_LADDER = {name: list(DATA["initial_ladders"][name]) for name in ("O", "V")}
FREE = {name: list(DATA["free"][name]) for name in ("O", "V")}
STEP_O = int(DATA["ladders"]["O"][1]) - int(DATA["ladders"]["O"][0])
STEP_V = int(DATA["ladders"]["V"][1]) - int(DATA["ladders"]["V"][0])
if STEP_O != 2 or STEP_V != 4:
    raise SystemExit(f"unexpected ladder steps: O={STEP_O}, V={STEP_V}")
SLOTS_L = len(FIVE["lhs_terms"])
SLOTS_R = len(FIVE["rhs_terms"])
if SLOTS_L != 3 or SLOTS_R != 2:
    raise SystemExit("the five is not three slots against two")
GENERIC_L = SLOTS_L * STEP_O
GENERIC_R = STEP_O + STEP_V
if GENERIC_L != GENERIC_R:
    raise SystemExit("generic five step sums do not balance")
FAM_STEP = int(DATA["family"]["five_step"])

# ---- geometry ----------------------------------------------------------------
# board (12 odd columns 1..23; 7 levels)
BASE_TILE = 0.34
COL_PITCH = 0.445
BX0 = -6.80
COL_X = {k: BX0 + i * COL_PITCH for i, k in enumerate(COL_KEYS)}
Y0 = -2.75
DY = 0.44
LEVEL_Y = [Y0 + j * DY for j in range(7)]
LABEL_Y = -3.04

TRIPLE_BADGE = 0.20
FIVE_BADGE = 0.24

# ladders (actual rungs for every odd 25..95 and every V 50..94)
LAD_O_X = 4.45
LAD_V_X = 5.62
LAD_PITCH = 0.30
LAD_O_Y25 = -4.30
LAD_V_Y50 = -0.70
LAD_TOKEN = 0.27

# stage: strip slots (three left, two right)
SLOT_W = 0.86
SLOT_Y = 2.42
SLOT_XS_L = [-4.95, -3.75, -2.55]
EQ_X = -1.80
SLOT_XS_R = [-1.05, 0.15]
SLOT_XS = SLOT_XS_L + SLOT_XS_R
STEP_CARD_X = [1.70, 2.86]
STEP_CARD_Y = 2.52

# family meters (L5)
MET_Y5 = -0.72
MET_Y6 = -2.15
MET_XS = [-0.45, 0.70, 1.85, 3.00]
MET_W, MET_H = 1.0, 0.82

Z_BACK = -4.0
Z_RAIL = -2.5
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2
Z_BADGE = 1.6

ZOOM_H = 11.8
ZOOM_C = [0.10, 0.95, 0.0]


def col_pos(column: int, level: int):
    return np.array([COL_X[column], LEVEL_Y[level], 0.0])


def badge_pos(column: int, level: int, bsize: float):
    return col_pos(column, level) + np.array([0.58 * bsize, 0.50 * bsize, 0.0])


def ladder_pos(e: int):
    name = LADDER_OF[e]
    if name == "O":
        y = LAD_O_Y25 + ((e - 25) // 2) * LAD_PITCH
        return np.array([LAD_O_X, y, 0.0])
    y = LAD_V_Y50 + ((e - 50) // 4) * LAD_PITCH
    return np.array([LAD_V_X, y, 0.0])


def fmt_runs(run_list):
    out = []
    for a, b in run_list:
        out.append(str(a) if a == b else f"{a}-{b}")
    return ", ".join(out)


def fmt_signed(v: int) -> str:
    return f"+{v}" if v > 0 else str(v)


class S12Preview(MovingCameraScene):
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

        self._build_board()
        self._header()
        self._s_slots()
        self._s_five()
        self._s_six()
        self._s_families()
        self._s_end()

        drift = self.clock - TOTAL
        if abs(drift) > 0.15:
            print(f"[S12] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s "
                  f"(drift {drift:+.3f}s)")
        else:
            print(f"[S12] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s "
                  f"(drift {drift:+.3f}s)")
        self._write_audit()
        print(f"[S12] tile conservation checks passed: {len(self.audit_log)}")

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

    def _cue_at(self, seg_id: str, token: str, index: int, frac: float = 0.7) -> float:
        times = self._word_times(seg_id, token)
        if index < len(times):
            return times[index]
        return self._cue(seg_id, [token], frac)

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
            print(f"[S12] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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

    def _nudge(self, mobj, vec, amount: float = 1.0):
        return mobj.animate(rate_func=there_and_back).shift(vec * amount)

    def _reg(self, *objs, layer: str = "annot"):
        lst = self.backdrops if layer == "backdrop" else self.annots
        for obj in objs:
            seen = any(x is obj for x in lst)
            if not seen:
                lst.append(obj)
        return objs[0] if len(objs) == 1 else objs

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

    def _base_tile(self, cell: int, size: float, pos):
        t = NumberTile(cell, size=size, state="base")
        t.token_num = int(cell)
        t.is_badge = False
        t.move_to(pos)
        self.layer[int(cell)] = "base"
        self.tokens[int(cell)] = t
        self.role[int(cell)] = "base"
        return t

    def _badge_token(self, exp: int, side: str, size: float, pos):
        b = ExpBadge(str(exp), side, size)
        b.token_num = int(exp)
        b.is_badge = True
        b.move_to(pos)
        self.layer[int(exp)] = "exp"
        self.tokens[int(exp)] = b
        self.role[int(exp)] = "exp"
        return b

    def _ladder_token(self, exp: int, size: float, pos):
        t = NumberTile(exp, size=size, state="exponent")
        t.token_num = int(exp)
        t.is_badge = False
        t.move_to(pos)
        self.layer[int(exp)] = "exp"
        self.tokens[int(exp)] = t
        self.role[int(exp)] = "exp"
        return t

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
        exp = list(range(1, 97))
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": 96, "ok": True})
        print(f"[S12] tile OK ({tag}): 96 unique tokens | {self.ledger.summary()}")

    def _audit_roles(self, tag: str):
        b = sorted(n for n, r in self.role.items() if r == "base")
        e = sorted(n for n, r in self.role.items() if r == "exp")
        if b != BASES or e != EXPS:
            raise AssertionError(f"role mismatch at {tag}: base={b} exp={e}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S12",
            "n": 48,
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

    # ------------------------------------------------------------------- board
    def _build_board(self):
        self.ledger = TileLedger(range(1, 97))

        # Rails and rung ticks for both ladders (backdrops).
        y_O_min = LAD_O_Y25 - 0.25
        y_O_max = LAD_O_Y25 + 35 * LAD_PITCH + 0.25
        self.rail_O = Line([LAD_O_X, y_O_min, 0], [LAD_O_X, y_O_max, 0],
                           stroke_color=INK, stroke_width=2.4, stroke_opacity=0.34)
        y_V_min = LAD_V_Y50 - 0.25
        y_V_max = LAD_V_Y50 + 11 * LAD_PITCH + 0.25
        self.rail_V = Line([LAD_V_X, y_V_min, 0], [LAD_V_X, y_V_max, 0],
                           stroke_color=TWOS, stroke_width=2.4, stroke_opacity=0.45)
        self._reg(self.rail_O, self.rail_V, layer="backdrop")

        self.rung_ticks = {"O": [], "V": []}
        for e in DATA["ladders"]["O"]:
            p = ladder_pos(e)
            ln = Line([p[0] - 0.24, p[1], 0], [p[0] + 0.24, p[1], 0],
                      stroke_color=INK, stroke_width=1.5, stroke_opacity=0.30)
            self._reg(ln, layer="backdrop")
            self.rung_ticks["O"].append(ln)
        for e in DATA["ladders"]["V"]:
            p = ladder_pos(e)
            ln = Line([p[0] - 0.24, p[1], 0], [p[0] + 0.24, p[1], 0],
                      stroke_color=TWOS, stroke_width=1.5, stroke_opacity=0.42)
            self._reg(ln, layer="backdrop")
            self.rung_ticks["V"].append(ln)

        self.lad_title_O = caption("odd ladder", size=18, color=INK).rotate(PI / 2)
        self.lad_title_O.move_to([4.03, 0.95, 0])
        self.lad_title_V = caption("even ladder", size=18, color=TWOS).rotate(PI / 2)
        self.lad_title_V.move_to([6.07, 0.95, 0])
        self._reg(self.lad_title_O, self.lad_title_V)

        # Base tokens (48).
        self.base_tokens = []
        self.focus_base = {"base": [], "3": [], "5": []}
        for cell in BASES:
            column, level = BASE_POS[cell]
            t = self._base_tile(cell, BASE_TILE, col_pos(column, level))
            self.add(t)
            self.base_tokens.append(t)
            if column == 3:
                self.focus_base["3"].append(t)
            elif column == 5:
                self.focus_base["5"].append(t)
            else:
                self.focus_base["base"].append(t)

        # Column labels.
        self.col_labels = {}
        for k in COL_KEYS:
            lab = MathTex(str(k), font_size=20, color=INK).move_to([COL_X[k], LABEL_Y, 0])
            self._reg(lab)
            self.col_labels[k] = lab

        # Triple exponents already placed by S11 (18 tokens as side-rimmed badges).
        self.triple_tokens = []
        for row in DATA["triple_badges"]:
            e = int(row["exp"])
            b = self._badge_token(
                e, row["side"], TRIPLE_BADGE,
                badge_pos(int(row["column"]), int(row["level"]), TRIPLE_BADGE),
            )
            self.add(b)
            self.ledger.move(e, f"badge:{int(row['cell'])}")
            self.triple_tokens.append(b)

        # Ladder tokens: five/six exponents bright; the 19 free exponents dimmer.
        self.ladder_tokens = []
        focus_exps = set(FIVE_MEM) | set(SIX_MEM)
        for name in ("O", "V"):
            for e in INIT_LADDER[name]:
                t = self._ladder_token(e, LAD_TOKEN, ladder_pos(e))
                self.add(t)
                self.ledger.move(e, f"ladder:{name}")
                self.ladder_tokens.append(t)

        self.add(*self.col_labels.values(),
                 self.lad_title_O, self.lad_title_V,
                 self.rail_O, self.rail_V, *self.rung_ticks["O"], *self.rung_ticks["V"])
        self.add(*self.base_tokens, *self.triple_tokens, *self.ladder_tokens)
        self._audit("open (S11 state)")
        self._audit_roles("open")
        self._audit("ladder tokens on O and V")

        # Initial dimming: the board is context; columns 3 and 5 are the focus.
        for t in self.focus_base["base"]:
            t.set_opacity(0.45)
        for b in self.triple_tokens:
            b.set_opacity(0.42)
        for name in ("O", "V"):
            pass
        for e in INIT_LADDER["O"] + INIT_LADDER["V"]:
            if e not in focus_exps:
                self.tokens[e].set_opacity(0.55)
        self._free_tokens = [self.tokens[e] for name in ("O", "V") for e in FREE[name]]

        # Column highlight frames (created hidden later).
        self.col_glow = {}
        for col, levels in ((5, 5), (3, 6)):
            h = (levels - 1) * DY + BASE_TILE + 0.16
            cy = (LEVEL_Y[0] + LEVEL_Y[levels - 1]) / 2.0
            r = RoundedRectangle(
                width=BASE_TILE + 0.14, height=h, corner_radius=0.10,
                stroke_color=GOLD, stroke_width=2.4,
                fill_color=GOLD, fill_opacity=0.05,
            ).move_to([COL_X[col], cy, 0])
            self._reg(r, layer="backdrop")
            self.col_glow[col] = r

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("12  ·  FIVES AND SIXES", size=25, color=MUTED)
        self.chapter.move_to([-6.72, 3.66, 0], aligned_edge=LEFT)
        self.n48_label = MathTex("n", "=", str(N), font_size=44)
        self.n48_label[0].set_color(BLUE)
        self.n48_label[1].set_color(MUTED)
        self.n48_label[2].set_color(GOLD)
        self.n48_label.move_to([6.35, 3.60, 0])
        self._reg(self.chapter, self.n48_label)
        self.add(self.chapter, self.n48_label)

    # ------------------------------------------------------- L1 + L2: slots/strips
    def _s_slots(self):
        self.slot_frames = []
        for i, x in enumerate(SLOT_XS):
            fr = RoundedRectangle(
                width=SLOT_W, height=SLOT_W, corner_radius=0.15,
                stroke_color=MUTED, stroke_width=2.1, fill_opacity=0.0,
            ).move_to([x, SLOT_Y, 0])
            fr = DashedVMobject(fr, num_dashes=10, dashed_ratio=0.55)
            fr.set_stroke(opacity=0.85)
            self._reg(fr)
            self.slot_frames.append(fr)
        self.eq_sign = MathTex("=", font_size=44, color=INK).move_to([EQ_X, SLOT_Y, 0])
        self._reg(self.eq_sign)

        # Step cards "+2" (odd) and "+4" (even).
        self.step_cards = {}
        cfg = {f"+{STEP_O}": (INK, "odd"),
               f"+{STEP_V}": (TWOS, "even")}
        for i, (lab, (col, sub)) in enumerate(cfg.items()):
            cx = STEP_CARD_X[i]
            box = RoundedRectangle(
                width=0.95, height=0.76, corner_radius=0.14,
                stroke_color=col, stroke_width=2.4,
                fill_color="#202020", fill_opacity=0.92,
            ).move_to([cx, STEP_CARD_Y, 0])
            txt = MathTex(lab, font_size=40, color=col).move_to([cx, STEP_CARD_Y, 0])
            subcap = caption(sub, size=19, color=MUTED).move_to([cx, STEP_CARD_Y - 0.56, 0])
            self._reg(box, txt, subcap)
            self.step_cards[lab] = {"box": box, "txt": txt, "sub": subcap, "parts": [box, txt, subcap]}

        # ---- L1a: empty slots (three left, two right)
        t0 = SEG["S12_L1a"]["start"]
        self._play_at(max(self._now() + 0.05, t0 + 0.08),
                      *[FadeIn(fr, scale=0.9) for fr in self.slot_frames],
                      FadeIn(self.eq_sign),
                      run_time=0.45)
        t_three = self._cue("S12_L1a", ["3"], 0.36)
        self._play_at(max(self._now() + 0.02, t_three - 0.05),
                      *[self._bump(fr, 1.08) for fr in self.slot_frames[:3]],
                      run_time=0.34)
        t_two = self._cue("S12_L1a", ["2"], 0.86)
        self._play_at(max(self._now() + 0.02, t_two - 0.05),
                      *[self._bump(fr, 1.08) for fr in self.slot_frames[3:]],
                      run_time=0.34)

        # ---- L1b: step cards +2 / +4
        t_odd = self._cue("S12_L1b", ["odd"], 0.36)
        sc2 = self.step_cards[f"+{STEP_O}"]
        self._play_at(max(self._now() + 0.02, t_odd - 0.12),
                      *[FadeIn(p, scale=0.9) for p in sc2["parts"]],
                      run_time=0.40)
        t_even = self._cue("S12_L1b", ["even"], 0.80)
        sc4 = self.step_cards[f"+{STEP_V}"]
        self._play_at(max(self._now() + 0.02, t_even - 0.12),
                      *[FadeIn(p, scale=0.9) for p in sc4["parts"]],
                      run_time=0.40)

        # ---- L1c: the question
        self.q_cap = caption("three moves = two?", size=30, color=GOLD, weight="BOLD")
        self.q_cap.move_to([-1.80, 1.32, 0])
        self._reg(self.q_cap)
        t_how = SEG["S12_L1c"]["start"]
        self._play_at(max(self._now() + 0.02, t_how + 0.05),
                      FadeIn(self.q_cap, shift=UP * 0.04),
                      *[self._bump(fr, 1.05) for fr in self.slot_frames],
                      run_time=0.36)
        self._wait_to(SEG["S12_L2a"]["start"] - 0.05)

        # ---- L2a: strips a, b, c on left; d, w on right
        self.strips = {}
        letters = [("a", INK), ("b", INK), ("c", INK), ("d", INK), ("w", TWOS)]
        for x, (ch, col) in zip(SLOT_XS, letters):
            box = RoundedRectangle(
                width=0.70, height=0.70, corner_radius=0.13,
                stroke_color=col, stroke_width=2.4,
                fill_color="#242424" if col == INK else "#182A30", fill_opacity=0.96,
            ).move_to([x, SLOT_Y, 0])
            lab = MathTex(ch, font_size=44,
                          color=INK if col == INK else "#C8ECF5").move_to([x, SLOT_Y, 0])
            self._reg(box, lab)
            self.strips[ch] = {"box": box, "lab": lab, "parts": [box, lab]}

        self.arrows_L = []
        self.arrows_R = []
        arrow_specs = [(SLOT_XS_L[0], f"+{STEP_O}", INK),
                       (SLOT_XS_L[1], f"+{STEP_O}", INK),
                       (SLOT_XS_L[2], f"+{STEP_O}", INK),
                       (SLOT_XS_R[0], f"+{STEP_O}", INK),
                       (SLOT_XS_R[1], f"+{STEP_V}", TWOS)]
        for x, lab, col in arrow_specs:
            ar = Arrow([x, SLOT_Y + 0.46, 0], [x, SLOT_Y + 0.67, 0],
                       buff=0.0, stroke_color=col, stroke_width=2.8,
                       tip_length=0.11, max_tip_length_to_length_ratio=0.55)
            lt = MathTex(lab, font_size=25, color=col).move_to([x, SLOT_Y + 0.86, 0])
            self._reg(ar, lt)
            item = {"arrow": ar, "label": lt, "parts": [ar, lt]}
            (self.arrows_L if x in SLOT_XS_L else self.arrows_R).append(item)

        t_three = self._cue("S12_L2a", ["3"], 0.06)
        self._play_at(max(self._now() + 0.02, t_three - 0.05),
                      FadeOut(self.q_cap),
                      *[FadeIn(self.strips[ch]["box"], scale=0.9) for ch in ("a", "b", "c")],
                      *[FadeIn(self.strips[ch]["lab"]) for ch in ("a", "b", "c")],
                      run_time=0.38)
        t_two1 = self._cue_at("S12_L2a", "2", 0)
        self._play_at(max(self._now() + 0.02, t_two1 - 0.12),
                      *[FadeIn(a["arrow"]) for a in self.arrows_L],
                      *[FadeIn(a["label"]) for a in self.arrows_L],
                      run_time=0.36)

        t_against = self._cue("S12_L2a", ["against"], 0.56)
        self._play_at(max(self._now() + 0.02, t_against - 0.05),
                      FadeIn(self.strips["d"]["box"], scale=0.9),
                      FadeIn(self.strips["d"]["lab"]),
                      run_time=0.32)
        t_two2 = self._cue_at("S12_L2a", "2", 1)
        self._play_at(max(self._now() + 0.02, t_two2 - 0.10),
                      FadeIn(self.arrows_R[0]["arrow"]),
                      FadeIn(self.arrows_R[0]["label"]),
                      run_time=0.30)
        t_four = self._cue("S12_L2a", ["4"], 0.86)
        self._play_at(max(self._now() + 0.02, max(t_four - 0.10, self._now() + 0.05)),
                      FadeIn(self.strips["w"]["box"], scale=0.9),
                      FadeIn(self.strips["w"]["lab"]),
                      FadeIn(self.arrows_R[1]["arrow"]),
                      FadeIn(self.arrows_R[1]["label"]),
                      run_time=0.34)

        # ---- L2b: 6 = 6, holds at every height
        self.six_equals = MathTex(f"{GENERIC_L}", "=", f"{GENERIC_R}",
                                  font_size=44, color=GOLD).move_to([-1.80, 1.42, 0])
        self.six_equals[1].set_color(MUTED)
        self.reg_cap = caption("balances at every height", size=22, color=GREEN)
        self.reg_cap.move_to([-1.80, 0.95, 0])
        self._reg(self.six_equals, self.reg_cap)
        t_eq = SEG["S12_L2b"]["start"]
        self._play_at(max(self._now() + 0.02, t_eq + 0.04),
                      FadeIn(self.six_equals, scale=0.9),
                      run_time=0.34)
        t_all = self._cue("S12_L2b", ["all"], 0.62)
        self._play_at(max(self._now() + 0.02, max(t_all - 0.08, self._now() + 0.05)),
                      FadeIn(self.reg_cap, shift=UP * 0.04),
                      self._bump(self.six_equals, 1.08),
                      *[self._nudge(s["box"], UP, 0.08) for s in self.strips.values()],
                      run_time=0.36)
        self._audit("slots and strips (L1-L2)")
        self._audit_roles("L2")
        self._wait_to(SEG["S12_L3a"]["start"] - 0.05)

    # ------------------------------------------------------------ L3: the five
    def _s_five(self):
        # clear the generic strips/arrows; keep slot frames for the real five
        cleanup = []
        for s in self.strips.values():
            cleanup += s["parts"]
        for a in self.arrows_L + self.arrows_R:
            cleanup += a["parts"]
        cleanup += [self.six_equals, self.reg_cap]
        t0 = SEG["S12_L3a"]["start"]
        self._play_at(max(self._now() + 0.02, t0 - 0.02),
                      *[FadeOut(o) for o in cleanup],
                      run_time=0.30)

        # real five numbers inside the three-left / two-right slots
        lhs = FIVE["lhs_terms"]
        rhs = FIVE["rhs_terms"]
        terms = lhs + rhs
        self.five_slots_txt = []
        for x, val in zip(SLOT_XS, terms):
            col = BLUE if val in lhs else RIGHT_C
            tx = MathTex(str(val), font_size=46, color=col).move_to([x, SLOT_Y, 0])
            self._reg(tx)
            self.five_slots_txt.append(tx)
        self.five_plus = []
        for x in ((SLOT_XS_L[0] + SLOT_XS_L[1]) / 2,
                  (SLOT_XS_L[1] + SLOT_XS_L[2]) / 2,
                  (SLOT_XS_R[0] + SLOT_XS_R[1]) / 2):
            p = MathTex("+", font_size=34, color=MUTED).move_to([x, SLOT_Y, 0])
            self._reg(p)
            self.five_plus.append(p)

        self.five_cap = caption(f"the only five at n = {N}", size=23, color=MUTED)
        self.five_cap.move_to([-1.80, 3.14, 0])
        self._reg(self.five_cap)

        t_48 = self._cue("S12_L3a", ["48"], 0.27)
        self._play_at(max(self._now() + 0.02, t_48 - 0.05),
                      FadeIn(self.five_cap, shift=UP * 0.04),
                      *[FadeIn(tx, scale=0.85) for tx in self.five_slots_txt],
                      *[FadeIn(p) for p in self.five_plus],
                      run_time=0.42)

        # highlight column 5 and its five exponent tokens
        t_five = self._cue("S12_L3a", ["five"], 0.78)
        self._play_at(max(self._now() + 0.02, t_five - 0.05),
                      FadeIn(self.col_glow[5]),
                      self.col_labels[5].animate.set_color(GOLD).scale(1.35),
                      *[self._bump(self.tokens[e], 1.10) for e in FIVE["order"]],
                      *[self.tokens[e].animate.set_opacity(1.0) for e in FIVE["order"]],
                      run_time=0.42)

        # L3b: equation result and the ordered flight 49, 67, 51, 86, 53
        seg = "S12_L3b"
        self.five_result = MathTex(str(FIVE["lhs_sum"]), "=", str(FIVE["rhs_sum"]),
                                   font_size=42, color=GOLD)
        self.five_result[1].set_color(MUTED)
        self.five_result.move_to([-1.80, 1.42, 0])
        self._reg(self.five_result)
        t_eq = self._cue(seg, ["equals"], 0.44)
        self._play_at(max(self._now() + 0.02, t_eq - 0.05),
                      FadeIn(self.five_result, scale=0.9),
                      run_time=0.34)

        t_start = self._cue(seg, [str(FIVE["order"][0])], 0.0)
        stagger = 0.75
        for k, e in enumerate(FIVE["order"]):
            info = FIVE_MEM[e]
            target = ExpBadge(str(e), info["side"], FIVE_BADGE).move_to(
                badge_pos(info["column"], info["level"], FIVE_BADGE))
            when = max(self._now() + 0.02, t_start + 0.05 + k * stagger)
            self.tokens[e].set_opacity(1.0)
            self._play_at(when,
                          Transform(self.tokens[e], target,
                                    path_arc=0.22 if k % 2 == 0 else -0.22),
                          run_time=0.52)
            self.ledger.move(e, f"badge:{info['cell']}")
            self.layer[e] = "exp"
            self.tokens[e].is_badge = True
        self._audit("five placed on column 5")
        self._audit_roles("five")
        self._wait_to(SEG["S12_L4a"]["start"] - 0.05)

    # ------------------------------------------------------------- L4: the six
    def _s_six(self):
        # place the six equation under the five slots; keep the five row
        self.five_result  # fade out the 153 result to declutter
        t0 = SEG["S12_L4a"]["start"]
        self._play_at(max(self._now() + 0.02, t0 - 0.02),
                      FadeOut(self.five_result),
                      FadeOut(self.five_cap),
                      run_time=0.26)

        lhsc = SIX["lhs_terms"]
        p1, p2 = SIX["rhs_pairs"]
        parts = [
            (str(lhsc[0]), BLUE), ("-", MUTED), (str(lhsc[1]), RIGHT_C), ("=", MUTED),
            ("(", MUTED), (str(p1[0]), RIGHT_C), ("-", MUTED), (str(p1[1]), BLUE), (")", MUTED),
            ("+", MUTED),
            ("(", MUTED), (str(p2[0]), RIGHT_C), ("-", MUTED), (str(p2[1]), BLUE), (")", MUTED),
        ]
        self.six_eq = MathTex(*[p[0] for p in parts], font_size=42)
        for i, (_, col) in enumerate(parts):
            self.six_eq[i].set_color(col)
        self.six_eq.move_to([-1.65, 1.30, 0])
        self._reg(self.six_eq)
        self.six_cap = caption(f"the only six at n = {N}", size=23, color=MUTED)
        self.six_cap.move_to([-1.80, 3.14, 0])
        self._reg(self.six_cap)
        t_six = self._cue("S12_L4a", ["six"], 0.05)
        self._play_at(max(self._now() + 0.02, t_six - 0.04),
                      FadeIn(self.six_cap, shift=UP * 0.04),
                      FadeIn(self.six_eq),
                      run_time=0.38)

        # domino boxes on the ladders: V {50, 54}, O {63, 65}, O {59, 61}
        self.dom_boxes = []
        specs = [
            ("V", [50, 54], TWOS, self._cue("S12_L4a", ["four"], 0.40)),
            ("O", [63, 65], GOLD, self._cue_at("S12_L4a", "two", 0, 0.62)),
            ("O", [59, 61], GOLD, self._cue_at("S12_L4a", "two", 1, 0.82)),
        ]
        for name, vals, col, when in specs:
            x = LAD_O_X if name == "O" else LAD_V_X
            ys = [ladder_pos(v)[1] for v in vals]
            box = RoundedRectangle(
                width=0.46, height=(max(ys) - min(ys)) + 0.44, corner_radius=0.10,
                stroke_color=col, stroke_width=2.2,
                fill_color=col, fill_opacity=0.08,
            ).move_to([x, (max(ys) + min(ys)) / 2.0, 0])
            self._reg(box, layer="backdrop")
            self.dom_boxes.append(box)
            self._play_at(max(self._now() + 0.02, when - 0.05),
                          FadeIn(box, scale=0.9),
                          run_time=0.26)

        # highlight column 3 and brighten its six exponent tokens
        t_col3 = self._cue("S12_L4a", ["six"], 0.05)
        self._play_at(max(self._now() + 0.02, t_col3 - 0.05),
                      FadeIn(self.col_glow[3]),
                      self.col_labels[3].animate.set_color(GOLD).scale(1.35),
                      *[self._bump(self.tokens[e], 1.08) for e in SIX["order"]],
                      *[self.tokens[e].animate.set_opacity(1.0) for e in SIX["order"]],
                      run_time=0.42)

        # L4b: ordered flight 50, 54, 65, 63, 61, 59 aligned to the spoken numbers
        seg = "S12_L4b"
        order = SIX["order"]
        times = [
            self._cue(seg, ["54"], 0.0) + 0.10,
            self._cue(seg, ["50"], 0.28),
            self._cue(seg, ["65"], 0.62),
            self._cue(seg, ["63"], 0.78),
            self._cue(seg, ["61"], 0.90),
            self._cue(seg, ["59"], 0.96),
        ]
        for k, e in enumerate(order):
            info = SIX_MEM[e]
            target = ExpBadge(str(e), info["side"], FIVE_BADGE).move_to(
                badge_pos(info["column"], info["level"], FIVE_BADGE))
            when = max(self._now() + 0.02, times[k])
            self.tokens[e].set_opacity(1.0)
            self._play_at(when,
                          Transform(self.tokens[e], target,
                                    path_arc=0.20 if k % 2 == 0 else -0.20),
                          run_time=0.48)
            self.ledger.move(e, f"badge:{info['cell']}")
            self.layer[e] = "exp"
            self.tokens[e].is_badge = True

        self.six_result = MathTex(str(SIX["lhs_value"]), "=", str(SIX["rhs_value"]),
                                  font_size=42, color=GOLD)
        self.six_result[1].set_color(MUTED)
        self.six_result.move_to([-1.65, 0.70, 0])
        self._reg(self.six_result)
        t_last = self._cue(seg, ["59"], 0.96)
        self._play_at(max(self._now() + 0.02, t_last + 0.15),
                      FadeIn(self.six_result, scale=0.9),
                      run_time=0.30)
        self._audit("six placed on column 3")
        self._audit_roles("six")
        self._wait_to(SEG["S12_L5a"]["start"] - 0.05)

    # --------------------------------------------- L5: generic sliding families
    def _s_families(self):
        t0 = SEG["S12_L5a"]["start"]
        # fade the column call-out frames/captions; keep the board and equations
        self._play_at(max(self._now() + 0.02, t0 - 0.02),
                      FadeOut(self.col_glow[5]), FadeOut(self.col_glow[3]),
                      FadeOut(self.six_cap),
                      run_time=0.28)

        self.fam_head = caption("generic families", size=25, color=INK)
        self.fam_head.move_to([0.62, 0.34, 0])
        self.ill_pill = RoundedRectangle(
            width=1.62, height=0.40, corner_radius=0.20,
            stroke_color=PURPLE, stroke_width=1.8,
            fill_color="#2A2131", fill_opacity=0.95,
        ).move_to([2.80, 0.34, 0])
        self.ill_txt = caption("ILLUSTRATION", size=16, color=PURPLE, weight="BOLD")
        self.ill_txt.move_to(self.ill_pill)
        self._reg(self.fam_head, self.ill_pill, self.ill_txt)

        five_labels = ["A", f"A{FAM_STEP:+d}", f"A{2 * FAM_STEP:+d}", r"\dots"]
        six_labels = ["B", "B", "B", "B"]
        self.five_meters = []
        self.six_meters = []
        for x, lab in zip(MET_XS, five_labels):
            mc = MeterCard(lab, GOLD, width=MET_W, height=MET_H).move_to([x, MET_Y5, 0])
            self._reg(mc)
            self.five_meters.append(mc)
        for x, lab in zip(MET_XS, six_labels):
            mc = MeterCard(lab, TWOS, width=MET_W, height=MET_H).move_to([x, MET_Y6, 0])
            self._reg(mc)
            self.six_meters.append(mc)
        self.five_row_lab = caption("five", size=24, color=GOLD, weight="BOLD")
        self.five_row_lab.move_to([-1.50, MET_Y5, 0])
        self.six_row_lab = caption("six", size=24, color=TWOS, weight="BOLD")
        self.six_row_lab.move_to([-1.50, MET_Y6, 0])
        self._reg(self.five_row_lab, self.six_row_lab)

        t_start = max(self._now() + 0.02, t0 + 0.05)
        self._play_at(t_start,
                      FadeIn(self.fam_head, shift=UP * 0.03),
                      FadeIn(self.ill_pill, scale=0.9), FadeIn(self.ill_txt),
                      run_time=0.34)
        t_fives = self._cue("S12_L5a", ["fives"], 0.18)
        self._play_at(max(self._now() + 0.02, t_fives - 0.08),
                      FadeIn(self.five_row_lab),
                      *[FadeIn(mc, scale=0.9) for mc in self.five_meters],
                      run_time=0.38)
        t_sixes = self._cue("S12_L5a", ["sixes"], 0.26)
        self._play_at(max(self._now() + 0.02, t_sixes - 0.08),
                      FadeIn(self.six_row_lab),
                      *[FadeIn(mc, scale=0.9) for mc in self.six_meters],
                      run_time=0.38)

        # "families that slide"
        t_slide = self._cue("S12_L5a", ["slide"], 0.47)
        self._play_at(max(self._now() + 0.02, t_slide - 0.05),
                      *[self._nudge(mc, RIGHT, 0.14) for mc in self.five_meters],
                      *[self._nudge(mc, RIGHT, 0.14) for mc in self.six_meters],
                      run_time=0.46)

        # n = 48 anchor values (computed, not typed)
        A = DATA["family"]["five_torques"][0]
        B = DATA["family"]["six_torque"]
        self.fam_note = caption(f"at n = {N}:  A = {A},  B = {B}",
                                size=20, color=MUTED)
        self.fam_note.move_to([1.28, -2.95, 0])
        self._reg(self.fam_note)
        t_torq = self._cue("S12_L5a", ["torques"], 0.65)
        self._play_at(max(self._now() + 0.02, t_torq - 0.05),
                      FadeIn(self.fam_note, shift=UP * 0.03),
                      *[self._bump(mc, 1.07) for mc in self.five_meters + self.six_meters],
                      run_time=0.36)

        # L5b: sixes all equal; fives step down by 2
        self.all_equal = caption("all equal", size=18, color=TWOS, weight="BOLD")
        self.all_equal.move_to([1.28, -1.60, 0])
        self._reg(self.all_equal)
        t_sixes2 = self._cue("S12_L5b", ["sixes"], 0.07)
        self._play_at(max(self._now() + 0.02, t_sixes2 - 0.05),
                      FadeIn(self.all_equal, shift=UP * 0.03),
                      *[self._bump(mc, 1.09) for mc in self.six_meters],
                      run_time=0.34)

        step = DATA["family"]["five_step"]
        self.step_note = caption(f"{fmt_signed(step)} per step", size=18, color=GOLD,
                                 weight="BOLD")
        self.step_note.move_to([1.28, -1.29, 0])
        self._reg(self.step_note)
        t_torq2 = self._cue("S12_L5b", ["torques"], 0.65)
        self._play_at(max(self._now() + 0.02, t_torq2 - 0.05),
                      FadeIn(self.step_note, shift=UP * 0.03),
                      *[self._bump(mc, 1.09) for mc in self.five_meters],
                      run_time=0.34)
        t_two = self._cue("S12_L5b", ["two"], 0.86)
        self._play_at(max(self._now() + 0.02, t_two - 0.05),
                      self._bump(self.step_note, 1.18),
                      run_time=0.30)
        self._audit("families shown (L5)")
        self._audit_roles("L5")
        self._wait_to(SEG["S12_L6a"]["start"] - 0.05)

    # ---------------------------------------------- L6: choices, zoom out
    def _s_end(self):
        t0 = SEG["S12_L6a"]["start"]
        # clear the L5 illustration; keep board, five slots and six equation
        clearance = [self.fam_head, self.ill_pill, self.ill_txt,
                     self.five_row_lab, self.six_row_lab, self.fam_note,
                     self.all_equal, self.step_note]
        clearance += self.five_meters + self.six_meters
        self._play_at(max(self._now() + 0.02, t0 - 0.02),
                      *[FadeOut(o) for o in clearance],
                      run_time=0.30)

        self.chosen = RoundedRectangle(
            width=2.30, height=0.50, corner_radius=0.25,
            stroke_color=GOLD, stroke_width=2.2,
            fill_color="#2A2118", fill_opacity=0.95,
        ).move_to([1.85, 0.66, 0])
        self.chosen_txt = caption("chosen, not forced", size=21, color=GOLD, weight="BOLD")
        self.chosen_txt.move_to(self.chosen)
        self._reg(self.chosen, self.chosen_txt)
        t_choices = self._cue("S12_L6a", ["choices"], 0.67)
        self._play_at(max(self._now() + 0.02, t_choices - 0.12),
                      FadeIn(self.chosen, scale=0.88),
                      FadeIn(self.chosen_txt),
                      *[self._bump(tx, 1.10) for tx in self.five_slots_txt],
                      self._bump(self.six_eq, 1.04),
                      *[self._bump(self.tokens[e], 1.10)
                        for e in FIVE["order"] + SIX["order"]],
                      run_time=0.42)

        # L6b: zoom out to reveal the unused rungs
        seg = "S12_L6b"
        t_zoom = max(self._now() + 0.05, self._cue(seg, ["back"], 0.09) - 0.05)
        self._wait_to(t_zoom)
        self._play(self.camera.frame.animate.set(height=ZOOM_H).move_to(ZOOM_C),
                   FadeOut(self.chosen), FadeOut(self.chosen_txt),
                   run_time=1.55)

        # highlight the free runs (computed data)
        free_boxes = []
        for name, runs_list in DATA["free_runs"].items():
            x = LAD_O_X if name == "O" else LAD_V_X
            col = INK if name == "O" else TWOS
            for a, b in runs_list:
                ya, yb = ladder_pos(a)[1], ladder_pos(b)[1]
                box = RoundedRectangle(
                    width=0.48, height=(yb - ya) + 0.44, corner_radius=0.10,
                    stroke_color=GOLD, stroke_width=2.4,
                    fill_color=GOLD, fill_opacity=0.07,
                ).move_to([x, (ya + yb) / 2.0, 0])
                self._reg(box, layer="backdrop")
                free_boxes.append(box)

        self.unused_cap = caption("unused rungs", size=27, color=GOLD, weight="BOLD")
        self.unused_cap.move_to([9.00, 4.75, 0])
        self.unused_O = caption(f"O  {fmt_runs(DATA['free_runs']['O'])}",
                                size=22, color=INK).move_to([9.00, 4.25, 0])
        self.unused_V = caption(f"V  {fmt_runs(DATA['free_runs']['V'])}",
                                size=22, color=TWOS).move_to([9.00, 3.88, 0])
        self.room_cap = caption("room for more strips", size=21, color=MUTED)
        self.room_cap.move_to([9.00, 3.45, 0])
        self.board_note1 = caption(f"n = {N} board", size=26, color=MUTED, weight="BOLD")
        self.board_note1.move_to([-7.85, 3.25, 0])
        self.board_note2 = caption(
            f"{len(COL_KEYS)} columns  ·  {len(BASES)} bases  ·  {len(EXPS)} exponents",
            size=19, color=MUTED).move_to([-7.85, 2.80, 0])
        self._reg(self.unused_cap, self.unused_O, self.unused_V,
                  self.room_cap, self.board_note1, self.board_note2)

        t_hi = self._now() + 0.08
        self._play_at(t_hi,
                      *[Create(b) for b in free_boxes],
                      *[self._bump(t, 1.10) for t in self._free_tokens],
                      *[t.animate.set_opacity(1.0) for t in self._free_tokens],
                      run_time=0.42)
        self._play_at(self._now() + 0.05,
                      FadeIn(self.unused_cap, shift=UP * 0.04),
                      FadeIn(self.unused_O), FadeIn(self.unused_V),
                      FadeIn(self.room_cap),
                      FadeIn(self.board_note1, shift=UP * 0.04),
                      FadeIn(self.board_note2),
                      run_time=0.36)
        self._audit("final zoom out (unused rungs)")
        self._audit_roles("final")

        # gentle fade at the very end
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.55))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.50)
        self._wait_to(TOTAL)
