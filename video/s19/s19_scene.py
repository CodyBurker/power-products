#!/usr/bin/env python3
"""S19 preview: "The whole machine" (revised 22-scene script).

Fast replay of S10-S18 on the verified n = 48 board, then the final n = 48
equation assembling from the board:

  1. all 96 number tokens (1..96) start in a sorted grid; "Sort the numbers"
     puts the 48 bases into the 12 odd columns (1, 3, ..., 23) and the 48
     exponents onto the two ladders O and V;
  2. "Cut the ladders into tiles" moves the SAME exponent tokens onto their
     base cells as badges (triples on columns 13..23, five on 5, six on 3,
     coins on 7, 9, 11, crumbs + domino quad in the tray, column 1);
  3. "Fill the columns" shows 96 / 96; "Cancel what we can in groups" dims the
     triples and coins and lists the residuals
     five -11, six +164, domino quad -34, crumbs +26;
  4. the global TorqueMeter runs 145 -> 28 -> 4 -> 0:
       "A hundred and forty-five left."   R0 = 145
       "Switch one triple."               column 23 re-orders (82/35 swap levels)
       "Twenty-eight."                    R1 = 28
       "Flip another."                    triple 0 flips sides: 28 - 24 = 4
       "Give back six after spending ten." coins 69-75 -> -10, 77-83 -> +6
       "Zero."                            4 - 10 + 6 = 0
  5. "And here is the result:" the 48 tokens + 48 badges physically fly from
     the board into the 24 + 24 power equation (sorted by base, 3 rows per
     side); caption "2023 digits each"; 4 s pause;
  6. "Every move followed a rule." caption "no search: every side is given by
     a rule".

Every integer comes from data/s19_data.json (derived exactly from the verified
Lean literal file research/beautiful/explainer/data_n48.json).  Every number
1..96 is one physical token tracked by the shared video/tile_invariants.py
TileLedger: no duplicate tile or badge is ever FadeIn'd; roles change only by
moving the same token.  Paint order is explicit via z_index on every frame.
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
    PURPLE, SILVER, SLATE, TWOS, BROWN, NumberTile, ExpBadge, TorqueMeter,
    check_path, caption, side_label,
)
from tile_invariants import TileConservationError, TileLedger  # noqa: E402

TIMING_PATH = Path(os.environ.get("S19_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s19/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s19_data.json"
DATA = json.loads(DATA_PATH.read_text())
N = int(DATA["n"])
N_NUMBERS = int(DATA["N"])
if (N, N_NUMBERS) != (48, 96):
    raise SystemExit("S19 expects the n = 48 / N = 96 verified board")
BASES = sorted(int(x) for x in DATA["bases"])
EXPS = sorted(int(x) for x in DATA["exponents"])
if len(BASES) != 48 or len(EXPS) != 48 or sorted(BASES + EXPS) != list(range(1, 97)):
    raise SystemExit("S19 board is not a partition of 1..96 into 48 bases + 48 exponents")
COL_DATA = {int(c["k"]): c for c in DATA["columns"]}
COL_KEYS = sorted(COL_DATA)
if COL_KEYS != [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23]:
    raise SystemExit(f"unexpected columns: {COL_KEYS}")
GROUPS = {int(g["index"]): g for g in DATA["groups"]}
if sorted(GROUPS) != list(range(13)):
    raise SystemExit("expected 13 tile groups")
INITIAL = DATA["initial"]
AFTER_SWITCH = DATA["after_switch"]
AFTER_NOTE = DATA["after_note"]
FINAL = DATA["final"]
EXP_TO_BASE = DATA["exp_to_base"]
RULE = DATA["rule"]
RESID = DATA["residuals"]
COIN_STEPS = DATA["coin_steps"]
LADDER_O = [int(x) for x in DATA["ladder_O"]]
LADDER_V = [int(x) for x in DATA["ladder_V"]]
EQ_LHS = sorted((int(b), int(e)) for b, e in DATA["equation"]["lhs"])
EQ_RHS = sorted((int(b), int(e)) for b, e in DATA["equation"]["rhs"])
DIGITS = int(DATA["product_digits"])
if len(EQ_LHS) != 24 or len(EQ_RHS) != 24:
    raise SystemExit("S19 equation is not 24 powers per side")
if sorted([b for b, _ in EQ_LHS + EQ_RHS] + [e for _, e in EQ_LHS + EQ_RHS]) != list(range(1, 97)):
    raise SystemExit("S19 equation is not a permutation of 1..96")
if DIGITS != 2023:
    raise SystemExit(f"unexpected product digit count: {DIGITS}")
if RULE["R0"] != 145 or RULE["R1"] != 28 or RULE["after_notes"] != 4 or RULE["final"] != 0:
    raise SystemExit(f"unexpected running torques: {RULE}")

BASE_POS = {}
for k in COL_KEYS:
    for c in COL_DATA[k]["cells"]:
        BASE_POS[int(c["base"])] = (k, int(c["level"]))

# ---- geometry ---------------------------------------------------------------
TILE = 0.62
BADGE_S = 0.36
BADGE_DX, BADGE_DY = 0.25, 0.20
PITCH = 0.86
X0 = -6.65
COL_X = {k: X0 + i * PITCH for i, k in enumerate(COL_KEYS)}
Y0 = -2.35
DY = 0.78
LEVEL_Y = [Y0 + j * DY for j in range(7)]
LABEL_Y = -2.80

# Sorted initial grid: one column per odd base column (12 x 8), numbers 1..2n
# row-major (left to right, top to bottom).
GRID_SIZE = 0.52
GPX, GPY = 0.72, 0.62
GRID_COLS = len(COL_KEYS)
GRID_ROWS = N_NUMBERS // GRID_COLS
if GRID_COLS * GRID_ROWS != N_NUMBERS:
    raise SystemExit("initial grid does not tile the 1..2n board")
GRID_C = (-1.95, 0.25)

# Ladder rack (right lower panel) while the exponents are sorted.
RACK_SIZE = 0.32
RPX, RPY = 0.37, 0.36
RACK_CX = 5.18
RACK_O_Y = -0.48
RACK_V_Y = -2.26

METER_C = (5.18, 1.55)
METER_W, METER_H = 3.45, 2.72

# Final equation (3 rows of 8 powers per side, sorted by base).
EQ_BASE = 0.46
EQ_EXP = 0.30
EQ_DX, EQ_DY = 0.30, 0.16
EQ_PITCH = 0.78
EQ_ROWS = [1.50, 0.50, -0.50]
EQ_FIRST = 0.88
POWERS_PER_ROW = 8

GROUP_COLORS = {
    "triple": GREEN,
    "five": PURPLE,
    "six": GOLD,
    "coin": SILVER,
    "domino_quad": SLATE,
    "crumbs": BROWN,
}
GROUP_LABELS = {
    "triple": "triples",
    "five": "five",
    "six": "six",
    "coin": "coins",
    "domino_quad": "domino quad",
    "crumbs": "crumbs",
}

# Explicit paint order (applied on every frame, never relying on creation order).
Z_GLOW = -3.8
Z_BACK = -3.0
Z_FRAME = -2.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.4


def grid_pos(m: int):
    i = m - 1
    r, c = divmod(i, GRID_COLS)
    return np.array([GRID_C[0] + (c - (GRID_COLS - 1) / 2) * GPX,
                     GRID_C[1] + ((GRID_ROWS - 1) / 2 - r) * GPY, 0.0])


def rack_pos(m: int):
    if m in LADDER_O:
        i = LADDER_O.index(m)
        r, c = divmod(i, 9)
        return np.array([RACK_CX + (c - 4) * RPX, RACK_O_Y - r * RPY, 0.0])
    i = LADDER_V.index(m)
    r, c = divmod(i, 6)
    return np.array([RACK_CX + (c - 2.5) * RPX, RACK_V_Y - r * RPY, 0.0])


def col_pos(k: int, level: int):
    return np.array([COL_X[k], LEVEL_Y[level], 0.0])


def badge_pos(k: int, level: int):
    return col_pos(k, level) + np.array([BADGE_DX, BADGE_DY, 0.0])


def eq_positions():
    """Return {(base, exp): (base_pos, exp_pos)} for the final equation."""
    out = {}
    for side, pairs in (("L", EQ_LHS), ("R", EQ_RHS)):
        sign = -1.0 if side == "L" else 1.0
        for idx, (b, e) in enumerate(pairs):
            row, col = divmod(idx, POWERS_PER_ROW)
            bc = np.array([sign * (EQ_FIRST + col * EQ_PITCH), EQ_ROWS[row], 0.0])
            ec = bc + np.array([EQ_DX, EQ_DY, 0.0])
            out[(b, e)] = (bc, ec)
    return out


EQ_POS = eq_positions()
EQ_BASE_POS = {b: EQ_POS[(b, e)][0] for (b, e) in EQ_POS}
EQ_EXP_POS = {e: EQ_POS[(b, e)][1] for (b, e) in EQ_POS}


def signed_str(v: int) -> str:
    return f"+{v}" if v > 0 else str(v)


def fit_width(mob, maxw: float):
    if mob.width > maxw:
        mob.scale(maxw / mob.width)
    return mob


class S19Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.meter_steps = []
        self.role = {}
        self.layer = {}
        self.tokens = {}
        self._zreg = []
        self._frame_objs = {}
        self._halo_objs = {}
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._build_board()
        self._s_replay()
        self._s_equation()

        if abs(self.clock - TOTAL) > 0.15:
            print(f"[S19] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S19] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s")
        self._write_audit()
        print(f"[S19] tile conservation checks passed: {len(self.audit_log)}")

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
            print(f"[S19] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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
        z = {"annot": Z_ANNOT, "backdrop": Z_BACK, "glow": Z_GLOW,
             "frame": Z_FRAME}.get(layer, Z_ANNOT)
        self._zreg.append((obj, z))
        obj.set_z_index(z, family=True)
        return obj

    def _enforce_paint_order(self):
        for obj, z in self._zreg:
            obj.set_z_index(z, family=True)
        for num, tok in self.tokens.items():
            z = Z_EXP if self.role.get(num) == "exp" else Z_BASE
            tok.set_z_index(z, family=True)

    # ------------------------------------------------------------------ audit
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
        exp = list(range(1, N_NUMBERS + 1))
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        by_kind = Counter(loc.split(":")[0] for loc in locations.values())
        summary = ", ".join(f"{k}={v}" for k, v in sorted(by_kind.items()))
        self.audit_log.append({"tag": tag, "count": N_NUMBERS, "ok": True})
        print(f"[S19] tile OK ({tag}): {N_NUMBERS} unique tokens | {summary}")

    def _audit_roles(self, tag: str):
        b = sorted(n for n, r in self.role.items() if r == "base")
        e = sorted(n for n, r in self.role.items() if r == "exp")
        if b != BASES or e != EXPS:
            raise AssertionError(f"role mismatch at {tag}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S19",
            "n": N,
            "N": N_NUMBERS,
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": BASES,
                "exp": EXPS,
            },
            "meter_steps": self.meter_steps,
            "product_digits": DIGITS,
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("19  ·  THE WHOLE MACHINE", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.n_badge = MathTex("n", "=", str(N), font_size=44)
        self.n_badge[0].set_color(BLUE)
        self.n_badge[1].set_color(MUTED)
        self.n_badge[2].set_color(GOLD)
        self.n_badge.move_to([5.72, 3.62, 0])
        self._reg(self.n_badge)
        self.add(self.chapter, self.n_badge)

    # -------------------------------------------------------- initial state
    def _build_board(self):
        self.meter = TorqueMeter(METER_C, width=METER_W, height=METER_H)
        self._reg(self.meter, "annot")
        self.add(self.meter)

        self.ledger = TileLedger(range(1, N_NUMBERS + 1), initial="board")
        for m in range(1, N_NUMBERS + 1):
            t = NumberTile(m, size=GRID_SIZE, state="neutral").move_to(grid_pos(m))
            t.token_num = int(m)
            t.is_badge = False
            self.tokens[m] = t
            self.role[m] = "base" if m in set(BASES) else "exp"
            self.layer[m] = self.role[m]
            self.add(t)
        self._enforce_paint_order()
        self._audit(f"open: {N_NUMBERS} tokens in sorted grid")
        self._audit_roles("open")

        # Column labels under the board columns (hidden while grid is on screen).
        self.col_labels = []
        for k in COL_KEYS:
            lab = MathTex(str(k), font_size=24, color=MUTED).move_to(
                [COL_X[k], LABEL_Y, 0])
            self._reg(lab, "annot")
            self.col_labels.append(lab)

        # Rack labels (shown only while sorting/cutting the ladders).
        self.rack_labels = VGroup(
            caption("odd ladder O", size=21, color=INK, weight="BOLD").move_to(
                [RACK_CX, -0.08, 0]),
            caption("even ladder V", size=21, color=TWOS, weight="BOLD").move_to(
                [RACK_CX, -1.94, 0]),
        )
        self._reg(self.rack_labels, "annot")

        # Tile frames (behind tokens) and glows (behind frames), one per group.
        self.frames = {}
        self.halos = {}
        for gi, g in GROUPS.items():
            k = int(g["column"])
            levels = [int(x) for x in g["levels"]]
            y_lo = LEVEL_Y[min(levels)]
            y_hi = LEVEL_Y[max(levels)]
            color = GROUP_COLORS[g["kind"]]
            framec = np.array([COL_X[k], (y_lo + y_hi) / 2 + 0.035, 0.0])
            fh = (y_hi - y_lo) + 0.73
            frame = RoundedRectangle(
                width=0.84, height=fh, corner_radius=0.12,
                stroke_color=color, stroke_width=2.4,
                fill_color=color, fill_opacity=0.07,
            ).move_to(framec)
            halo = RoundedRectangle(
                width=0.98, height=fh + 0.14, corner_radius=0.16,
                stroke_width=0.0, fill_color=color, fill_opacity=0.0,
            ).move_to(framec)
            self._reg(frame, "frame")
            self._reg(halo, "glow")
            self.frames[gi] = frame
            self.halos[gi] = halo

        # Equation decorations (created now, added only when the equation starts).
        self.eq_sign = MathTex("=", font_size=84, color=INK).move_to([0, 0.50, 0])
        self.left_label = side_label("LEFT", BLUE).move_to([-3.50, 2.50, 0])
        self.right_label = side_label("RIGHT", RIGHT_C).move_to([3.50, 2.50, 0])
        for o in (self.eq_sign, self.left_label, self.right_label):
            self._reg(o, "annot")

        self.dots = []
        for side, pairs in (("L", EQ_LHS), ("R", EQ_RHS)):
            sign = -1.0 if side == "L" else 1.0
            for row in range(3):
                for col in range(POWERS_PER_ROW - 1):
                    c0 = sign * (EQ_FIRST + col * EQ_PITCH)
                    c1 = sign * (EQ_FIRST + (col + 1) * EQ_PITCH)
                    x = (c0 + 0.45 + c1 - 0.23) / 2.0
                    d = Dot([x, EQ_ROWS[row], 0.0], radius=0.038, color=INK)
                    self._reg(d, "annot")
                    self.dots.append(d)

    # ---------------------------------------------------------------- replay
    def _s_replay(self):
        t = {sid: float(SEG[sid]["start"]) for sid in (
            "S19_L1a", "S19_L1b", "S19_L1c", "S19_L1d", "S19_L1e",
            "S19_L1f", "S19_L1g", "S19_L1h", "S19_L1i", "S19_L1j",
            "S19_L1k", "S19_L1l", "S19_L2a")}

        # L1a: "Let's put it all together." -- the sorted 96-token grid pulses.
        self._play_at(max(0.08, t["S19_L1a"] - 0.02),
                      *[self._bump(tok, 1.10) for tok in self.tokens.values()],
                      run_time=0.62)

        # L1b: "Sort the numbers." -- bases into columns, exponents onto ladders.
        self.rack_labels.set_opacity(0.0)
        sort_anims = []
        for m in range(1, N_NUMBERS + 1):
            if m in set(BASES):
                k, lvl = BASE_POS[m]
                target = NumberTile(m, size=TILE, state="base").move_to(
                    col_pos(k, lvl))
            else:
                target = NumberTile(m, size=RACK_SIZE, state="exponent").move_to(
                    rack_pos(m))
            sort_anims.append(Transform(
                self.tokens[m], target, path_arc=0.10 if m % 2 else -0.10))
        self._play_at(max(self._now() + 0.01, t["S19_L1b"] + 0.02),
                      *sort_anims,
                      self.rack_labels.animate.set_opacity(1.0),
                      run_time=0.95)
        for e in EXPS:
            self.ledger.move(e, "ladder:O" if e in LADDER_O else "ladder:V")
        self._audit(f"sort: {len(BASES)} bases in columns, {len(EXPS)} exponents on ladders")
        self._audit_roles("sorted")

        # L1c: "Cut the ladders into tiles." -- exponents fly to their badge
        # cells; the tile frames appear around each group.
        cut_anims = []
        for i, e in enumerate(EXPS):
            st = INITIAL[str(e)]
            k = int(st["column"])
            lvl = int(st["level"])
            target = ExpBadge(str(e), st["side"], BADGE_S).move_to(
                badge_pos(k, lvl))
            cut_anims.append(Transform(
                self.tokens[e], target, path_arc=0.16 if i % 2 else -0.16))
        self._play_at(max(self._now() + 0.01, t["S19_L1c"] + 0.02),
                      *cut_anims,
                      *[FadeIn(f, scale=0.96) for f in self.frames.values()],
                      run_time=0.85)
        for e in EXPS:
            st = INITIAL[str(e)]
            cell = int(st["column"]) * (2 ** int(st["level"]))
            self.ledger.move(e, f"badge:{cell}")
        self._audit("cut ladders into tiles")
        self._audit_roles("cut")

        self._play_at(max(self._now() + 0.01, t["S19_L1c"] + 1.08),
                      FadeOut(self.rack_labels), run_time=0.35)

        # L1d: "Fill the columns." -- N / N counter.
        self.placed_num = MathTex(str(N_NUMBERS), "/", str(N_NUMBERS), font_size=52)
        self.placed_num[0].set_color(GREEN)
        self.placed_num[1].set_color(MUTED)
        self.placed_num[2].set_color(GREEN)
        self.placed_num.move_to([METER_C[0], -1.35, 0])
        self.placed_cap = caption("every number used once", size=24, color=MUTED)
        fit_width(self.placed_cap, 3.15)
        self.placed_cap.move_to([METER_C[0], -2.05, 0])
        self._reg(self.placed_num, "annot")
        self._reg(self.placed_cap, "annot")
        base_tokens = [self.tokens[m] for m in BASES]
        self._play_at(max(self._now() + 0.01, t["S19_L1d"] + 0.02),
                      *[self._bump(tok, 1.05) for tok in base_tokens],
                      FadeIn(self.placed_num, scale=0.9),
                      FadeIn(self.placed_cap, shift=UP * 0.03),
                      run_time=0.55)
        self._audit(f"fill columns {N_NUMBERS}/{N_NUMBERS}")

        # L1e: "Cancel what we can in groups."
        cancel_groups = [gi for gi, g in GROUPS.items() if g["kind"] in ("triple", "coin")]
        cancelled_cols = {int(GROUPS[gi]["column"]) for gi in cancel_groups}
        cancel_bases = []
        cancel_exps = []
        for k in sorted(cancelled_cols):
            for c in COL_DATA[k]["cells"]:
                cancel_bases.append(int(c["base"]))
                cancel_exps.append(int(c["exp"]))
        cancel_tokens = [self.tokens[m] for m in cancel_bases + cancel_exps]
        self._play_at(max(self._now() + 0.01, t["S19_L1e"] + 0.02),
                      FadeOut(self.placed_num), FadeOut(self.placed_cap),
                      *[tok.animate.set_opacity(0.30) for tok in cancel_tokens],
                      *[self.frames[gi].animate.set_stroke(opacity=0.32)
                        for gi in cancel_groups],
                      run_time=0.38)

        # Residual rows in the right panel (one by one).
        self.resid_rows = {}
        resid_spec = [
            ("five", "five", RESID["five"]),
            ("six", "six", RESID["six"]),
            ("domino_quad", "domino quad", RESID["domino_quad"]),
            ("crumbs", "crumbs", RESID["crumbs"]),
        ]
        row_y = [-0.50, -0.88, -1.26, -1.64]
        for i, (key, label_txt, val) in enumerate(resid_spec):
            gi = next(gi for gi, g in GROUPS.items() if g["kind"] == key)
            color = GROUP_COLORS[key]
            swatch = RoundedRectangle(
                width=0.20, height=0.20, corner_radius=0.05,
                stroke_color=color, stroke_width=1.8,
                fill_color=color, fill_opacity=0.35,
            ).move_to([METER_C[0] - 1.48, row_y[i], 0])
            lab = caption(label_txt, size=26, color=color, weight="BOLD")
            fit_width(lab, 1.85)
            lab.move_to([METER_C[0] - 1.28, row_y[i], 0], aligned_edge=LEFT)
            val_tex = MathTex(signed_str(int(val)), font_size=32, color=INK)
            val_tex.move_to([METER_C[0] + 1.42, row_y[i], 0], aligned_edge=RIGHT)
            grp = VGroup(swatch, lab, val_tex)
            for o in grp:
                self._reg(o, "annot")
            self._reg(grp, "annot")
            self.resid_rows[key] = grp
        row_start = max(self._now() + 0.02, t["S19_L1e"] + 0.48)
        for i, spec in enumerate(resid_spec):
            key = spec[0]
            gi = next(gi for gi, g in GROUPS.items() if g["kind"] == key)
            when = max(self._now() + 0.01, row_start + i * 0.26)
            self._play_at(when,
                          FadeIn(self.resid_rows[key], shift=LEFT * 0.06),
                          self.halos[gi].animate.set_fill(
                              GROUP_COLORS[key], opacity=0.20),
                          run_time=0.24)
        self._audit(
            "residuals listed ("
            f"{signed_str(int(RESID['five']))}, {signed_str(int(RESID['six']))}, "
            f"{signed_str(int(RESID['domino_quad']))}, "
            f"{signed_str(int(RESID['crumbs']))})"
        )

        # L1f: "A hundred and forty-five left." -- meter 0 -> 145.
        self.r0_line = MathTex(f"R_0 = {RULE['R0']}", font_size=44, color=GOLD)
        self.r0_line.move_to([METER_C[0], -2.28, 0])
        self._reg(self.r0_line, "annot")
        self.meter_steps.append({"tag": "R0", "value": RULE["R0"]})
        resid_bumps = []
        for key in ("five", "six", "domino_quad", "crumbs"):
            gi = next(gi for gi, g in GROUPS.items() if g["kind"] == key)
            resid_bumps.append(self._bump(self.frames[gi], 1.025))
        self._play_at(max(self._now() + 0.01, t["S19_L1f"] + 0.02),
                      self.meter.animate_to(RULE["R0"]),
                      FadeIn(self.r0_line, shift=UP * 0.04),
                      *resid_bumps,
                      run_time=0.92)
        self._play_at(self._cue("S19_L1f", ["left"], 0.50),
                      self._bump(self.meter.readout, 1.12),
                      self._bump(self.r0_line, 1.06),
                      run_time=0.42)
        self._audit(f"R0 = {RULE['R0']}")

        # L1g: "Switch one triple." -- column 23 re-orders; meter 145 -> 28.
        g5 = next(gi for gi, g in GROUPS.items() if g["index"] == int(RULE["switch_triple"]))
        col23 = int(GROUPS[g5]["column"])
        col23_bases = [int(c["base"]) for c in COL_DATA[col23]["cells"]]
        col23_exps = [int(c["exp"]) for c in COL_DATA[col23]["cells"]]
        self._play_at(max(self._now() + 0.01, t["S19_L1g"] + 0.02),
                      *[FadeOut(self.resid_rows[k]) for k in self.resid_rows],
                      FadeOut(self.r0_line),
                      *[self.tokens[m].animate.set_opacity(1.0)
                        for m in col23_bases + col23_exps],
                      self.frames[g5].animate.set_stroke(opacity=1.0),
                      self.halos[g5].animate.set_fill(GOLD, opacity=0.22),
                      run_time=0.30)
        switch_anims = []
        for e in col23_exps:
            st = AFTER_SWITCH[str(e)]
            tgt = ExpBadge(str(e), st["side"], BADGE_S).move_to(
                badge_pos(col23, int(st["level"])))
            switch_anims.append(Transform(self.tokens[e], tgt, path_arc=0.28))
        self.eq_switch = fit_width(
            MathTex(
                f"{RULE['R0']} + {abs(int(RULE['switch_before']))} - "
                f"{abs(int(RULE['switch_after']))} = {RULE['R1']}",
                font_size=30, color=INK,
            ).move_to([METER_C[0], -1.35, 0]),
            3.05,
        )
        self._reg(self.eq_switch, "annot")
        self.meter_steps.append({"tag": "R1", "value": RULE["R1"]})
        self._play_at(max(self._now() + 0.01, t["S19_L1g"] + 0.36),
                      *switch_anims,
                      self.meter.animate_to(RULE["R1"]),
                      FadeIn(self.eq_switch, shift=UP * 0.04),
                      self._bump(self.frames[g5], 1.03),
                      run_time=0.80)
        for e in col23_exps:
            st = AFTER_SWITCH[str(e)]
            cell = col23 * (2 ** int(st["level"]))
            self.ledger.move(e, f"badge:{cell}")
        self._audit(f"switch triple on column {col23} -> R1 = {RULE['R1']}")

        # L1h: "Twenty-eight." -- R1 = 28 holds.
        self.r1_line = MathTex(f"R_1 = {RULE['R1']}", font_size=40, color=GOLD)
        self.r1_line.move_to([METER_C[0], -2.10, 0])
        self._reg(self.r1_line, "annot")
        self._play_at(max(self._now() + 0.01, t["S19_L1h"] + 0.02),
                      FadeIn(self.r1_line, shift=UP * 0.03),
                      self._bump(self.meter.readout, 1.14),
                      self._bump(self.eq_switch, 1.05),
                      run_time=0.45)

        # L1i: "Flip another." -- triple 0 flips sides; meter 28 -> 4.
        g0 = next(gi for gi, g in GROUPS.items() if g["index"] == int(RULE["note_triple"]))
        col13 = int(GROUPS[g0]["column"])
        col13_bases = [int(c["base"]) for c in COL_DATA[col13]["cells"]]
        col13_exps = [int(c["exp"]) for c in COL_DATA[col13]["cells"]]
        self._play_at(max(self._now() + 0.01, t["S19_L1i"] + 0.02),
                      FadeOut(self.eq_switch), FadeOut(self.r1_line),
                      *[self.tokens[m].animate.set_opacity(1.0)
                        for m in col13_bases + col13_exps],
                      self.frames[g0].animate.set_stroke(opacity=1.0),
                      self.halos[g0].animate.set_fill(GREEN, opacity=0.22),
                      run_time=0.30)
        flip_anims = []
        for e in col13_exps:
            st = AFTER_NOTE[str(e)]
            tgt = ExpBadge(str(e), st["side"], BADGE_S).move_to(
                badge_pos(col13, int(st["level"])))
            flip_anims.append(Transform(self.tokens[e], tgt))
        self.eq_note = fit_width(
            MathTex(
                f"{RULE['R1']} - {2 * abs(int(RULE['note_before']))} = "
                f"{RULE['after_notes']}",
                font_size=34, color=INK,
            ).move_to([METER_C[0], -1.35, 0]),
            3.05,
        )
        self._reg(self.eq_note, "annot")
        self.meter_steps.append({"tag": "after_notes", "value": RULE["after_notes"]})
        self._play_at(max(self._now() + 0.01, t["S19_L1i"] + 0.34),
                      *flip_anims,
                      self.meter.animate_to(RULE["after_notes"]),
                      FadeIn(self.eq_note, shift=UP * 0.04),
                      run_time=0.62)
        self._audit(f"note flips triple {RULE['note_triple']} -> {RULE['after_notes']}")

        # L1j: "Four."
        self._play_at(max(self._now() + 0.01, t["S19_L1j"] + 0.02),
                      self._bump(self.meter.readout, 1.14),
                      self._bump(self.eq_note, 1.06),
                      run_time=0.45)

        # L1k: "Give back six after spending ten." -- coins 69-75 -> -10,
        # 77-83 -> +6; meter 4 -> -6 -> 0.
        coin_gis = [gi for gi, g in GROUPS.items() if g["kind"] == "coin"]
        coin_cols = {int(GROUPS[gi]["column"]) for gi in coin_gis
                     if int(GROUPS[gi]["index"]) in (9, 10)}
        coin_bases = [int(c["base"]) for k in coin_cols for c in COL_DATA[k]["cells"]]
        coin_exps = [int(c["exp"]) for k in coin_cols for c in COL_DATA[k]["cells"]]
        self._play_at(max(self._now() + 0.01, t["S19_L1k"] + 0.02),
                      FadeOut(self.eq_note),
                      *[self.tokens[m].animate.set_opacity(1.0)
                        for m in coin_bases + coin_exps],
                      *[self.frames[gi].animate.set_stroke(opacity=1.0)
                        for gi in coin_gis
                        if int(GROUPS[gi]["index"]) in (9, 10)],
                      *[self.halos[gi].animate.set_fill(SILVER, opacity=0.22)
                        for gi in coin_gis
                        if int(GROUPS[gi]["index"]) in (9, 10)],
                      run_time=0.38)
        step_by_idx = {int(s["index"]): s for s in COIN_STEPS}
        c9, c10 = step_by_idx[9], step_by_idx[10]
        self.eq_change = fit_width(
            MathTex(
                f"{RULE['after_notes']} - {abs(int(c9['after']))} + "
                f"{int(c10['after'])} = {RULE['final']}",
                font_size=34, color=INK,
            ).move_to([METER_C[0], -1.35, 0]),
            3.05,
        )
        self._reg(self.eq_change, "annot")
        g9 = next(gi for gi, g in GROUPS.items() if g["index"] == 9)
        g10 = next(gi for gi, g in GROUPS.items() if g["index"] == 10)
        self._play_at(max(self._now() + 0.01, t["S19_L1k"] + 0.40),
                      FadeIn(self.eq_change, shift=UP * 0.04),
                      run_time=0.22)
        # coin 9: spend ten
        k9 = int(GROUPS[g9]["column"])
        anim9 = []
        for c in COL_DATA[k9]["cells"]:
            e = int(c["exp"])
            st = FINAL[str(e)]
            tgt = ExpBadge(str(e), st["side"], BADGE_S).move_to(
                badge_pos(k9, int(st["level"])))
            anim9.append(Transform(self.tokens[e], tgt, path_arc=-0.22))
        self.meter_steps.append(
            {"tag": "after coin 69-75", "value": RULE["after_notes"] + int(c9["after"])})
        self._play_at(max(self._now() + 0.01, t["S19_L1k"] + 0.50),
                      *anim9,
                      self.meter.animate_to(RULE["after_notes"] + int(c9["after"])),
                      self._bump(self.frames[g9], 1.025),
                      run_time=0.50)
        for c in COL_DATA[k9]["cells"]:
            e = int(c["exp"])
            st = FINAL[str(e)]
            self.ledger.move(e, f"badge:{k9 * (2 ** int(st['level']))}")
        # coin 10: give back six
        k10 = int(GROUPS[g10]["column"])
        anim10 = []
        for c in COL_DATA[k10]["cells"]:
            e = int(c["exp"])
            st = FINAL[str(e)]
            tgt = ExpBadge(str(e), st["side"], BADGE_S).move_to(
                badge_pos(k10, int(st["level"])))
            anim10.append(Transform(self.tokens[e], tgt, path_arc=0.22))
        self.meter_steps.append({"tag": "final", "value": RULE["final"]})
        self._play_at(max(self._now() + 0.01, t["S19_L1k"] + 1.32),
                      *anim10,
                      self.meter.animate_to(RULE["final"]),
                      self._bump(self.frames[g10], 1.025),
                      run_time=0.50)
        for c in COL_DATA[k10]["cells"]:
            e = int(c["exp"])
            st = FINAL[str(e)]
            self.ledger.move(e, f"badge:{k10 * (2 ** int(st['level']))}")
        self._audit(f"change coins -> {RULE['final']}")

        # L1l: "Zero." -- balanced.
        self.balanced = caption("balanced  ✓", size=28, color=GREEN, weight="BOLD")
        self.balanced.move_to([METER_C[0], -2.10, 0])
        self._reg(self.balanced, "annot")
        self._play_at(max(self._now() + 0.01, t["S19_L1l"] + 0.02),
                      FadeIn(self.balanced, scale=0.92),
                      *[tok.animate.set_opacity(1.0) for tok in cancel_tokens],
                      *[self.frames[gi].animate.set_stroke(opacity=1.0)
                        for gi in cancel_groups],
                      self._bump(self.meter.readout, 1.14),
                      self._bump(self.eq_change, 1.05),
                      run_time=0.45)
        # Verify the final visible state equals the verified columns exactly.
        for e in EXPS:
            st = FINAL[str(e)]
            assert self.ledger.location_of(e) == f"badge:{int(st['base'])}"
        self._audit(f"final sides match verified n={N} columns")
        self._audit_roles("final")

    # ------------------------------------------------------------- equation
    def _s_equation(self):
        t2a = float(SEG["S19_L2a"]["start"])
        protected = set()
        for tok in self.tokens.values():
            protected.add(id(tok))
        protected.add(id(self.chapter))
        protected.add(id(self.n_badge))
        eq_ids = {id(self.eq_sign), id(self.left_label), id(self.right_label)}
        to_fade = [m for m in self.mobjects
                   if id(m) not in protected and id(m) not in eq_ids]
        self._play_at(max(self._now() + 0.01, t2a + 0.02),
                      *[FadeOut(m) for m in to_fade],
                      FadeIn(self.eq_sign, scale=1.1),
                      FadeIn(self.left_label, shift=DOWN * 0.06),
                      FadeIn(self.right_label, shift=DOWN * 0.06),
                      run_time=0.52)

        # L2b: the 48 base tokens + 48 exponent tokens fly into 24 + 24 powers,
        # row by row (left then right), sorted by base.
        t2b = float(SEG["S19_L2b"]["start"])
        waves = []
        for row in range(3):
            for side_idx, pairs in enumerate((EQ_LHS, EQ_RHS)):
                wave = []
                for col in range(POWERS_PER_ROW):
                    b, e = pairs[row * POWERS_PER_ROW + col]
                    bc, ec = EQ_POS[(b, e)]
                    bt = NumberTile(b, size=EQ_BASE, state="base").move_to(bc)
                    et = NumberTile(e, size=EQ_EXP, state="exponent").move_to(ec)
                    wave.append(Transform(
                        self.tokens[b], bt,
                        path_arc=0.12 if (row + col) % 2 == 0 else -0.12))
                    wave.append(Transform(
                        self.tokens[e], et,
                        path_arc=-0.10 if (row + col) % 2 == 0 else 0.10))
                waves.append(wave)
        when = t2b + 0.05
        for wave in waves:
            self._play_at(max(self._now() + 0.01, when),
                          *wave, run_time=0.50)
            when += 0.52
        self._audit(f"equation assembled from all {N_NUMBERS} tokens")
        self._audit_roles("equation")

        # L2c: multiplication dots, "2023 digits each", equals glow; 4 s pause.
        t2c = float(SEG["S19_L2c"]["start"])
        self._play_at(max(self._now() + 0.01, t2c + 0.04),
                      *[FadeIn(d, scale=0.6) for d in self.dots],
                      run_time=0.32)
        self.digits_cap = caption(f"{DIGITS} digits each", size=36,
                                  color=GOLD, weight="BOLD")
        self.digits_cap.move_to([0, -1.42, 0])
        self._reg(self.digits_cap, "annot")
        t_over = self._cue("S19_L2c", ["over", "two"], 0.25)
        self._play_at(max(self._now() + 0.01, min(t_over, t2c + 1.25)),
                      FadeIn(self.digits_cap, shift=UP * 0.05),
                      run_time=0.45)
        t_eq = self._cue("S19_L2c", ["equal"], 0.83)
        self._play_at(max(self._now() + 0.01, t_eq - 0.05),
                      self.eq_sign.animate(rate_func=there_and_back).scale(1.16),
                      self._bump(self.digits_cap, 1.06),
                      run_time=0.55)

        # L3: caption "no search: every side is given by a rule".
        t3a = float(SEG["S19_L3a"]["start"])
        self.no_search = caption("no search: every side is given by a rule",
                                 size=34, color=GOLD, weight="BOLD")
        self.no_search.move_to([0, -2.16, 0])
        self._reg(self.no_search, "annot")
        self._play_at(max(self._now() + 0.01, t3a + 0.04),
                      FadeIn(self.no_search, shift=UP * 0.05),
                      run_time=0.50)
        self._play_at(max(self._now() + 0.01,
                          self._cue("S19_L3a", ["rule"], 0.70) - 0.04),
                      self._bump(self.no_search, 1.06),
                      self._bump(self.eq_sign, 1.05),
                      run_time=0.42)

        # hold, then gentle fade
        self._wait_to(max(self._now() + 0.01, TOTAL - 0.75))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
