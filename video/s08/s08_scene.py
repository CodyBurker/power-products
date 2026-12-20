#!/usr/bin/env python3
"""S08 preview: "The tray" (revised 22-scene script).

Follows the four revised S08 rows of research/beautiful/EXPLAINER_SCRIPT.md:

  1. the three base columns 1, 3, 5 (n = 11); column 1 is highlighted and the
     others dimmed; its "odd part" label becomes "1 — nothing to cancel"
     (1 has no odd prime factors, so only torque can matter);
  2. column 1 morphs into the Tray, a shelf of cells 1, 2, 4, 8, 16;
  3. crumb 14 drops onto cell 1 (the pivot) and gets the label 1^14; the four
     upper cells 2–16 take the SILVER tile 17, 15, 21, 19 (sides R, L, L, R);
  4. an ILLUSTRATION (not the verified example; those are S09 / S13) shows four
     generic crumb discs stacking upward, heaviest nearest the pivot, alternating
     blue/red (even levels left), with alternating push arrows.

All displayed numbers are loaded from data/s08_data.json, itself derived from
the verified Lean literals data_n11.json (and data_n3.json for the 1^5
thumbnail).  Every number 1..22 is one physical token tracked by
video/tile_invariants.TileLedger; tokens changing role move as the same
mobject (no FadeIn duplicate).  Paint order is enforced explicitly with
z_index on every frame.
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
from tile_invariants import (  # noqa: E402
    TileConservationError, TileLedger, check_tile_conservation,
)

TIMING_PATH = Path(os.environ.get("S08_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s08/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s08_data.json"
DATA = json.loads(DATA_PATH.read_text())
N11 = DATA["n11"]
N = int(N11["n"])
N_NUMBERS = int(N11["N"])
if N != 11 or N_NUMBERS != 22:
    raise SystemExit("S08 expects the n = 11 board")
TRAY_CELLS = [int(c) for c in N11["tray_cells"]]
if TRAY_CELLS != [1, 2, 4, 8, 16]:
    raise SystemExit(f"unexpected tray cells: {TRAY_CELLS}")
CRUMB = N11["crumb"]
if (int(CRUMB["base"]), int(CRUMB["exp"]), int(CRUMB["level"]), CRUMB["side"]) != (1, 14, 0, "L"):
    raise SystemExit(f"unexpected crumb: {CRUMB}")
TILE = N11["tile"]
if ([int(c) for c in TILE["cells"]] != [2, 4, 8, 16]
        or [int(e) for e in TILE["exps"]] != [17, 15, 21, 19]
        or list(TILE["sides"]) != ["R", "L", "L", "R"]
        or int(TILE["size"]) != 4):
    raise SystemExit(f"unexpected tile: {TILE}")
if int(N11["col1_odd_part"]) != 1 or N11["col1_odd_primes"] != []:
    raise SystemExit("column 1 should have odd part 1 and no odd primes")
if [int(k) for k in N11["columns"]] != [1, 3, 5]:
    raise SystemExit("expected columns 1, 3, 5")
COLUMNS = {
    int(k): [
        (int(c["cell"]), int(c["level"]), int(c["exp"]), str(c["side"]))
        for c in v["cells"]
    ]
    for k, v in N11["columns"].items()
}
if COLUMNS[1] != [(1, 0, 14, "L"), (2, 1, 17, "R"), (4, 2, 15, "L"),
                  (8, 3, 21, "L"), (16, 4, 19, "R")]:
    raise SystemExit("column 1 cells disagree with the expected n = 11 tray")
if COLUMNS[3] != [(3, 0, 7, "L"), (6, 1, 18, "R"), (12, 2, 11, "L")]:
    raise SystemExit("column 3 cells unexpected")
if COLUMNS[5] != [(5, 0, 9, "R"), (10, 1, 22, "L"), (20, 2, 13, "R")]:
    raise SystemExit("column 5 cells unexpected")
BASES = sorted(int(b) for b in N11["bases"])
EXPS = sorted(int(e) for e in N11["exponents"])
if sorted(BASES + EXPS) != list(range(1, 23)):
    raise SystemExit("n = 11 tokens are not a permutation of 1..22")
if sorted(c[0] for k in (1, 3, 5) for c in COLUMNS[k]) != BASES:
    raise SystemExit("columns' cells are not the solution bases")
if sorted(c[2] for k in (1, 3, 5) for c in COLUMNS[k]) != EXPS:
    raise SystemExit("columns' exponents are not the solution exponents")
WARMUP = DATA["warmup"]
ILL = DATA["illustration"]
ILL_CRUMBS = ILL["crumbs"]
if len(ILL_CRUMBS) != 4 or [c["side"] for c in ILL_CRUMBS] != ["L", "R", "L", "R"]:
    raise SystemExit("illustration crumbs must be four alternating sides")
if not all(a["size"] > b["size"] for a, b in zip(ILL_CRUMBS, ILL_CRUMBS[1:])):
    raise SystemExit("illustration crumb sizes must decrease upward")

WORDS = {0: "zero", 1: "one", 2: "two", 3: "three", 4: "four", 5: "five",
         6: "six", 7: "seven", 8: "eight", 9: "nine", 10: "ten"}


def num_word(x: int) -> str:
    return WORDS.get(int(x), str(int(x)))


def power_tex(base: int, exp: int) -> str:
    return f"{int(base)}^{{{int(exp)}}}"


# ---- geometry ----------------------------------------------------------------
TILE_S = 0.80
DY = 0.90
Y0 = -2.25
LEVEL_Y = [Y0 + j * DY for j in range(5)]
COL_X = {1: -4.40, 3: 1.25, 5: 3.25}
BADGE_S = 0.40
BADGE_DX, BADGE_DY = 0.28, 0.20
LABEL_Y = -3.05
SUB_Y = -3.55

POOL_BOX_C = np.array([2.40, 1.85, 0.0])
POOL_W, POOL_H = 4.60, 1.45
POOL_TITLE_Y = 2.28
POOL_Y = 1.62
POOL_SIZE = 0.54
POOL_XS = [2.40 + (i - 2) * 0.82 for i in range(5)]

TRAY_CX = COL_X[1] + 0.04
TRAY_CY = (LEVEL_Y[0] + LEVEL_Y[4]) / 2
TRAY_W, TRAY_H = 1.26, 4.70

TILE_FRAME_CX = COL_X[1] + 0.04
TILE_FRAME_CY = 0.01
TILE_FRAME_W = 1.46
TILE_FRAME_H = 3.72

ILL_X = 5.50
ILL_LEVEL_Y = [-1.85 + 0.90 * j for j in range(4)]
ILL_RAIL_L, ILL_RAIL_R = ILL_X - 0.64, ILL_X + 0.64

# Explicit paint order layers (never rely on creation order).
Z_BACK = -4.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_FRAME = 0.9
Z_PROP = 1.0
Z_BADGE = 1.8
Z_ANNOT = 2.6


class CrumbDisc(VGroup):
    """A round crumb token.  ``label=None`` gives a generic (illustration) disc."""

    def __init__(self, label, side: str, size: float = 0.46, **kwargs):
        super().__init__(**kwargs)
        self.side = side
        self.size = size
        edge = BLUE if side == "L" else RED
        fill = "#14303A" if side == "L" else "#3A1B17"
        self.disc = Circle(radius=size / 2, stroke_color=edge, stroke_width=3.0,
                           fill_color=fill, fill_opacity=1.0)
        self.inner = Circle(radius=size * 0.36, stroke_color=edge, stroke_width=1.4,
                            stroke_opacity=0.55)
        if label is None:
            self.label = None
            self.add(self.disc, self.inner)
        else:
            self.label = MathTex(str(label), font_size=34 * (size / 0.46),
                                 color="#FFE7C4")
            max_h, max_w = 0.56 * size, 0.68 * size
            if self.label.height > max_h:
                self.label.scale(max_h / self.label.height)
            if self.label.width > max_w:
                self.label.scale(max_w / self.label.width)
            self.label.move_to(self.disc)
            self.add(self.disc, self.inner, self.label)


def odd_level(m: int) -> tuple[int, int]:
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
    return np.array([POOL_XS[EXPS_LEFTOVER.index(m)], POOL_Y, 0.0])


BADGE_ASSIGN = {}
for k in (3, 5):
    for cell, lvl, exp, side in COLUMNS[k]:
        BADGE_ASSIGN[exp] = (cell, side)
EXPS_LEFTOVER = sorted(int(e) for e in TILE["exps"] + [CRUMB["exp"]])
if EXPS_LEFTOVER != sorted(EXPS_LEFTOVER):
    raise SystemExit("leftover exponents unexpected")
if sorted(list(BADGE_ASSIGN) + EXPS_LEFTOVER) != EXPS:
    raise SystemExit("initial badge assignments + pool do not partition exponents")


class S08Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.role = {}
        self.tokens = {}
        self.backdrops = []
        self.frames = []
        self.props = []
        self.annots = []
        self.labels_for_audit = {}
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._s_open()
        self._s_l1()
        self._s_l2()
        self._s_l3()
        self._s_l4()

        drift = self.clock - TOTAL
        ok = abs(drift) <= 0.10
        if not ok:
            print(f"[S08] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S08] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s "
                  f"(drift {drift:+.3f}s)")
        self.timing_check = {"clock": round(self.clock, 4),
                             "timeline": round(TOTAL, 4),
                             "drift": round(drift, 4), "ok": ok}
        self._write_audit()
        print(f"[S08] tile conservation checks passed: {len(self.audit_log)}")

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
            print(f"[S08] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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
        elif layer == "prop":
            lst = self.props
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
        for m in self.props:
            m.set_z_index(Z_PROP, family=True)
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
        exp = list(range(1, N_NUMBERS + 1))
        missing = [n for n in exp if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(exp))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": N_NUMBERS, "ok": True})
        print(f"[S08] tile OK ({tag}): {N_NUMBERS} unique tokens | {self.ledger.summary()}")

    def _audit_roles(self, tag: str):
        b = sorted(n for n, r in self.role.items() if r == "base")
        e = sorted(n for n, r in self.role.items() if r == "exp")
        if b != BASES or e != EXPS:
            raise AssertionError(f"role mismatch at {tag}: base={b} exp={e}")

    def _write_audit(self):
        out = {
            "ok": True,
            "scene": "S08",
            "n11": {"n": N, "N": N_NUMBERS, "bases": BASES, "exponents": EXPS},
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": self.ledger.by_location(),
            "ledger_summary": self.ledger.summary(),
            "roles": {
                "base": sorted(n for n, r in self.role.items() if r == "base"),
                "exp": sorted(n for n, r in self.role.items() if r == "exp"),
            },
            "crumb": {"base": int(CRUMB["base"]), "exp": int(CRUMB["exp"]),
                      "cell": int(CRUMB["base"]), "level": int(CRUMB["level"]),
                      "side": str(CRUMB["side"])},
            "tile": {"cells": [int(c) for c in TILE["cells"]],
                     "exps": [int(e) for e in TILE["exps"]],
                     "sides": list(TILE["sides"]),
                     "size": int(TILE["size"]),
                     "left_sum": int(TILE["left_sum"]),
                     "right_sum": int(TILE["right_sum"])},
            "tray_cells": TRAY_CELLS,
            "labels": self.labels_for_audit,
            "illustration": {
                "crumb_count": len(ILL_CRUMBS),
                "sides": [c["side"] for c in ILL_CRUMBS],
                "cells": [int(c["cell"]) for c in ILL_CRUMBS],
                "sizes": [float(c["size"]) for c in ILL_CRUMBS],
            },
            "timing_check": getattr(self, "timing_check", {}),
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("08  ·  THE TRAY", size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        self.n_label_hdr = MathTex("n", "=", str(N), font_size=44)
        self.n_label_hdr[0].set_color(BLUE)
        self.n_label_hdr[1].set_color(MUTED)
        self.n_label_hdr[2].set_color(GOLD)
        self.n_label_hdr.move_to([5.70, 3.62, 0])
        self._reg(self.n_label_hdr)
        self.add(self.chapter, self.n_label_hdr)

    # ---------------------------------------------------------- open state
    def _s_open(self):
        self.base_tokens = []
        for k in (1, 3, 5):
            for cell, lvl, exp, side in COLUMNS[k]:
                t = self._tile(cell, "base", TILE_S, col_pos(k, lvl), "base")
                self.role[cell] = "base"
                self.add(t)
                self.base_tokens.append(t)

        # Odd-part labels at the base of each column.
        self.odd_labels = {}
        for k in (1, 3, 5):
            col = INK if k == 1 else MUTED
            lab = caption(f"odd part {k}", size=24, color=col)
            lab.move_to([COL_X[k], LABEL_Y, 0])
            self._reg(lab)
            self.odd_labels[k] = lab
            self.add(lab)
        self.odd_label_1_initial = self.odd_labels[1]
        self.labels_for_audit["odd_part_initial"] = f"odd part {int(N11['col1_odd_part'])}"

        # Pool box with the five leftover exponents (14, 15, 17, 19, 21).
        self.pool_box = RoundedRectangle(
            width=POOL_W, height=POOL_H, corner_radius=0.20,
            stroke_color=GOLD, stroke_width=2.4, fill_color="#231C14",
            fill_opacity=0.55,
        ).move_to(POOL_BOX_C)
        self.pool_title = caption("leftovers", size=30, color=GOLD, weight="BOLD")
        self.pool_title.move_to([POOL_BOX_C[0], POOL_TITLE_Y, 0])
        self._reg(self.pool_box, "backdrop")
        self._reg(self.pool_title)
        self.add(self.pool_box, self.pool_title)

        # Badges on columns 3 and 5 (already placed in the S06/S07 state).
        self.badge_tokens = []
        for exp in sorted(BADGE_ASSIGN):
            base, side = BADGE_ASSIGN[exp]
            k, j = odd_level(base)
            b = self._badge(exp, side, BADGE_S, badge_pos(k, j))
            self.role[exp] = "exp"
            self.add(b)
            self.badge_tokens.append(b)
            self.ledger_init_badge = getattr(self, "ledger_init_badge", {})
            self.ledger_init_badge[exp] = base

        # Pool exponent tokens.
        self.pool_tokens = []
        for m in EXPS_LEFTOVER:
            t = self._tile(m, "exponent", POOL_SIZE, pool_pos(m), "exp")
            self.role[m] = "exp"
            self.add(t)
            self.pool_tokens.append(t)

        # Ghost slots for the five tray cells (badge landing spots).
        self.slots = {}
        for cell, lvl, _, _ in COLUMNS[1]:
            slot = DashedVMobject(
                RoundedRectangle(width=BADGE_S, height=BADGE_S,
                                 corner_radius=0.24 * BADGE_S, stroke_color=SILVER,
                                 stroke_width=2.0, fill_opacity=0.0),
                num_dashes=8, dashed_ratio=0.55,
            ).move_to(badge_pos(1, lvl))
            slot.set_stroke(opacity=0.0)
            self._reg(slot, "frame")
            self.slots[cell] = slot
            self.add(slot)

        # Shared tile ledger starts at the exact S06/S07 state.
        self.ledger = TileLedger(range(1, N_NUMBERS + 1))
        for exp in EXPS:
            self.ledger.move(exp, "pool")
        for exp, base in self.ledger_init_badge.items():
            self.ledger.move(exp, f"badge:{base}")
        self._audit("open three columns")
        self._audit_roles("open")

    # ---------------------------------------------------- L1: column 1 highlighted
    def _s_l1(self):
        # L1a: question about a number that won't fit into a tile.
        t_l1a = SEG["S08_L1a"]["start"]
        self.question = caption("what if a number won't fit a tile?", size=25,
                                color=GOLD).move_to([-4.40, 2.32, 0])
        self._reg(self.question)
        self._play_at(t_l1a + 0.12, FadeIn(self.question, shift=UP * 0.05), run_time=0.42)

        # L1b: Look at the column starting at one. -> highlight col 1, dim others.
        t_l1b = self._cue("S08_L1b", ["look"], 0.05)
        self.glow = RoundedRectangle(
            width=1.52, height=5.02, corner_radius=0.24,
            stroke_color=BLUE, stroke_width=2.4,
            fill_color=BLUE, fill_opacity=0.10,
        ).move_to([COL_X[1] + 0.04, TRAY_CY, 0])
        self._reg(self.glow, "backdrop")
        others = []
        for k in (3, 5):
            for cell, _, exp, _ in COLUMNS[k]:
                others.append(self.tokens[cell])
                others.append(self.tokens[exp])
            others.append(self.odd_labels[k])
        others.extend([self.pool_box, self.pool_title] + self.pool_tokens)
        self._play_at(
            t_l1b + 0.02,
            FadeOut(self.question),
            FadeIn(self.glow),
            *[o.animate.set_opacity(0.28) for o in others],
            self._bump(self.odd_labels[1], 1.06),
            run_time=0.55,
        )
        self._audit("column 1 highlighted, others dimmed")

        # L1d: "None." -> label at the base reads "1 — nothing to cancel".
        t_l1d = SEG["S08_L1d"]["start"]
        new_label = caption(f"{int(N11['col1_odd_part'])} — nothing to cancel",
                            size=26, color=GOLD, weight="BOLD")
        new_label.move_to([COL_X[1], LABEL_Y, 0])
        self._reg(new_label)
        self.odd_labels[1] = new_label
        self.labels_for_audit["odd_part_label"] = f"{int(N11['col1_odd_part'])} — nothing to cancel"
        self._play_at(t_l1d + 0.02,
                      ReplacementTransform(self.odd_label_1_initial, new_label),
                      self._bump(self.tokens[1], 1.08),
                      run_time=0.52)
        self._audit("odd part label 1 — nothing to cancel")

        # L1e: "Only the torque matters."
        t_l1e = self._cue("S08_L1e", ["only"], 0.05)
        self.torque_cap = caption("only the torque matters", size=27,
                                  color=BLUE, weight="BOLD").move_to([COL_X[1], SUB_Y, 0])
        self._reg(self.torque_cap)
        self._play_at(t_l1e + 0.06, FadeIn(self.torque_cap, shift=UP * 0.04),
                      self._bump(new_label, 1.07), run_time=0.42)
        self._wait_to(SEG["S08_L2a"]["start"] - 0.05)

    # ---------------------------------------------------- L2: column 1 is a tray
    def _s_l2(self):
        t_l2a = SEG["S08_L2a"]["start"]
        self._play_at(t_l2a, FadeOut(self.torque_cap), run_time=0.28)

        # Column 1 morphs into a Tray: shelf of cells 1, 2, 4, 8, 16.
        t_tray = self._cue("S08_L2a", ["tray"], 0.66)
        self.tray_bg = RoundedRectangle(
            width=TRAY_W, height=TRAY_H, corner_radius=0.18,
            stroke_color=GOLD, stroke_width=2.8,
            fill_color="#2A2118", fill_opacity=0.40,
        ).move_to([TRAY_CX, TRAY_CY, 0])
        self._reg(self.tray_bg, "backdrop")
        self.tray_shelves = VGroup()
        shelf_ys = [(LEVEL_Y[j] + LEVEL_Y[j + 1]) / 2 for j in range(4)]
        shelf_ys.append(LEVEL_Y[0] - 0.45)
        for sy in shelf_ys:
            ln = Line([TRAY_CX - TRAY_W / 2 + 0.10, sy, 0],
                      [TRAY_CX + TRAY_W / 2 - 0.10, sy, 0],
                      stroke_color=GOLD, stroke_width=1.8, stroke_opacity=0.50)
            self.tray_shelves.add(ln)
            self._reg(ln, "backdrop")
        self.tray_title = caption("tray", size=28, color=GOLD, weight="BOLD")
        self.tray_title.move_to([COL_X[1] - 0.72, 2.32, 0], aligned_edge=RIGHT)
        self.tray_sub = caption("cells " + ", ".join(str(c) for c in TRAY_CELLS),
                                size=18, color=MUTED)
        self.tray_sub.move_to([COL_X[1] - 0.72, 1.94, 0], aligned_edge=RIGHT)
        self._reg(self.tray_title)
        self._reg(self.tray_sub)

        self._play_at(
            t_tray - 0.22,
            Transform(self.glow, self.tray_bg),
            *[Create(ln) for ln in self.tray_shelves],
            FadeIn(self.tray_title, shift=LEFT * 0.05),
            FadeIn(self.tray_sub, shift=LEFT * 0.05),
            *[self._bump(self.tokens[c], 1.05) for c in TRAY_CELLS],
            run_time=0.78,
        )
        self.glow = None
        self._audit("column 1 morphed into tray")

        # L2c: one exponent per cell -> ghost slots appear on the five cells.
        t_l2c = self._cue("S08_L2c", ["exponent"], 0.15)
        slot_anims = []
        for cell, lvl, _, _ in COLUMNS[1]:
            anim = AnimationGroup(
                self.slots[cell].animate.set_stroke(opacity=0.80),
                self._bump(self.tokens[cell], 1.06),
            )
            slot_anims.append(anim)
        self._play_at(t_l2c - 0.06,
                      LaggedStart(*slot_anims, lag_ratio=0.22),
                      run_time=1.15)

        # L2d: We'll call those leftovers crumbs.
        t_l2d = self._cue("S08_L2d", ["crumbs"], 0.62)
        new_title = caption("crumbs", size=30, color=GOLD, weight="BOLD")
        new_title.move_to(self.pool_title)
        self._reg(new_title)
        self._play_at(
            t_l2d - 0.08,
            ReplacementTransform(self.pool_title, new_title),
            *[tok.animate.set_opacity(1.0) for tok in self.pool_tokens],
            self.pool_box.animate.set_stroke(opacity=1.0).set_fill(opacity=0.55),
            *[self._bump(tok, 1.12) for tok in self.pool_tokens],
            run_time=0.48,
        )
        self.pool_title = new_title
        self.labels_for_audit["pool_called"] = "crumbs"
        self._wait_to(SEG["S08_L3a"]["start"] - 0.05)

    # ------------------------------------------- L3: crumb 14 and the tile of four
    def _s_l3(self):
        # L3a: In our example there is exactly one crumb:
        t_one = self._cue("S08_L3a", ["one", "1"], 0.62)
        self.crumb_ring = Circle(radius=0.33, stroke_color=GOLD, stroke_width=2.4,
                                 fill_opacity=0.0).move_to(self.tokens[int(CRUMB["exp"])].get_center())
        self._reg(self.crumb_ring)
        self._play_at(t_one - 0.04,
                      FadeIn(self.crumb_ring, scale=0.75),
                      self._bump(self.tokens[int(CRUMB["exp"])], 1.18),
                      run_time=0.42)

        # L3b: fourteen, on the cell one, at the pivot.
        exp14 = int(CRUMB["exp"])
        base14 = int(CRUMB["base"])
        target_pos = badge_pos(1, int(CRUMB["level"]))
        hover_pos = np.array([target_pos[0], 2.92, 0.0])
        t_lift = self._cue("S08_L3b", ["fourteen", "14"], 0.05)
        self._play_at(
            t_lift + 0.02,
            Transform(self.tokens[exp14],
                      CrumbDisc(str(exp14), str(CRUMB["side"]), 0.48).move_to(hover_pos),
                      path_arc=-0.32),
            FadeOut(self.crumb_ring),
            run_time=0.55,
        )
        self.ledger.move(exp14, f"badge:{base14}")
        self.tokens[exp14].is_badge = True
        self.layer[exp14] = "exp"

        t_drop = self._cue("S08_L3b", ["cell"], 0.42)
        self._play_at(
            t_drop - 0.06,
            Transform(self.tokens[exp14],
                      CrumbDisc(str(exp14), str(CRUMB["side"]), 0.48).move_to(target_pos)),
            self.slots[base14].animate.set_stroke(opacity=0.0),
            run_time=0.42,
            rate_func=lambda t: t * t,
        )

        t_pivot = self._cue("S08_L3b", ["pivot"], 0.80)
        self.pivot_lab = caption("pivot", size=24, color=GOLD, weight="BOLD")
        self.pivot_lab.move_to([COL_X[1] - 1.18, LEVEL_Y[0], 0], aligned_edge=RIGHT)
        self.pivot_line = Line([COL_X[1] - 0.82, LEVEL_Y[0], 0],
                               [COL_X[1] - 0.50, LEVEL_Y[0], 0],
                               stroke_color=GOLD, stroke_width=2.0)
        self.pivot_dot = Dot([COL_X[1] - 0.50, LEVEL_Y[0], 0], radius=0.05, color=GOLD)
        for o in (self.pivot_lab, self.pivot_line, self.pivot_dot):
            self._reg(o)
        self._play_at(t_pivot - 0.05,
                      FadeIn(self.pivot_lab, shift=RIGHT * 0.04),
                      Create(self.pivot_line), FadeIn(self.pivot_dot),
                      self._bump(self.tokens[exp14], 1.14),
                      run_time=0.42)
        self._audit("crumb 14 on cell 1")

        # L3c: That's one to the fourteenth -> label 1^14.
        t_pow = self._cue("S08_L3c", ["fourteenth", "14th"], 0.62)
        self.power_label = MathTex(power_tex(base14, exp14), font_size=52, color=INK)
        self.power_label.move_to([COL_X[1] + 1.62, LEVEL_Y[0] + 0.10, 0])
        self._reg(self.power_label)
        self.labels_for_audit["crumb_label"] = f"{base14}^{exp14}"
        self.labels_for_audit["crumb_label_tex"] = power_tex(base14, exp14)
        self._play_at(t_pow - 0.12,
                      FadeIn(self.power_label, shift=RIGHT * 0.05),
                      self._bump(self.tokens[exp14], 1.12),
                      run_time=0.46)

        # L3d: the same trick as one to the fifth at the start -> 1^5 thumbnail.
        t_same = self._cue("S08_L3d", ["same"], 0.12)
        card_rect = RoundedRectangle(width=2.15, height=0.98, corner_radius=0.16,
                                     stroke_color=GOLD, stroke_width=2.0,
                                     fill_color="#231C14", fill_opacity=0.90)
        card_eq = MathTex(power_tex(int(WARMUP["base"]), int(WARMUP["exp"])),
                          font_size=42, color=INK)
        card_cap = caption("from the start", size=19, color=MUTED)
        card_inner = VGroup(card_eq, card_cap).arrange(DOWN, buff=0.08)
        self.warmup_card = VGroup(card_rect, card_inner).move_to([-2.55, -1.45, 0])
        self._reg(self.warmup_card)
        self.labels_for_audit["warmup_label"] = f"{int(WARMUP['base'])}^{int(WARMUP['exp'])}"
        self.labels_for_audit["warmup_label_tex"] = power_tex(int(WARMUP["base"]), int(WARMUP["exp"]))
        self._play_at(t_same - 0.04,
                      FadeIn(self.warmup_card, scale=0.85, shift=LEFT * 0.04),
                      run_time=0.40)
        t_fifth = self._cue("S08_L3d", ["fifth"], 0.62)
        self._play_at(t_fifth - 0.05,
                      self._bump(self.warmup_card, 1.10),
                      self._bump(self.power_label, 1.08),
                      run_time=0.38)

        # L3e: The other four cells of the tray take a tile of four.
        t_start = SEG["S08_L3e"]["start"]
        self._play_at(t_start, FadeOut(self.warmup_card), run_time=0.30)
        tile_moves = []
        for cell, lvl, exp, side in COLUMNS[1][1:]:
            tile_moves.append((cell, lvl, exp, side))
        base_t = t_start + 0.18
        for i, (cell, lvl, exp, side) in enumerate(tile_moves):
            target = ExpBadge(str(exp), side, BADGE_S).move_to(badge_pos(1, lvl))
            when = max(self._now() + 0.02, base_t + i * 0.24)
            self._play_at(
                when,
                Transform(self.tokens[exp], target,
                          path_arc=0.18 if i % 2 == 0 else -0.18),
                run_time=0.46,
            )
            self.ledger.move(exp, f"badge:{cell}")
            self.tokens[exp].is_badge = True
            self.layer[exp] = "exp"

        # Fade the empty pool and the remaining ghost slots.
        self._play_at(self._now() + 0.02,
                      FadeOut(self.pool_box), FadeOut(self.pool_title),
                      run_time=0.34)

        t_tile = self._cue("S08_L3e", ["tile"], 0.66)
        self.tile_frame = RoundedRectangle(
            width=TILE_FRAME_W, height=TILE_FRAME_H, corner_radius=0.18,
            stroke_color=SILVER, stroke_width=3.2,
            fill_color=SILVER, fill_opacity=0.10,
        ).move_to([TILE_FRAME_CX, TILE_FRAME_CY, 0])
        self._reg(self.tile_frame, "frame")
        self.tile_caption = caption(f"tile of {num_word(int(TILE['size']))}",
                                    size=26, color=SILVER, weight="BOLD")
        self.tile_caption.move_to([COL_X[1] + 2.05, 0.15, 0])
        le, re_ = TILE["left_exps"], TILE["right_exps"]
        eq_str = " + ".join(str(int(x)) for x in le) + " = " + \
                 " + ".join(str(int(x)) for x in re_)
        self.tile_eq = MathTex(eq_str, font_size=30, color=MUTED)
        self.tile_eq.move_to([COL_X[1] + 2.05, -0.36, 0])
        self._reg(self.tile_caption)
        self._reg(self.tile_eq)
        self._play_at(
            t_tile - 0.12,
            FadeIn(self.tile_frame),
            FadeIn(self.tile_caption, shift=RIGHT * 0.04),
            FadeIn(self.tile_eq),
            *[s.animate.set_stroke(opacity=0.0) for s in self.slots.values()],
            *[self._bump(self.tokens[exp], 1.10) for exp in TILE["exps"]],
            run_time=0.58,
        )
        self._audit("tile 17,15,21,19 on cells 2-16")
        self.labels_for_audit["tile_label"] = f"tile of {num_word(int(TILE['size']))}"
        self.labels_for_audit["tile_eq"] = eq_str
        self._wait_to(SEG["S08_L4a"]["start"] - 0.05)

    # ------------------------------------------------ L4: generic crumb stack
    def _s_l4(self):
        t_l4a = SEG["S08_L4a"]["start"]

        # Dim the verified n=11 tableau; bring in the ILLUSTRATION label.
        left_annots = [self.odd_labels[k] for k in (1, 3, 5)] + [
            self.tray_title, self.tray_sub, self.pivot_lab, self.pivot_line,
            self.pivot_dot, self.power_label, self.tile_caption, self.tile_eq,
        ]
        left_frames = [self.tile_frame]
        left_tokens = [self.tokens[m] for m in range(1, N_NUMBERS + 1)]
        self.ill_badge_pill = RoundedRectangle(width=2.75, height=0.50, corner_radius=0.25,
                                               stroke_color=GOLD, stroke_width=2.0,
                                               fill_color="#2A2118", fill_opacity=0.92
                                               ).move_to([ILL_X, 2.58, 0])
        self.ill_badge_txt = caption("ILLUSTRATION", size=23, color=GOLD, weight="BOLD")
        self.ill_badge_txt.move_to(self.ill_badge_pill)
        self.ill_badge = VGroup(self.ill_badge_pill, self.ill_badge_txt)
        self._reg(self.ill_badge)
        self.labels_for_audit["illustration_label"] = "ILLUSTRATION"

        self._play_at(
            t_l4a + 0.02,
            *[tok.animate.set_opacity(0.32) for tok in left_tokens],
            *[o.animate.set_opacity(0.32) for o in left_annots],
            *[f.animate.set_stroke(opacity=0.22) for f in left_frames],
            FadeIn(self.ill_badge, scale=0.9),
            run_time=0.50,
        )

        # Mini illustration tray (cells 1, 2, 4, 8) with four generic discs.
        self.ill_rails = VGroup()
        for x in (ILL_RAIL_L, ILL_RAIL_R):
            ln = Line([x, ILL_LEVEL_Y[0] - 0.46, 0], [x, ILL_LEVEL_Y[3] + 0.48, 0],
                      stroke_color=GOLD, stroke_width=1.8, stroke_opacity=0.45)
            self.ill_rails.add(ln)
            self._reg(ln, "backdrop")
        y_shelves = [ILL_LEVEL_Y[0] - 0.46] + \
                    [(ILL_LEVEL_Y[j] + ILL_LEVEL_Y[j + 1]) / 2 for j in range(3)] + \
                    [ILL_LEVEL_Y[3] + 0.48]
        for sy in y_shelves:
            ln = Line([ILL_RAIL_L + 0.08, sy, 0], [ILL_RAIL_R - 0.08, sy, 0],
                      stroke_color=GOLD, stroke_width=1.8, stroke_opacity=0.45)
            self.ill_rails.add(ln)
            self._reg(ln, "backdrop")
        self.ill_cell_labels = []
        for c in ILL_CRUMBS:
            lab = MathTex(str(int(c["cell"])), font_size=24, color=MUTED)
            lab.move_to([ILL_X - 1.02, ILL_LEVEL_Y[int(c["level"])], 0])
            self._reg(lab)
            self.ill_cell_labels.append(lab)
        self.ill_caption = VGroup(
            caption("heaviest at the pivot", size=20, color=MUTED),
            caption("sides alternate", size=20, color=MUTED),
        ).arrange(DOWN, buff=0.06).move_to([ILL_X - 0.10, -2.62, 0])
        self._reg(self.ill_caption)
        self._play_at(self._now() + 0.02,
                      *[Create(ln) for ln in self.ill_rails],
                      *[FadeIn(l) for l in self.ill_cell_labels],
                      FadeIn(self.ill_caption, shift=UP * 0.04),
                      run_time=0.42)

        # Four generic crumb discs stack upward, heaviest nearest the pivot.
        self.ill_discs = []
        self.ill_side_tags = []
        self.ill_arrows = []
        for c in ILL_CRUMBS:
            lvl = int(c["level"])
            side = str(c["side"])
            size = float(c["size"])
            xoff = -0.16 if side == "L" else 0.16
            disc = CrumbDisc(None, side, size=size)
            disc.move_to([ILL_X + xoff, ILL_LEVEL_Y[lvl], 0])
            self._reg(disc, "prop")
            self.ill_discs.append(disc)
            tag_col = BLUE if side == "L" else RED
            tag = caption(side, size=24, color=tag_col, weight="BOLD")
            tag.move_to([ILL_X + 0.78, ILL_LEVEL_Y[lvl], 0])
            tag.set_opacity(0.0)
            self._reg(tag)
            self.ill_side_tags.append(tag)

        t_crumbs = self._cue("S08_L4a", ["crumbs"], 0.12)
        self._play_at(
            t_crumbs,
            LaggedStart(*[FadeIn(d, scale=0.55, shift=UP * 0.10)
                          for d in self.ill_discs], lag_ratio=0.30),
            run_time=1.15,
        )
        t_heaviest = self._cue("S08_L4a", ["heaviest"], 0.52)
        self._play_at(t_heaviest,
                      Indicate(self.ill_discs[0], color=GOLD, scale_factor=1.12),
                      self._bump(self.ill_badge_txt, 1.08),
                      run_time=0.42)

        # L4b: and alternate sides -> side tags pop in alternation.
        t_alt = SEG["S08_L4b"]["start"] + 0.06
        self._play_at(
            t_alt,
            LaggedStart(*[AnimationGroup(tag.animate.set_opacity(1.0),
                                         self._bump(d, 1.09))
                          for tag, d in zip(self.ill_side_tags, self.ill_discs)],
                        lag_ratio=0.20),
            run_time=0.75,
        )

        # L4c: That keeps their combined push small -> alternating push arrows.
        t_push = self._cue("S08_L4c", ["keeps"], 0.10)
        arrow_objs = []
        # level 0 is the pivot (arm 0); levels 1..3 alternate up/down.
        arm0 = MathTex("0", font_size=28, color=GOLD).move_to([ILL_X + 1.06, ILL_LEVEL_Y[0], 0])
        self._reg(arm0)
        arrow_objs.append(FadeIn(arm0))
        for c in ILL_CRUMBS:
            lvl = int(c["level"])
            if lvl == 0:
                continue
            side = str(c["side"])
            y = ILL_LEVEL_Y[lvl]
            length = 0.18 * lvl + 0.05
            if side == "R":   # red / right pulls up
                start, end = [ILL_X + 1.06, y, 0], [ILL_X + 1.06, y + length, 0]
                col = RED
            else:             # blue / left pulls down
                start, end = [ILL_X + 1.06, y, 0], [ILL_X + 1.06, y - length, 0]
                col = BLUE
            arr = Arrow(start, end, buff=0.0, stroke_color=col, stroke_width=3.0,
                        tip_length=0.11, max_tip_length_to_length_ratio=0.35)
            self._reg(arr)
            self.ill_arrows.append(arr)
            arrow_objs.append(GrowArrow(arr))
        self.push_cap = VGroup(
            caption("combined push", size=21, color=GOLD, weight="BOLD"),
            caption("stays small", size=21, color=GOLD, weight="BOLD"),
        ).arrange(DOWN, buff=0.05).move_to([ILL_X - 0.10, -3.23, 0])
        self._reg(self.push_cap)
        self._play_at(
            t_push,
            LaggedStart(*arrow_objs, lag_ratio=0.18),
            run_time=0.80,
        )
        self._play_at(self._now() + 0.02,
                      FadeIn(self.push_cap, shift=UP * 0.04),
                      run_time=0.38)
        t_small = self._cue("S08_L4c", ["small"], 0.68)
        self._play_at(t_small - 0.06,
                      self._bump(self.push_cap, 1.10),
                      *[self._bump(d, 1.06) for d in self.ill_discs],
                      run_time=0.36)
        self._audit("illustration four alternating crumbs")

        # final tableau audit, hold, gentle fade
        self._audit_roles("final")
        self._audit("final tableau")
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.75))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
