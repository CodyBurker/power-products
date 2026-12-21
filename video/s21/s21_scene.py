#!/usr/bin/env python3
"""S21 preview: What "checked by a computer" means (revised 22-scene script).

Follows the two S21 rows of research/beautiful/EXPLAINER_SCRIPT.md:

  1. "What exactly did Lean check? Here's the statement. For every n from three
     on, there's a way to use each number once and make the two products equal.
     Lean's kernel checks the reasoning that gets us there, including the
     bounds we skipped over."
       - the Lean statement types on in monospace:
             def PowerProductConjecture : Prop :=
               ∀ n : Nat, n ≥ 3 → Nonempty (Solution n)
             theorem power_products_coins_notes : PowerProductConjecture
       - "For every n from three on" highlights the quantifier; the concrete
         n = 3 witness from data_n3.json appears below with its six tokens
         (1..6): each number ticked once, then physically moved into
         4³ = 2⁶ · 1⁵ with 64 = 64 ✓;
       - "make the two products equal" highlights Nonempty (Solution n);
       - "Lean's kernel checks ..." adds the kernel ✓ box and the axiom line
         "axioms: propext, Classical.choice, Quot.sound";
       - "including the bounds we skipped over" adds the audit fact parsed from
         the verified audit log (115 theorems, all within these axioms).
  2. "The animations are my explanation. If you'd like to check a particular
     step, the scene notes point to the corresponding mathematics."
       - caption "script ↔ Lean map: LEAN_MAP.md" with its subline.

All integers come from data/s21_data.json (built by make_data.py from the
verified Lean literal data_n3.json, the immutable PowerProducts.lean spec and
the verified audit log).  Every number 1..6 is one physical token tracked by
the shared video/tile_invariants.TileLedger; the exponent tokens 3, 6, 5 move
as the same objects into badge slots (never a FadeIn duplicate).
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
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, TEAL, GREEN,
    TWOS, NumberTile, ExpBadge, check_path, caption,
)
from tile_invariants import TileConservationError, TileLedger  # noqa: E402

TIMING_PATH = Path(os.environ.get("S21_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s21/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s21_data.json"
DATA = json.loads(DATA_PATH.read_text())
if DATA.get("scene") != "S21":
    raise SystemExit("s21_data.json is not the S21 data file")
STATEMENT_LINES = DATA["statement_lines"]
THEOREM_LINE = DATA["theorem_line"]
THEOREM_NAME = DATA["theorem_name"]
AXIOMS = DATA["axioms"]
AXIOMS_LINE = DATA["axioms_line"]
THEOREM_COUNT = int(DATA["theorem_count"])
MAP_CAPTION = DATA["map_caption"]
MAP_LABEL = DATA["map_label"]
MAP_FILE = DATA["map_file"]
if MAP_CAPTION != f"{MAP_LABEL} {MAP_FILE}":
    raise SystemExit("unexpected LEAN_MAP caption")
N3 = DATA["n3"]
N3_N = int(N3["n"])
N3_NUMBERS = int(N3["N"])
if N3_NUMBERS != 2 * N3_N:
    raise SystemExit("n = 3 witness N is not 2n")
if sorted(N3["bases"] + N3["exponents"]) != list(range(1, N3_NUMBERS + 1)):
    raise SystemExit("n = 3 bases/exponents are not 1..2n once each")
if sorted(set(N3["bases"]) | set(N3["exponents"])) != list(range(1, N3_NUMBERS + 1)):
    raise SystemExit("n = 3 has a number in two roles")
if int(N3["lhs_value"]) != int(N3["rhs_value"]):
    raise SystemExit("n = 3 products are not equal")
if int(N3["product_digits"]) != len(str(int(N3["lhs_value"]))):
    raise SystemExit("n = 3 product digit count disagrees with the value")
if len(STATEMENT_LINES) != 2 or not STATEMENT_LINES[0].startswith("def "):
    raise SystemExit("unexpected PowerProductConjecture statement text")
if not all(a in AXIOMS_LINE for a in AXIOMS):
    raise SystemExit("axioms line does not list the parsed axioms")
if not THEOREM_LINE.startswith("theorem " + THEOREM_NAME):
    raise SystemExit("theorem line does not match theorem name")

# ---- layout (frame 14.222 x 8: x in [-7.111, 7.111], y in [-4, 4]) -----------
MONO = "DejaVu Sans Mono"
CODE_FS = 30
CODE_X = -5.50
CARD_C = np.array([0.0, 1.66, 0.0])
CARD_W, CARD_H = 12.20, 2.95
CODE_YS = [2.60, 1.98, 1.16, 0.58]
CODE_INDENT = 2  # columns (two monospace cells)

AXIOM_Y = -0.30
AUDIT_Y = -0.90

# Concrete n = 3 witness band.
ROW_Y = -2.05
ROW_TILE = 0.70
ROW_PAIRS = [(int(b), int(e)) for b, e in N3["lhs"] + N3["rhs"]]
ROW_SEQ = [m for pair in ROW_PAIRS for m in pair]
if sorted(ROW_SEQ) != list(range(1, N3_NUMBERS + 1)):
    raise SystemExit("n = 3 row order is not the six numbers exactly once")
PAIR_CENTRES = [-2.25, -0.05, 2.15]
ROW_X_OF = {}
for _i, (_b, _e) in enumerate(ROW_PAIRS):
    ROW_X_OF[_b] = PAIR_CENTRES[_i] - 0.40
    ROW_X_OF[_e] = PAIR_CENTRES[_i] + 0.40
if len(PAIR_CENTRES) != len(ROW_PAIRS):
    raise SystemExit("n = 3 pair layout expects three powers")

EQ_Y = -2.18
BASE_T = 0.78
EXP_T = 0.44
BADGE_DX, BADGE_DY = 0.35, 0.26
X_B4, X_EQ, X_B2, X_DOT, X_B1 = -2.35, -1.35, -0.25, 0.95, 2.05
N3_LABEL_X = -5.35
VAL_Y = -3.14

MAP_PANEL_C = np.array([0.0, -2.30, 0.0])
MAP_PANEL_W, MAP_PANEL_H = 10.80, 1.72
MAP_TITLE_Y = -2.03
MAP_SUB_Y = -2.74

Z_BACK = -4.0
Z_GLOW = -2.0
Z_BASE = -1.0
Z_EXP = 0.5
Z_ANNOT = 1.2
Z_BADGE = 1.6


class S21Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self.layer = {}
        self.role = {}
        self.tokens = {}
        self.backdrops = []
        self.glows = []
        self.annots = []
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._s_statement()
        self._s_witness()
        self._s_kernel_axioms()
        self._s_map()

        drift = abs(self.clock - TOTAL)
        if drift > 0.15:
            print(f"[S21] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S21] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s "
                  f"(drift {drift:.3f}s)")
        if drift > 0.10:
            raise AssertionError(f"timing drift {drift:.3f}s exceeds 0.10s")
        self._write_outputs(drift)
        print(f"[S21] tile conservation checks passed: {len(self.audit_log)}")

    # ------------------------------------------------------------ infrastructure
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("\u2019", "'")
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
            print(f"[S21] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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
        if layer == "backdrop":
            lst = self.backdrops
        elif layer == "glow":
            lst = self.glows
        else:
            lst = self.annots
        if all(x is not obj for x in lst):
            lst.append(obj)
        return obj

    def _enforce_paint_order(self):
        for m in self.backdrops:
            m.set_z_index(Z_BACK, family=True)
        for m in self.glows:
            m.set_z_index(Z_GLOW, family=True)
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

    def _tile(self, m: int, state: str, size: float, pos):
        t = NumberTile(m, size=size, state=state)
        t.token_num = int(m)
        t.is_badge = False
        t.move_to(pos)
        self.layer[int(m)] = "base" if state == "base" else "exp"
        self.tokens[int(m)] = t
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
        expected = list(range(1, N3_NUMBERS + 1))
        missing = [n for n in expected if counts.get(n, 0) == 0]
        dup = {n: c for n, c in counts.items() if c > 1}
        extra = sorted(n for n in counts if n not in set(expected))
        if missing or dup or extra:
            raise AssertionError(
                f"live tile conservation failed at {tag}: missing={missing}, "
                f"duplicated={dup}, unexpected={extra}"
            )
        self.audit_log.append({"tag": tag, "count": N3_NUMBERS, "ok": True})
        print(f"[S21] tile OK ({tag}): {N3_NUMBERS} unique tokens | {self.ledger.summary()}")

    def _write_outputs(self, drift: float):
        out = {
            "ok": True,
            "scene": "S21",
            "n3": {
                "n": N3_N,
                "N": N3_NUMBERS,
                "bases": N3["bases"],
                "exponents": N3["exponents"],
                "exp_side": N3["exp_side"],
                "value": N3["lhs_value"],
            },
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
        tcheck = {
            "scene": "S21",
            "clock_s": round(self.clock, 4),
            "timeline_s": round(TOTAL, 4),
            "drift_s": round(drift, 4),
            "tolerance_s": 0.10,
            "ok": drift <= 0.10,
        }
        (HERE / "build/timing_check.json").write_text(json.dumps(tcheck, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("21  \u00b7  WHAT \"CHECKED BY A COMPUTER\" MEANS",
                               size=24, color=MUTED)
        self.chapter.move_to([-6.72, 3.62, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter)
        lean_pill = RoundedRectangle(
            width=1.45, height=0.52, corner_radius=0.26,
            stroke_color="#4C8DFF", stroke_width=2.0,
            fill_color="#141E2B", fill_opacity=1.0,
        )
        lean_txt = caption("Lean 4", size=24, color="#7FB2FF", weight="BOLD")
        lean_txt.move_to(lean_pill)
        self.lean_badge = VGroup(lean_pill, lean_txt).move_to([6.18, 3.60, 0.0])
        self._reg(self.lean_badge)
        self.add(self.chapter, self.lean_badge)

    # ------------------------------------------------------- 1. the Lean statement
    def _s_statement(self):
        # Card backdrop fades in on "What exactly did Lean check?"
        self.card = RoundedRectangle(
            width=CARD_W, height=CARD_H, corner_radius=0.16,
            stroke_color=HAIR, stroke_width=2.2,
            fill_color="#1F1F1F", fill_opacity=0.92,
        ).move_to(CARD_C)
        self._reg(self.card, "backdrop")

        # Shared ledger: six tokens 1..6, initially all on the board (row).
        self.ledger = TileLedger(range(1, N3_NUMBERS + 1))

        t_l1a = SEG["S21_L1a"]["start"]
        self._play_at(max(self._now() + 0.02, t_l1a + 0.02),
                      FadeIn(self.card, scale=0.985), run_time=0.45)

        # Four monospace lines (leading two spaces shown as an indent offset).
        line1 = Text(STATEMENT_LINES[0], font=MONO, font_size=CODE_FS,
                     color=INK, t2c={"def": GOLD, "Prop": TEAL})
        line2 = Text(STATEMENT_LINES[1].lstrip(" "), font=MONO,
                     font_size=CODE_FS, color=INK,
                     t2c={"Nat": TEAL, "Nonempty": BLUE, "Solution": TWOS})
        line3 = Text(THEOREM_LINE.split(" : ")[0] + " :", font=MONO,
                     font_size=CODE_FS, color=INK, t2c={"theorem": GOLD})
        line4 = Text(THEOREM_LINE.split(" : ")[1], font=MONO,
                     font_size=CODE_FS, color=INK)
        line1.move_to([CODE_X, CODE_YS[0], 0.0], aligned_edge=LEFT)
        line2.move_to([CODE_X + CODE_INDENT * self._cell_w(), CODE_YS[1], 0.0],
                      aligned_edge=LEFT)
        line3.move_to([CODE_X, CODE_YS[2], 0.0], aligned_edge=LEFT)
        line4.move_to([CODE_X + CODE_INDENT * self._cell_w(), CODE_YS[3], 0.0],
                      aligned_edge=LEFT)
        self.code_lines = [line1, line2, line3, line4]
        for ln in self.code_lines:
            self._reg(ln)

        t_l1b = SEG["S21_L1b"]["start"]
        self._wait_to(max(self._now() + 0.02, t_l1b + 0.05))
        for ln, rt in zip(self.code_lines, (0.40, 0.44, 0.34, 0.24)):
            self._play(AddTextLetterByLetter(ln, rate_func=linear), run_time=rt)

    def _cell_w(self) -> float:
        ref = Text("M" * 10, font=MONO, font_size=CODE_FS)
        return ref.width / 10.0

    def _substring_box(self, line: Text, start: int, end: int, color: str,
                       pad_r: float = 0.03):
        """Rounded highlight box around characters [start, end) of a code line."""
        cw = self._cell_w()
        # Line 2 starts at its rendered left edge; advance by monospace cells.
        x0 = line.get_left()[0]
        x1 = x0 + start * cw + 0.03
        x2 = x0 + end * cw - pad_r
        rect = RoundedRectangle(
            width=(x2 - x1) + 0.10, height=line.height + 0.20,
            corner_radius=0.09, stroke_color=color, stroke_width=2.6,
            fill_color=color, fill_opacity=0.10,
        )
        rect.move_to([(x1 + x2) / 2.0, line.get_center()[1], 0.0])
        return rect

    # ---------------------------------------------------- 2. the n = 3 witness
    def _s_witness(self):
        line2 = self.code_lines[1]
        raw = STATEMENT_LINES[1].lstrip(" ")
        a0 = raw.index("\u2200")
        a1 = raw.index("\u2192") + 1
        b0 = raw.index("Nonempty")
        b1 = len(raw)
        self.hi_quant = self._substring_box(line2, a0, a1, GOLD)
        self.hi_sol = self._substring_box(line2, b0, b1, BLUE, pad_r=-0.03)
        for g in (self.hi_quant, self.hi_sol):
            self._reg(g, "glow")

        # n = 3 label and caption.
        self.n3_label = MathTex("n", "=", "3", font_size=46)
        self.n3_label[0].set_color(BLUE)
        self.n3_label[1].set_color(MUTED)
        self.n3_label[2].set_color(GOLD)
        self.n3_label.move_to([N3_LABEL_X, ROW_Y, 0.0])
        self.case_cap = caption("a concrete case", size=22, color=MUTED)
        self.case_cap.move_to([N3_LABEL_X, ROW_Y + 0.62, 0.0])
        self._reg(self.n3_label)
        self._reg(self.case_cap)

        # Six tokens in solution-pair order (4,3 · 2,6 · 1,5 so each pair can
        # travel straight into its power slot); bases cool-blue, exponents gold.
        self.row_tiles = []
        for m in ROW_SEQ:
            state = "base" if m in N3["bases"] else "exponent"
            t = self._tile(m, state, ROW_TILE, [ROW_X_OF[m], ROW_Y, 0.0])
            self.role[m] = "base" if state == "base" else "exp"
            self.row_tiles.append(t)

        # L1c1 "For every n from three on,": highlight the quantifier; show n=3.
        t_c1 = SEG["S21_L1c1"]["start"]
        self._play_at(max(self._now() + 0.02, t_c1 + 0.03),
                      FadeIn(self.hi_quant),
                      self._bump(line2, 1.035),
                      FadeIn(self.n3_label, shift=RIGHT * 0.05),
                      FadeIn(self.case_cap, shift=UP * 0.03),
                      *[FadeIn(t, scale=0.9) for t in self.row_tiles],
                      run_time=0.55)
        self._audit("n = 3 row (for every n from three on)")

        # L1c2 "there's a way to use each number once": tick every tile.
        t_c2 = SEG["S21_L1c2"]["start"]
        t_each = self._cue("S21_L1c2", ["each"], 0.40)
        t_once = self._cue("S21_L1c2", ["once"], 0.72)
        dur = max(0.6, t_once - t_each)
        self.ticks = []
        for m in ROW_SEQ:
            cx = ROW_X_OF[m]
            tick = check_path(center=[cx, ROW_Y - 0.50, 0.0], scale=0.13,
                              color=GREEN, stroke_width=4.0)
            self._reg(tick)
            self.ticks.append(tick)
        self.row_note = caption("each number used once", size=28,
                                color=GREEN, weight="BOLD")
        self.row_note.move_to([0.0, -3.10, 0.0])
        self._reg(self.row_note)
        dur = max(0.45, min(0.70, t_once - t_each + 0.10))
        self._play_at(max(self._now() + 0.02, t_each - 0.04),
                      LaggedStart(*[Create(tick) for tick in self.ticks],
                                  lag_ratio=0.14),
                      FadeIn(self.row_note, shift=UP * 0.03),
                      run_time=dur)
        self._play_at(max(self._now() + 0.02, t_once - 0.04),
                      *[self._bump(t, 1.06) for t in self.row_tiles],
                      run_time=0.30)
        self._audit("each number ticked once")

        # L1c3 "and make the two products equal.": the six tokens physically
        # move into the n = 3 equation 4^3 = 2^6 * 1^5.
        t_c3 = SEG["S21_L1c3"]["start"]
        self.eq_objs = []
        self.eq_sign = MathTex("=", font_size=62, color=MUTED).move_to([X_EQ, EQ_Y, 0.0])
        self.eq_dot = MathTex("\\cdot", font_size=62, color=MUTED).move_to([X_DOT, EQ_Y, 0.0])
        self._reg(self.eq_sign)
        self._reg(self.eq_dot)
        self.eq_objs += [self.eq_sign, self.eq_dot]

        targets = {}
        eq_base_x = {b: x for (b, _e), x in zip(ROW_PAIRS, (X_B4, X_B2, X_B1))}
        for b in N3["bases"]:
            targets[b] = NumberTile(b, size=BASE_T, state="base").move_to(
                [eq_base_x[b], EQ_Y, 0.0])
        exp_targets = {}
        for exp, info in N3["exp_side"].items():
            e = int(exp)
            base = int(info["base"])
            side = info["side"]
            x = eq_base_x[base]
            exp_targets[e] = ExpBadge(str(e), side, EXP_T).move_to(
                [x + BADGE_DX, EQ_Y + BADGE_DY, 0.0])

        moves = []
        for b in N3["bases"]:
            moves.append(Transform(self.tokens[b], targets[b], path_arc=-0.08))
        for exp in N3["exp_side"]:
            e = int(exp)
            moves.append(Transform(self.tokens[e], exp_targets[e], path_arc=0.14))
        self._play_at(max(self._now() + 0.02, t_c3 + 0.04),
                      FadeOut(*self.ticks),
                      FadeOut(self.row_note),
                      *moves,
                      FadeIn(self.eq_sign),
                      FadeIn(self.eq_dot),
                      FadeIn(self.hi_sol),
                      run_time=0.62)
        for e, info in N3["exp_side"].items():
            e = int(e)
            base = int(info["base"])
            self.tokens[e].is_badge = True
            self.layer[e] = "exp"
            self.ledger.move(e, f"badge:{base}")
        self._audit("n = 3 equation 4^3 = 2^6 * 1^5")

        # "64 = 64 ✓" lands on the spoken word "equal".
        val = int(N3["lhs_value"])
        self.eq_val = VGroup(
            MathTex(str(val), "=", str(val), font_size=42),
            check_path(center=ORIGIN, scale=0.14, color=GREEN, stroke_width=4.0),
        )
        self.eq_val[0][0].set_color(BLUE)
        self.eq_val[0][1].set_color(MUTED)
        self.eq_val[0][2].set_color(RIGHT_C)
        self.eq_val[1].next_to(self.eq_val[0], RIGHT, buff=0.14)
        self.eq_val.move_to([0.0, VAL_Y, 0.0])
        self._reg(self.eq_val)
        t_eq = self._cue("S21_L1c3", ["equal"], 0.58)
        self._play_at(max(self._now() + 0.02, t_eq - 0.06),
                      FadeIn(self.eq_val, scale=0.9),
                      *[self._bump(self.tokens[int(exp)], 1.08)
                        for exp in N3["exp_side"]],
                      run_time=0.38)
        self.eq_objs.append(self.eq_val)

    # ---------------------------------------------- 3. kernel check and axioms
    def _s_kernel_axioms(self):
        seg = "S21_L1d1"
        t_k = self._cue(seg, ["kernel", "colonel"], 0.16)  # ASR hears "colonel"
        # kernel pill attached to the theorem line, right of the declaration.
        pill = RoundedRectangle(
            width=1.78, height=0.54, corner_radius=0.27,
            stroke_color=GREEN, stroke_width=2.2,
            fill_color="#17251B", fill_opacity=1.0,
        )
        tick = check_path(center=ORIGIN, scale=0.11, color=GREEN, stroke_width=3.8)
        ktxt = caption("kernel", size=24, color="#E6F4E6", weight="BOLD")
        inner = VGroup(tick, ktxt).arrange(RIGHT, buff=0.12)
        inner.move_to(pill)
        self.kernel_badge = VGroup(pill, inner).move_to([4.86, CODE_YS[2], 0.0])
        self._reg(self.kernel_badge)
        self._play_at(max(self._now() + 0.02, t_k - 0.05),
                      FadeIn(self.kernel_badge, scale=0.9),
                      *[self._bump(self.tokens[b], 1.05) for b in N3["bases"]],
                      run_time=0.40)

        # Axiom line below the card, on "checks".
        self.axioms_txt = Text(
            AXIOMS_LINE, font="Lato", font_size=30, color=INK,
            t2c={"axioms:": MUTED, "propext": GOLD, "Classical.choice": GOLD,
                 "Quot.sound": GOLD},
        ).move_to([0.0, AXIOM_Y, 0.0])
        self._reg(self.axioms_txt)
        t_checks = self._cue(seg, ["checks"], 0.26)
        self._play_at(max(self._now() + 0.02, t_checks - 0.05),
                      FadeIn(self.axioms_txt, shift=UP * 0.04),
                      run_time=0.45)
        self._audit("kernel check and axiom line")

        # "including the bounds we skipped over": audit count from the log.
        self.audit_txt = Text(
            f"{THEOREM_COUNT} theorems audited \u00b7 all within these axioms",
            font="Lato", font_size=28, color=MUTED, t2c={str(THEOREM_COUNT): GOLD},
        ).move_to([0.0, AUDIT_Y, 0.0])
        self._reg(self.audit_txt)
        t_bounds = self._cue("S21_L1d2", ["bounds"], 0.30)
        self._play_at(max(self._now() + 0.02, t_bounds - 0.06),
                      FadeIn(self.audit_txt, shift=UP * 0.03),
                      *[self._bump(g, 1.04) for g in (self.hi_quant, self.hi_sol)],
                      run_time=0.38)
        self._audit("bounds audit line")

    # ------------------------------------------------- 4. script <-> Lean map
    def _s_map(self):
        # Final tableau audit before the witness leaves the frame.
        self._audit("final tableau")
        t2a = SEG["S21_L2a"]["start"]
        witness_objs = [self.n3_label, self.case_cap] + list(self.tokens.values()) + \
            list(self.eq_objs)
        self._play_at(max(self._now() + 0.02, t2a + 0.02),
                      *[FadeOut(o) for o in witness_objs],
                      run_time=0.42)

        # LEAN_MAP caption panel.
        self.map_panel = RoundedRectangle(
            width=MAP_PANEL_W, height=MAP_PANEL_H, corner_radius=0.18,
            stroke_color=HAIR, stroke_width=2.0,
            fill_color="#1F1F1F", fill_opacity=0.92,
        ).move_to(MAP_PANEL_C)
        self._reg(self.map_panel, "backdrop")

        # caption "script ↔ Lean map: LEAN_MAP.md" split into label + file name
        # from the data file (never typed in by hand).
        left_txt = caption(MAP_LABEL, size=40, color=INK)
        right_txt = caption(MAP_FILE, size=40, color=GOLD, weight="BOLD")
        if "".join(f"{left_txt.text} {right_txt.text}".split()) != "".join(MAP_CAPTION.split()):
            raise SystemExit("LEAN_MAP caption pieces do not reconstruct the caption")
        self.map_title = VGroup(left_txt, right_txt).arrange(RIGHT, buff=0.40)
        self.map_title.move_to([0.0, MAP_TITLE_Y, 0.0])
        self.map_fname = right_txt
        self._reg(left_txt)
        self._reg(right_txt)

        self.map_pill = RoundedRectangle(
            width=right_txt.width + 0.44, height=right_txt.height + 0.38,
            corner_radius=0.12, stroke_color=GOLD, stroke_width=2.2,
            fill_color=GOLD, fill_opacity=0.08,
        ).move_to(right_txt)
        self._reg(self.map_pill, "glow")

        self.map_sub = caption(
            "the scene notes point to the corresponding mathematics",
            size=27, color=MUTED)
        self.map_sub.move_to([0.0, MAP_SUB_Y, 0.0])
        self._reg(self.map_sub)

        self._play_at(max(self._now() + 0.02, t2a + 0.42),
                      FadeIn(self.map_panel, scale=0.985),
                      FadeIn(self.map_pill),
                      FadeIn(self.map_title, shift=UP * 0.04),
                      run_time=0.50)

        t2b = self._cue("S21_L2b", ["particular"], 0.52)
        self._play_at(max(self._now() + 0.02, t2b - 0.08),
                      self.map_pill.animate.set_stroke(width=3.2, opacity=1.0),
                      self._bump(self.map_fname, 1.08),
                      run_time=0.38)

        t2c = self._cue("S21_L2c", ["notes"], 0.16)
        self._play_at(max(self._now() + 0.02, t2c - 0.05),
                      FadeIn(self.map_sub, shift=UP * 0.03),
                      run_time=0.40)

        # hold, then gentle fade
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.65))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.60)
        self._wait_to(TOTAL)
