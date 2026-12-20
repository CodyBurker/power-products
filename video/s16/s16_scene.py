#!/usr/bin/env python3
"""S16 preview: "Fixed sides: plus, minus, minus, plus" (revised 22-scene script).

Follows the seven revised S16 rows of research/beautiful/EXPLAINER_SCRIPT.md
(16:33-17:59), beat by beat:

  1. the "3 BALANCE" job box from S07 enlarges;
  2. the six triple meters all read Delta = 12; signs + - + - + - fill their
     slots and the running sums 12, 0, 12, 0, 12, 0 appear; "the sixes too";
  3. four generic five meters "A", "A - 2", "A - 4", "A - 6" with empty sign
     slots (badge ILLUSTRATION) hold for the scripted 6 s pause;
  4. signs fill + - - +; the expression A - (A - 2) - (A - 4) + (A - 6)
     appears, its four A's are struck out, leaving +2 + 4 - 6 = 0 and the
     caption "+ - - + kills any arithmetic progression";
  5. on the n = 48 board the triple row (still the SAME physical meter tokens)
     squeezes up; the coins (torque-zero order) join it; most meters grey out
     while the leftover five, six, domino quad and crumbs stay lit;
  6. n = 48 values fill the four lit meters: -11, +164, -34, +26 -> R_0 = 145;
  7. caption "magnitude of leftover <= a constant x n".

All integers are loaded from data/s16_data.json, which make_data.py computes
from the verified Lean literal research/beautiful/explainer/data_n48.json.
Every number 1..96 is accounted for once in the shared
video/tile_invariants.TileLedger (48 bases on the board, 48 exponents in the
six exponent families of the n=48 rule); the scene writes build/tile_audit.json
and also audits its live visual tokens (meters and sign slots) for uniqueness.
The six L2 triple meter cards are the very same mobjects that grey out in L5
and read their values in L6; the five-panel meters are illustration meters and
fade out when the real n=48 board arrives.  Paint order is enforced
explicitly with z_index on every frame.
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
    SILVER, SLATE, TWOS, PURPLE, BROWN, MeterCard, check_path, caption,
)
from tile_invariants import TileConservationError, TileLedger  # noqa: E402

TIMING_PATH = Path(os.environ.get("S16_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s16/build_audio.py` first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

DATA_PATH = HERE / "data/s16_data.json"
DATA = json.loads(DATA_PATH.read_text())
N = int(DATA["n"])
NN = int(DATA["N"])
if (N, NN) != (48, 96):
    raise SystemExit("S16 expects the n = 48 board (1..96)")
LAYOUT = DATA["layout"]
T = int(LAYOUT["T"])
F = int(LAYOUT["F"])
H = int(LAYOUT["H"])
DELTA = int(LAYOUT["Delta"])
if T != int(DATA["triples"]["count"]) or T <= 0:
    raise SystemExit("triple count disagrees with layout T")
if DATA["triples"]["running"] != [DELTA, 0] * (T // 2) + ([DELTA] if T % 2 else []):
    raise SystemExit(f"unexpected triple running sums: {DATA['triples']['running']}")
FIVE = DATA["five_family"]
if FIVE["terms"] != ["A", "A - 2", "A - 4", "A - 6"]:
    raise SystemExit(f"unexpected five terms: {FIVE['terms']}")
if FIVE["signs"] != ["+", "-", "-", "+"]:
    raise SystemExit(f"unexpected five signs: {FIVE['signs']}")
if FIVE["residual"] != 0 or FIVE["strike_terms"][-1] + sum(FIVE["strike_terms"][:-1]) != 0:
    raise SystemExit("five cancellation does not close to zero")
LEFTOVERS = DATA["leftovers"]
LEFTOVER_VALUES = [int(LEFTOVERS["five"]["torque"]), int(LEFTOVERS["six"]["torque"]),
                   int(LEFTOVERS["domino_quad"]["torque"]), int(LEFTOVERS["crumbs"]["torque"])]
if LEFTOVER_VALUES != [int(x) for x in DATA["visual"]["leftover_values"]]:
    raise SystemExit("leftover values disagree with visual table")
if sum(LEFTOVER_VALUES) != int(LEFTOVERS["sum"]) or int(LEFTOVERS["sum"]) != int(DATA["rule"]["R0"]):
    raise SystemExit("leftover sum disagrees with R0")
COIN_COUNT = int(LEFTOVERS["coins"]["count"])
if COIN_COUNT != int(DATA["visual"]["coin_count"]) or COIN_COUNT <= 0:
    raise SystemExit("unexpected coin count")
FAMILIES = DATA["families"]
if sorted(DATA["bases"] + DATA["exponents"]) != list(range(1, NN + 1)):
    raise SystemExit("tokens are not a permutation of 1..96")
_flat = [x for vals in FAMILIES.values() for x in vals]
if sorted(_flat) != sorted(DATA["exponents"]):
    raise SystemExit("family partition disagrees with exponent set")

# ---- geometry ----------------------------------------------------------------
TRIPLE_XS = [-5.375 + i * 2.15 for i in range(T)]
TRIPLE_CARD_Y = 1.88
TRIPLE_SLOT_Y = 2.60
TRIPLE_SUM_Y = 1.12
TRIPLE_BRACKET_Y = 0.82
TRIPLE_CAP_Y = 3.10

COMPACT_X0 = -5.66
COMPACT_PITCH = 1.34
COMPACT_CARD_Y = 1.45
COMPACT_SLOT_Y = 2.02
COMPACT_SCALE = 0.80
COIN_XS = [2.55 + i * 1.25 for i in range(COIN_COUNT)]

FIVE_XS = [-4.65, -1.55, 1.55, 4.65]
FIVE_CARD_Y = -1.10
FIVE_SLOT_Y = -0.20
FIVE_EQ_Y = -2.15
FIVE_RESULT_Y = -2.75
FIVE_CAP_Y = -3.35

LEFT_XS = [-4.65, -1.55, 1.55, 4.65]
LEFT_CARD_Y = -1.05
LEFT_CARD_W = 2.40
LEFT_CARD_H = 1.75
LEFT_SUM_Y = -2.40
R0_Y = -3.12
BOUND_Y = 3.00

Z_BACK = -4.0
Z_GHOST = -2.5
Z_CARD = -1.0
Z_METER = 0.0
Z_SIGN = 0.6
Z_ANNOT = 1.2
Z_BADGE = 1.6


def signed_tex(v: int) -> str:
    return f"+{v}" if v > 0 else str(v)


class SignSlot(VGroup):
    """A physical sign slot: a dashed outline plus one hidden + or - glyph."""

    def __init__(self, sign: str, size: float = 0.44, **kwargs):
        super().__init__(**kwargs)
        color = BLUE if sign == "+" else RIGHT_C
        self.sign = sign
        self.size = size
        box = RoundedRectangle(
            width=size, height=size, corner_radius=0.10 * size,
            stroke_color=MUTED, stroke_width=1.8, fill_opacity=0.0,
        )
        self.box = DashedVMobject(box, num_dashes=12, dashed_ratio=0.55)
        self.box.set_stroke(opacity=0.55)
        self.glyph = MathTex(sign, font_size=42 * (size / 0.44), color=color)
        self.glyph.move_to(self.box)
        self.glyph.set_opacity(0.0)
        self.add(self.box, self.glyph)

    def reveal(self):
        return self.glyph.animate.set_opacity(1.0)


class FamilyMeter(VGroup):
    """A lit n = 48 leftover-family meter with a placeholder/value readout."""

    def __init__(self, label: str, color: str, sub: str,
                 width: float = 2.40, height: float = 1.75, **kwargs):
        super().__init__(**kwargs)
        self.label_text = label
        self.color = color
        self.box = RoundedRectangle(
            width=width, height=height, corner_radius=0.18,
            stroke_color=color, stroke_width=2.4,
            fill_color="#1F1F1F", fill_opacity=0.92,
        )
        self.title = caption(label, size=26, color=color, weight="BOLD")
        self.title.move_to([0.0, 0.62, 0.0])
        c = np.array([0.0, 0.20, 0.0])
        r = 0.22
        a0, da = np.pi / 6.0, 2.0 * np.pi / 3.0
        self.arc = Arc(radius=r, start_angle=a0, angle=da,
                       color=color, stroke_width=2.0, stroke_opacity=0.85)
        self.arc.shift(c)
        self.ticks = VGroup()
        for i in range(3):
            a = a0 + da * (i / 2.0)
            p0 = c + np.array([np.cos(a) * (r - 0.035), np.sin(a) * (r - 0.035), 0.0])
            p1 = c + np.array([np.cos(a) * (r + 0.035), np.sin(a) * (r + 0.035), 0.0])
            self.ticks.add(Line(p0, p1, color=color, stroke_width=1.5, stroke_opacity=0.7))
        ang = a0 + da * 0.62
        self.needle = Line(c, c + np.array([np.cos(ang), np.sin(ang), 0.0]) * (r * 0.72),
                           color=GOLD, stroke_width=2.4)
        self.value = MathTex("?", font_size=44, color=MUTED)
        self.value.move_to([0.0, -0.32, 0.0])
        self.sub = caption(sub, size=17, color=MUTED)
        self.sub.move_to([0.0, -0.68, 0.0])
        self.add(self.box, self.title, self.arc, self.ticks, self.needle,
                 self.value, self.sub)


class S16Preview(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.audit_log = []
        self._z_entries = []
        self.token_mobs = {}
        self.ledger = TileLedger(range(1, NN + 1))
        for fam, nums in FAMILIES.items():
            for x in nums:
                self.ledger.move(x, f"ladder:{fam}")
        self.ledger.check()
        self.add_updater(lambda _dt: self._enforce_paint_order())

        self._header()
        self._s_l1()
        self._s_l2()
        self._s_l5_l7()

        drift = self.clock - TOTAL
        timing_check = {"clock": round(self.clock, 4), "total": round(TOTAL, 4),
                       "drift": round(drift, 4)}
        if abs(drift) > 0.15:
            print(f"[S16] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S16] timing check OK: scene {self.clock:.3f}s, timeline={TOTAL:.3f}s "
                  f"(drift {drift:+.3f}s)")
        self._write_audit(timing_check)
        print(f"[S16] tile conservation checks passed: {len(self.audit_log)}")

    # ------------------------------------------------------------ infrastructure
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

    def _cue(self, seg_id: str, tokens, frac: float = 0.5, occ: int = 0) -> float:
        if isinstance(tokens, str):
            tokens = [tokens]
        wanted = {self._norm(t) for t in tokens}
        seg = SEG[seg_id]
        hits = [w for w in TIMING.get("word_times", {}).get(seg_id, [])
                if self._norm(w["w"]) in wanted]
        if len(hits) > occ:
            return float(seg["start"]) + float(hits[occ]["start"])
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
            print(f"[S16] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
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

    def _enforce_paint_order(self):
        for obj, z in self._z_entries:
            obj.set_z_index(z, family=False)

    def _reg(self, *objs, layer: str = "annot"):
        z = {
            "backdrop": Z_BACK, "ghost": Z_GHOST, "card": Z_CARD,
            "meter": Z_METER, "sign": Z_SIGN, "sign_glyph": Z_SIGN + 0.15,
            "annot": Z_ANNOT, "badge": Z_BADGE,
        }[layer]
        for obj in objs:
            obj.set_z_index(z, family=True)
            self._z_entries.append((obj, z))
        return objs[0] if len(objs) == 1 else objs

    def _token(self, mobj, token_id: str, layer: str = "meter"):
        mobj.token_id = token_id
        self.token_mobs[token_id] = mobj
        self._reg(mobj, layer=layer)
        return mobj

    def _audit(self, tag: str, expected_tokens=None):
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
            tid = getattr(mob, "token_id", None)
            if tid is not None:
                counts[tid] += 1
            for sm in getattr(mob, "submobjects", ()):
                walk(sm)

        for mob in self.mobjects:
            walk(mob)
        dup = {t: c for t, c in counts.items() if c > 1}
        expected = list(expected_tokens or [])
        missing = [t for t in expected if counts.get(t, 0) == 0]
        if dup or missing:
            raise AssertionError(
                f"live token audit failed at {tag}: duplicated={dup}, missing={missing}, "
                f"live={sorted(counts)}"
            )
        self.audit_log.append({
            "tag": tag, "ok": True, "ledger_tokens": len(self.ledger.expected),
            "live_tokens": sum(counts.values()), "expected": len(expected),
        })
        print(f"[S16] audit OK ({tag}): {sum(counts.values())} live tokens unique, "
              f"ledger {len(self.ledger.expected)} tokens")

    def _write_audit(self, timing_check: dict):
        by_loc = self.ledger.by_location()
        roles = {
            "base": sorted(int(k) for k in DATA["bases"]),
            "exp": sorted(int(k) for k in DATA["exponents"]),
        }
        out = {
            "ok": True,
            "scene": "S16",
            "n": N,
            "N": NN,
            "timing": timing_check,
            "checks": self.audit_log,
            "check_count": len(self.audit_log),
            "by_location": by_loc,
            "ledger_summary": self.ledger.summary(),
            "roles": roles,
            "families": FAMILIES,
            "visual_tokens": sorted(self.token_mobs),
            "display_values": {
                "triple_torque": DELTA,
                "triple_running": DATA["triples"]["running"],
                "five_terms": FIVE["terms"],
                "five_signs": FIVE["signs"],
                "five_strike_terms": FIVE["strike_terms"],
                "leftover_values": LEFTOVER_VALUES,
                "R0": int(DATA["rule"]["R0"]),
            },
        }
        (HERE / "build").mkdir(parents=True, exist_ok=True)
        (HERE / "build/tile_audit.json").write_text(json.dumps(out, indent=2) + "\n")

    # ------------------------------------------------------------------- header
    def _header(self):
        self.chapter = caption("16  ·  FIXED SIDES: PLUS, MINUS, MINUS, PLUS",
                               size=25, color=MUTED)
        self.chapter.move_to([-6.55, 3.68, 0.0], aligned_edge=LEFT)
        self._reg(self.chapter, layer="annot")
        self.add(self.chapter)

    # ---------------------------------------------- 1. L1: BALANCE box enlarges
    def _s_l1(self):
        self.box_rect = RoundedRectangle(
            width=4.20, height=1.15, corner_radius=0.20,
            stroke_color=GREEN, stroke_width=2.6,
            fill_color="#18251C", fill_opacity=0.92,
        )
        self.box_main = caption("3  BALANCE", size=36, color=GREEN, weight="BOLD")
        self.box_main.move_to([0.0, 0.20, 0.0])
        self.box_sub = caption("choose each facing; torques cancel", size=19, color=INK)
        self.box_sub.move_to([0.0, -0.28, 0.0])
        self.balance_box = VGroup(self.box_rect, self.box_main, self.box_sub)
        self.balance_box.move_to([0.0, 0.35, 0.0])
        self.balance_box.scale(0.72)
        self._reg(self.box_rect, layer="backdrop")
        self._reg(self.box_main, self.box_sub, layer="annot")
        self._reg(self.balance_box, layer="annot")
        self._token(self.balance_box, "box:balance", layer="annot")
        self._play(FadeIn(self.balance_box, scale=0.95), run_time=0.45)
        self._audit("open: BALANCE box", ["box:balance"])

        t1a = SEG["S16_L1a"]["start"]
        self._play_at(t1a, self.balance_box.animate.scale(1.35 / 0.72).move_to([0.0, 1.05, 0.0]),
                      run_time=0.70)
        t1b = SEG["S16_L1b"]["start"]
        self._play_at(t1b, self._bump(self.box_sub, 1.12), self._bump(self.box_main, 1.05),
                      run_time=0.40)
        t1c = SEG["S16_L1c"]["start"]
        self._play_at(max(self._now() + 0.02, t1c + 0.05),
                      self._bump(self.balance_box, 1.06),
                      run_time=0.45)
        self._audit("L1: BALANCE box enlarged", ["box:balance"])

    # ------------------------------------- 2. L2: triple meters, signs, running
    def _s_l2(self):
        self.triple_cards = []
        self.triple_slots = []
        self.triple_sums = []
        triple_signs = DATA["triples"]["signs"]
        if len(triple_signs) != T:
            raise SystemExit("triple sign count mismatch")
        for i in range(T):
            x = TRIPLE_XS[i]
            card = MeterCard(str(DELTA), GREEN, width=1.35, height=0.82)
            card.move_to([x, TRIPLE_CARD_Y, 0])
            self._token(card, f"meter:triple:{i}", layer="meter")
            self.triple_cards.append(card)

            slot = SignSlot(triple_signs[i], size=0.44)
            slot.move_to([x, TRIPLE_SLOT_Y, 0])
            self._token(slot, f"sign:triple:{i}", layer="sign")
            self._reg(slot.glyph, layer="sign_glyph")
            self.triple_slots.append(slot)

            rs = MathTex(str(DATA["triples"]["running"][i]),
                         font_size=32, color=GREEN if DATA["triples"]["running"][i] == 0 else GOLD)
            rs.move_to([x, TRIPLE_SUM_Y, 0])
            rs.set_opacity(0.0)
            self._token(rs, f"runsum:triple:{i}", layer="annot")
            self.triple_sums.append(rs)

        self.triple_cap = caption(DATA["captions"]["triple_row"], size=26, color=GREEN,
                                  weight="BOLD")
        self.triple_cap.move_to([0.0, TRIPLE_CAP_Y, 0])
        self._reg(self.triple_cap, layer="annot")
        self.sum_label = caption("running sum", size=16, color=MUTED).rotate(PI / 2)
        self.sum_label.move_to([-6.58, TRIPLE_SUM_Y, 0])
        self._reg(self.sum_label, layer="annot")

        # pair brackets under the running sums
        self.pair_brackets = []
        for p in range(T // 2):
            cx = (TRIPLE_XS[2 * p] + TRIPLE_XS[2 * p + 1]) / 2
            br = VGroup(
                Line([cx - 0.48, TRIPLE_BRACKET_Y, 0], [cx + 0.48, TRIPLE_BRACKET_Y, 0],
                     stroke_color=GREEN, stroke_width=2.0),
                Line([cx - 0.48, TRIPLE_BRACKET_Y, 0], [cx - 0.48, TRIPLE_BRACKET_Y - 0.12, 0],
                     stroke_color=GREEN, stroke_width=2.0),
                Line([cx + 0.48, TRIPLE_BRACKET_Y, 0], [cx + 0.48, TRIPLE_BRACKET_Y - 0.12, 0],
                     stroke_color=GREEN, stroke_width=2.0),
            )
            br.set_stroke(opacity=0.65)
            self._reg(br, layer="annot")
            self.pair_brackets.append(br)

        self.sixes_cap = caption("the sixes too: equal torques, alternate in pairs",
                                 size=24, color=GOLD, weight="BOLD")
        self.sixes_cap.move_to([0.0, 0.48, 0])
        self._reg(self.sixes_cap, layer="annot")

        # L2a: all six meters appear, empty sign slots, same reading 12.
        t2a = SEG["S16_L2a"]["start"]
        self._play_at(max(self._now() + 0.02, t2a + 0.02),
                      FadeOut(self.balance_box),
                      FadeIn(self.triple_cap, shift=UP * 0.04),
                      FadeIn(self.sum_label),
                      *[FadeIn(c, scale=0.9) for c in self.triple_cards],
                      *[FadeIn(s) for s in self.triple_slots],
                      run_time=0.42)
        # running sums are tokens already in the ledger; keep them in the scene at opacity 0
        for rs in self.triple_sums:
            if rs not in self.mobjects:
                self.add(rs)
        t_torq = self._cue("S16_L2a", ["torque"], 0.70)
        self._play_at(max(self._now() + 0.02, t_torq - 0.05),
                      *[self._bump(c, 1.08) for c in self.triple_cards],
                      run_time=0.34)
        self._audit("L2a: six triple meters 12 each",
                    [f"meter:triple:{i}" for i in range(T)] +
                    [f"sign:triple:{i}" for i in range(T)] +
                    [f"runsum:triple:{i}" for i in range(T)])

        # L2b: signs fill + - + - + - and the running sums appear.
        seg = "S16_L2b"
        t_plus = self._cue(seg, ["plus"], 0.30)
        for i in range(T):
            when = max(self._now() + 0.01, t_plus + i * 0.31)
            self._play_at(when,
                          self.triple_slots[i].reveal(),
                          self.triple_sums[i].animate.set_opacity(1.0),
                          self._bump(self.triple_cards[i], 1.07),
                          run_time=0.18)

        # L2c: they cancel in pairs -> brackets and zero sums pulse.
        t2c = SEG["S16_L2c"]["start"]
        self._play_at(max(self._now() + 0.02, t2c + 0.03),
                      *[Create(br) for br in self.pair_brackets],
                      *[self._bump(self.triple_sums[i], 1.22) for i in range(1, T, 2)],
                      run_time=0.34)

        # L2d: the sixes too
        t2d = SEG["S16_L2d"]["start"]
        self._play_at(max(self._now() + 0.02, t2d + 0.03),
                      FadeIn(self.sixes_cap, shift=UP * 0.03),
                      *[self._bump(s, 1.10) for s in self.triple_slots],
                      run_time=0.32)
        self._audit("L2: triple signs + - + - + - and running sums 12,0,12,0,12,0",
                    [f"meter:triple:{i}" for i in range(T)] +
                    [f"sign:triple:{i}" for i in range(T)] +
                    [f"runsum:triple:{i}" for i in range(T)])

        self._s_l3_l4()

    # ------------------------------ 3-4. L3-L4: generic five meters and + - - +
    def _s_l3_l4(self):
        terms = FIVE["terms"]
        signs = FIVE["signs"]
        if len(terms) != 4 or len(signs) != 4:
            raise SystemExit("five panel needs four terms and four signs")

        t3a = SEG["S16_L3a"]["start"]
        self._play_at(max(self._now() + 0.02, t3a - 0.03),
                      FadeOut(self.sixes_cap), run_time=0.28)

        # badge
        self.ill_pill = RoundedRectangle(
            width=2.05, height=0.44, corner_radius=0.22,
            stroke_color=PURPLE, stroke_width=1.8,
            fill_color="#2A2131", fill_opacity=0.95,
        ).move_to([0.0, FIVE_SLOT_Y, 0])
        self.ill_txt = caption(DATA["captions"]["illustration"], size=17,
                               color=PURPLE, weight="BOLD")
        self.ill_txt.move_to(self.ill_pill)
        self.ill_group = VGroup(self.ill_pill, self.ill_txt)
        self._reg(self.ill_pill, layer="backdrop")
        self._reg(self.ill_txt, layer="badge")
        self._token(self.ill_group, "badge:illustration", layer="badge")

        self.five_cards = []
        self.five_slots = []
        for i, (x, lab) in enumerate(zip(FIVE_XS, terms)):
            mc = MeterCard(lab, GOLD, width=2.30, height=1.15)
            mc.move_to([x, FIVE_CARD_Y, 0])
            self._token(mc, f"meter:five_gen:{i}", layer="meter")
            self.five_cards.append(mc)
            sl = SignSlot(signs[i], size=0.44)
            sl.move_to([x, FIVE_SLOT_Y, 0])
            self._token(sl, f"sign:five_gen:{i}", layer="sign")
            self._reg(sl.glyph, layer="sign_glyph")
            self.five_slots.append(sl)

        self.five_steps = []
        for p in range(3):
            mx = (FIVE_XS[p] + FIVE_XS[p + 1]) / 2
            lab = MathTex(f"-{FIVE['step_abs']}", font_size=24, color=GOLD)
            lab.move_to([mx, FIVE_CARD_Y, 0])
            self._reg(lab, layer="annot")
            self.five_steps.append(lab)

        t_five = self._cue("S16_L3a", ["fives"], 0.10)
        self._play_at(max(self._now() + 0.02, t_five - 0.06),
                      FadeIn(self.ill_group, scale=0.9),
                      *[FadeIn(c, scale=0.9) for c in self.five_cards],
                      *[FadeIn(s) for s in self.five_slots],
                      run_time=0.40)
        t_down = self._cue("S16_L3a", ["down"], 0.62)
        self._play_at(max(self._now() + 0.02, t_down - 0.05),
                      *[FadeIn(s, scale=0.8) for s in self.five_steps],
                      *[self._bump(c, 1.05) for c in self.five_cards],
                      run_time=0.34)

        # L3b: Say A, A minus two, A minus four, A minus six -> bump each meter
        seg = "S16_L3b"
        cues = [
            self._cue(seg, ["say"], 0.02),
            self._cue(seg, ["two", "2"], 0.26),
            self._cue(seg, ["four", "4"], 0.55),
            self._cue(seg, ["six", "6"], 0.82),
        ]
        for i, t in enumerate(cues):
            self._play_at(max(self._now() + 0.02, t),
                          self._bump(self.five_cards[i], 1.10),
                          self._bump(self.five_cards[i].label, 1.08),
                          run_time=0.26)
        self._audit("L3: four five meters A..A-6 with empty sign slots",
                    [f"meter:triple:{i}" for i in range(T)] +
                    [f"sign:triple:{i}" for i in range(T)] +
                    [f"runsum:triple:{i}" for i in range(T)] +
                    [f"meter:five_gen:{i}" for i in range(4)] +
                    [f"sign:five_gen:{i}" for i in range(4)] +
                    ["badge:illustration"])

        # (the 6 s pause after L3c is pure silence: _wait_to L4a via _play_at)
        t4a = SEG["S16_L4a"]["start"]
        t_outer = self._cue("S16_L4a", ["outer"], 0.14)
        t_inner = self._cue("S16_L4a", ["inner"], 0.66)
        self._play_at(max(self._now() + 0.02, t_outer - 0.04),
                      self.five_slots[0].reveal(), self.five_slots[3].reveal(),
                      self._bump(self.five_cards[0], 1.06),
                      self._bump(self.five_cards[3], 1.06),
                      run_time=0.28)
        self._play_at(max(self._now() + 0.02, t_inner - 0.04),
                      self.five_slots[1].reveal(), self.five_slots[2].reveal(),
                      self._bump(self.five_cards[1], 1.06),
                      self._bump(self.five_cards[2], 1.06),
                      run_time=0.28)

        # equation pieces A - (A - 2) - (A - 4) + (A - 6), generated from data
        eq_pieces_src = []
        for i, (term, sg) in enumerate(zip(terms, signs)):
            if i == 0:
                eq_pieces_src.append("A")
            else:
                sign = "-" if sg == "-" else "+"
                inner = term.replace(" ", "")
                eq_pieces_src.append(f"{sign}(")
                eq_pieces_src.append("A")
                eq_pieces_src.append(inner[1:] + ")")
        self.eq_parts = [MathTex(src, font_size=42, color=INK) for src in eq_pieces_src]
        self.eq_group = VGroup(*self.eq_parts).arrange(RIGHT, buff=0.09)
        self.eq_group.move_to([0.0, FIVE_EQ_Y, 0])
        self._reg(*self.eq_parts, layer="annot")
        self.eq_a_parts = [p for p, src in zip(self.eq_parts, eq_pieces_src) if src == "A"]
        if len(self.eq_a_parts) != 4:
            raise SystemExit("expression does not have four A's")

        t4b = SEG["S16_L4b"]["start"]
        self._play_at(max(self._now() + 0.02, t4b + 0.05),
                      FadeIn(self.eq_group, shift=UP * 0.04),
                      run_time=0.40)

        # L4c: strike the four A's; show +2 + 4 - 6 = 0 and the caption
        self.strikes = []
        for a in self.eq_a_parts:
            p0 = a.get_corner(DL) + np.array([-0.05, -0.05, 0])
            p1 = a.get_corner(UR) + np.array([0.05, 0.05, 0])
            st = Line(p0, p1, stroke_color=RED, stroke_width=3.4)
            self._reg(st, layer="annot")
            self.strikes.append(st)

        res_pieces = []
        for v in FIVE["strike_terms"]:
            res_pieces.append(MathTex(("+" if v > 0 else "-") + str(abs(v)),
                                      font_size=42, color=GREEN))
        for txt in ("=", "0"):
            res_pieces.append(MathTex(txt, font_size=42, color=GREEN))
        self.result_group = VGroup(*res_pieces).arrange(RIGHT, buff=0.22)
        self.result_group.move_to([0.0, FIVE_RESULT_Y, 0])
        self._reg(*res_pieces, layer="annot")

        self.five_caption = caption(DATA["captions"]["five_caption"], size=28,
                                    color=GOLD, weight="BOLD")
        self.five_caption.move_to([0.0, FIVE_CAP_Y, 0])
        self._reg(self.five_caption, layer="annot")

        t4c = SEG["S16_L4c"]["start"]
        t_even = self._cue("S16_L4c", ["evenly"], 0.18)
        for i, st in enumerate(self.strikes):
            when = max(self._now() + 0.01, t_even - 0.02 + i * 0.12)
            self._play_at(when,
                          Create(st),
                          self.eq_a_parts[i].animate.set_opacity(0.35),
                          run_time=0.20)
        t_sums = self._cue("S16_L4c", ["sums"], 0.66)
        self._play_at(max(self._now() + 0.02, t_sums - 0.04),
                      FadeIn(self.result_group, scale=0.9),
                      run_time=0.32)
        t_agree = self._cue("S16_L4c", ["agree"], 0.82)
        self._play_at(max(self._now() + 0.02, t_agree - 0.04),
                      FadeIn(self.five_caption, shift=UP * 0.04),
                      self._bump(self.result_group, 1.08),
                      run_time=0.34)
        self._audit("L4: + - - + signs, expression, struck A's, result 0",
                    [f"meter:triple:{i}" for i in range(T)] +
                    [f"sign:triple:{i}" for i in range(T)] +
                    [f"runsum:triple:{i}" for i in range(T)] +
                    [f"meter:five_gen:{i}" for i in range(4)] +
                    [f"sign:five_gen:{i}" for i in range(4)] +
                    ["badge:illustration"])

    # ------------------------------------- 5-7. L5-L7: board, leftovers, R0, bound
    def _s_l5_l7(self):
        t5a = SEG["S16_L5a"]["start"]

        # Clear the illustration panel, keep the six triple meter tokens and
        # physically move/shrink them into the compact top band.
        five_objs = [*self.five_cards, *self.five_slots, *self.five_steps,
                     self.ill_group, self.eq_group, *self.strikes,
                     self.result_group, self.five_caption]
        compact_xs = [COMPACT_X0 + i * COMPACT_PITCH for i in range(T)]
        self._play_at(max(self._now() + 0.02, t5a - 0.04),
                      *[FadeOut(o) for o in five_objs],
                      *[FadeOut(s) for s in self.triple_sums],
                      FadeOut(self.sum_label),
                      *[FadeOut(br) for br in self.pair_brackets],
                      *[c.animate.scale(COMPACT_SCALE).move_to([compact_xs[i], COMPACT_CARD_Y, 0])
                        for i, c in enumerate(self.triple_cards)],
                      *[s.animate.scale(0.82).move_to([compact_xs[i], COMPACT_SLOT_Y, 0])
                        for i, s in enumerate(self.triple_slots)],
                      self.triple_cap.animate.move_to(
                          [(compact_xs[0] + compact_xs[-1]) / 2, 2.50, 0]),
                      run_time=0.62)

        # coins: three torque-zero meters (n = 48 has COIN_COUNT coin blocks)
        self.coin_cards = []
        for j in range(COIN_COUNT):
            cc = MeterCard(str(LEFTOVERS["coins"]["torques"][j]), SILVER,
                           width=0.95, height=0.72)
            cc.move_to([COIN_XS[j], COMPACT_CARD_Y, 0])
            self._token(cc, f"meter:coin:{j}", layer="meter")
            self.coin_cards.append(cc)
        self.coin_cap = caption(f"{COIN_COUNT} coins · torque 0", size=19, color=SILVER)
        self.coin_cap.move_to([np.mean(COIN_XS), 0.90, 0])
        self._reg(self.coin_cap, layer="annot")
        t_coins = self._cue("S16_L5a", ["coins"], 0.05)
        self._play_at(max(self._now() + 0.02, t_coins + 0.02),
                      *[FadeIn(cc, scale=0.9) for cc in self.coin_cards],
                      FadeIn(self.coin_cap, shift=UP * 0.03),
                      run_time=0.34)
        t_zero = self._cue("S16_L5a", ["zero"], 0.62)
        self._play_at(max(self._now() + 0.02, t_zero - 0.05),
                      *[self._bump(cc, 1.10) for cc in self.coin_cards],
                      self._bump(self.coin_cap, 1.08),
                      run_time=0.30)

        # four lit leftover family meters, created once and revealed in turns
        labels = ["five", "six", "domino_quad", "crumbs"]
        colors = [PURPLE, GOLD, SLATE, BROWN]
        subs = [
            f"{len(FAMILIES['five'])} tiles",
            f"{len(FAMILIES['six'])} tiles",
            f"{len(FAMILIES['quad'])} tiles",
            f"{len(FAMILIES['crumbs'])} crumbs · " + " ".join(LEFTOVERS["crumbs"]["sides"]),
        ]
        self.family_meters = {}
        for key, lab, col, sub, x in zip(labels, DATA["visual"]["leftover_labels"],
                                         colors, subs, LEFT_XS):
            fm = FamilyMeter(lab, col, sub, width=LEFT_CARD_W, height=LEFT_CARD_H)
            fm.move_to([x, LEFT_CARD_Y, 0])
            self._token(fm, f"meter:leftover:{key}", layer="meter")
            self.family_meters[key] = fm

        # L5b: Crumbs alternate
        t5b = SEG["S16_L5b"]["start"]
        t_crumbs = self._cue("S16_L5b", ["crumbs"], 0.05)
        self._play_at(max(self._now() + 0.02, t_crumbs + 0.02),
                      FadeIn(self.family_meters["crumbs"], scale=0.92),
                      run_time=0.34)

        # L5c: So what's left over? -> most meters grey out
        t5c = SEG["S16_L5c"]["start"]
        grey_objs = [*self.triple_cards, *self.triple_slots, *self.coin_cards,
                     self.coin_cap, self.triple_cap]
        self._play_at(max(self._now() + 0.02, t5c + 0.02),
                      *[o.animate.set_opacity(0.30) for o in grey_objs],
                      self._bump(self.family_meters["crumbs"], 1.08),
                      run_time=0.40)

        self.leftover_cap = caption("leftovers", size=23, color=GOLD, weight="BOLD")
        self.leftover_cap.move_to([0.0, 0.35, 0])
        self._reg(self.leftover_cap, layer="annot")

        # L5d: Only the ends of the families ... and the crumbs.
        t5d = SEG["S16_L5d"]["start"]
        self._play_at(max(self._now() + 0.02, t5d + 0.04),
                      FadeIn(self.leftover_cap, shift=UP * 0.03),
                      run_time=0.28)
        cue_five = self._cue("S16_L5d", ["ends"], 0.20)
        cue_six = self._cue("S16_L5d", ["families"], 0.32)
        cue_quad = self._cue("S16_L5d", ["block"], 0.62)
        for key, when in (("five", cue_five), ("six", cue_six), ("domino_quad", cue_quad)):
            self._play_at(max(self._now() + 0.02, when + 0.02),
                          FadeIn(self.family_meters[key], scale=0.92),
                          run_time=0.34)
        cue_crumb2 = self._cue("S16_L5d", ["crumbs"], 0.88)
        self._play_at(max(self._now() + 0.02, cue_crumb2 - 0.04),
                      *[self._bump(fm, 1.06) for fm in self.family_meters.values()],
                      run_time=0.30)

        # L5e: A handful of tiles.
        t5e = SEG["S16_L5e"]["start"]
        self._play_at(max(self._now() + 0.02, t5e + 0.02),
                      *[self._bump(fm, 1.09) for fm in self.family_meters.values()],
                      self._bump(self.leftover_cap, 1.10),
                      run_time=0.34)
        live_after_l5 = (
            [f"meter:triple:{i}" for i in range(T)] +
            [f"sign:triple:{i}" for i in range(T)] +
            [f"meter:coin:{j}" for j in range(COIN_COUNT)] +
            [f"meter:leftover:{k}" for k in labels]
        )
        self._audit("L5: most meters greyed; leftover five, six, domino quad, crumbs lit",
                    live_after_l5)

        # L6a: n = 48 label; all six triples cancel
        t6a = SEG["S16_L6a"]["start"]
        self.n48_label = MathTex("n", "=", "48", font_size=44)
        self.n48_label[0].set_color(BLUE)
        self.n48_label[1].set_color(MUTED)
        self.n48_label[2].set_color(GOLD)
        self.n48_label.move_to([5.70, 3.62, 0])
        self._reg(self.n48_label, layer="annot")
        self.sum0_cap = caption("sum = 0", size=22, color=GREEN, weight="BOLD")
        self.sum0_cap.move_to([1.90, 2.50, 0])
        self._reg(self.sum0_cap, layer="annot")
        self._play_at(max(self._now() + 0.02, t6a + 0.03),
                      FadeIn(self.n48_label),
                      FadeIn(self.sum0_cap, shift=UP * 0.03),
                      run_time=0.30)
        t_six = self._cue("S16_L6a", ["six", "6"], 0.44)
        for i, c in enumerate(self.triple_cards):
            self._play_at(max(self._now() + 0.01, t_six + i * 0.08),
                          self._bump(c, 1.10),
                          self._bump(self.triple_slots[i], 1.10),
                          run_time=0.24)

        # L6b: values fill the four lit meters; sum; R0 = 145
        t6b = SEG["S16_L6b"]["start"]
        value_cues = [
            self._cue("S16_L6b", ["add"], 0.05),
            self._cue("S16_L6b", ["remaining"], 0.14),
            self._cue("S16_L6b", ["pushes"], 0.20),
            self._cue("S16_L6b", ["and"], 0.30),
        ]
        for key, val, when in zip(labels, LEFTOVER_VALUES, value_cues):
            fm = self.family_meters[key]
            target = MathTex(signed_tex(val), font_size=44, color=INK)
            target.move_to(fm.value.get_center())
            self._play_at(max(self._now() + 0.02, when),
                          Transform(fm.value, target),
                          run_time=0.28)

        # sum expression: "-11 +164 -34 +26 = 145"
        sum_terms = [signed_tex(v) for v in LEFTOVER_VALUES]
        self.sum_eq = MathTex(" ".join(sum_terms), font_size=36, color=INK)
        self.sum_res = MathTex("=", str(LEFTOVERS["R0"]), font_size=36, color=GREEN)
        self.sum_row = VGroup(self.sum_eq, self.sum_res).arrange(RIGHT, buff=0.35)
        self.sum_row.move_to([0.0, LEFT_SUM_Y, 0])
        self._reg(self.sum_eq, self.sum_res, layer="annot")
        self.R0_tex = MathTex(r"R_0", "=", str(LEFTOVERS["R0"]), font_size=54)
        self.R0_tex[0].set_color(GOLD)
        self.R0_tex[1].set_color(MUTED)
        self.R0_tex[2].set_color(GREEN)
        self.R0_tex.move_to([0.0, R0_Y, 0])
        self._reg(self.R0_tex, layer="annot")

        t_off = self._cue("S16_L6b", ["off"], 0.54)
        self._play_at(max(self._now() + 0.02, t_off - 0.04),
                      FadeIn(self.sum_eq, shift=UP * 0.03),
                      run_time=0.30)
        t_145 = self._cue("S16_L6b", ["145"], 0.70)
        self._play_at(max(self._now() + 0.02, t_145 - 0.04),
                      FadeIn(self.sum_res, scale=0.9),
                      FadeIn(self.R0_tex, scale=0.9),
                      *[self._bump(fm, 1.06) for fm in self.family_meters.values()],
                      run_time=0.34)
        self._audit("L6: n=48 values -11, +164, -34, +26 and R0 = 145", live_after_l5)

        # L7a: however big the board gets ...
        t7a = SEG["S16_L7a"]["start"]
        self.glow = RoundedRectangle(
            width=10.70, height=2.00, corner_radius=0.22,
            stroke_color=GOLD, stroke_width=2.4,
            fill_color=GOLD, fill_opacity=0.06,
        ).move_to([0.0, LEFT_CARD_Y, 0])
        self._reg(self.glow, layer="backdrop")
        self._play_at(max(self._now() + 0.02, t7a + 0.08),
                      FadeIn(self.glow, scale=0.97),
                      *[self._bump(fm, 1.05) for fm in self.family_meters.values()],
                      self._bump(self.R0_tex, 1.06),
                      run_time=0.38)
        t_few = self._cue("S16_L7a", ["few", "lose", "loose"], 0.55)
        self._play_at(max(self._now() + 0.02, t_few - 0.04),
                      *[self._bump(fm, 1.05) for fm in self.family_meters.values()],
                      run_time=0.30)

        # L7b: bound caption
        t7b = SEG["S16_L7b"]["start"]
        self.bound_cap = caption(DATA["captions"]["bound"], size=30, color=GOLD,
                                 weight="BOLD")
        self.bound_cap.move_to([0.0, BOUND_Y, 0])
        self._reg(self.bound_cap, layer="annot")
        self._play_at(max(self._now() + 0.02, t7b + 0.10),
                      FadeIn(self.bound_cap, shift=UP * 0.04),
                      self._bump(self.R0_tex, 1.08),
                      self._bump(self.sum_row, 1.05),
                      run_time=0.42)
        self._audit("L7: caption magnitude of leftover <= constant x n", live_after_l5)
        self._audit("final tableau", live_after_l5)

        # hold, then gentle fade
        self._wait_to(max(self._now() + 0.02, TOTAL - 0.75))
        self._play(*[FadeOut(m) for m in list(self.mobjects)], run_time=0.65)
        self._wait_to(TOTAL)
