#!/usr/bin/env python3
"""S01 — "The puzzle" (Power Products explainer pilot).

Timing is driven by the measured narration timeline in build/timing.json,
produced by build_audio.py.  Every visual beat is scheduled from actual spoken
segment starts/ends; there are no hard-coded estimated line timestamps here.

Render:
  manim -qm --disable_caching --media_dir video/s01/build/manim \
        video/s01/s01_scene.py S01ThePuzzle
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path

from manim import *  # noqa: F401,F403

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from components import (  # noqa: E402
    BG, INK, MUTED, DIM, HAIR, BLUE, RED, RIGHT_C, GOLD, GREEN, BASE_SIZE, EXP_SIZE,
    BASE_OFFSET, EXP_OFFSET, EQ_Y, LEFT_X, EQ_X, R1_X, DOT_X, R2_X, ROW_Y,
    NumberTile, PowerSlot, check_path, caption, side_label, lean_badge,
)

TIMING_PATH = Path(os.environ.get("S01_TIMING", HERE / "build/timing.json"))
if not TIMING_PATH.exists():
    raise SystemExit(
        f"Missing narration timing: {TIMING_PATH}\n"
        "Run `python video/s01/build_audio.py` (or edit/create timing.json) first."
    )
TIMING = json.loads(TIMING_PATH.read_text())
SEG = TIMING["by_id"]
TOTAL = float(TIMING["total_duration"])

# ---- verified n = 3 data (never type the displayed numbers by hand) ----------
DATA_PATH = HERE.parents[1] / "research/beautiful/explainer/data_n3.json"
DATA = json.loads(DATA_PATH.read_text())
N_MIN = 3
if int(DATA["n"]) != N_MIN:
    raise SystemExit(f"Expected data_n3.json with n=3, got n={DATA['n']}")
if len(DATA["lhs"]) != 1 or len(DATA["rhs"]) != 2:
    raise SystemExit("S01 expects one power on the left and two on the right")
BASE_L, EXP_L = (int(x) for x in DATA["lhs"][0])
BASE_R1, EXP_R1 = (int(x) for x in DATA["rhs"][0])
BASE_R2, EXP_R2 = (int(x) for x in DATA["rhs"][1])
LHS_VALUE = BASE_L ** EXP_L
R1_VALUE = BASE_R1 ** EXP_R1
R2_VALUE = BASE_R2 ** EXP_R2
if not (LHS_VALUE == R1_VALUE * R2_VALUE == 2 ** int(DATA["checks"]["prime_exponents"]["2"]["left"])):
    raise SystemExit("data_n3.json failed the exact arithmetic cross-check")

DEMO_ORIGIN = np.array([0.0, 0.10, 0.0])
EQ_LEFT_ORIGIN = np.array([LEFT_X, EQ_Y, 0.0])
EQ_R1_ORIGIN = np.array([R1_X, EQ_Y, 0.0])
EQ_R2_ORIGIN = np.array([R2_X, EQ_Y, 0.0])

L4_ROW_Y = 0.35
GEN_ROW_Y = -0.35

# Explicit paint order (Manim's Cairo camera sorts mobjects by z_index).
# Backdrops/frames sit behind everything; every exponent sits above every base,
# independent of the order the row tiles were created or transformed in.
Z_BACKDROP = -2.0
Z_BASE = -1.0
Z_EXP = 0.0
POWER_TILES = ((BASE_L, EXP_L), (BASE_R1, EXP_R1), (BASE_R2, EXP_R2))


class S01ThePuzzle(Scene):
    def construct(self):
        self.camera.background_color = BG
        self.clock = 0.0
        self.add_updater(lambda _dt: self._enforce_paint_order())

        # ------------------------------------------------------------------ #
        # Narration-synced timing helpers
        # ------------------------------------------------------------------ #
        self._wait_to(0.0)
        self._chapter_marker()
        self._beat_intro()
        self._beat_pause()
        self._beat_solution()
        self._beat_generalisation()
        self._beat_title()
        self._finish()

        if abs(self.clock - TOTAL) > 0.05:
            print(f"[S01] TIMING DRIFT: clock={self.clock:.3f}s vs timeline={TOTAL:.3f}s")
        else:
            print(f"[S01] timing check OK: scene {self.clock:.3f}s, narration timeline {TOTAL:.3f}s")

    # ------------------------------------------------------------------ helpers
    def _now(self) -> float:
        return float(self.renderer.time)

    @staticmethod
    def _norm(tok: str) -> str:
        tok = tok.lower().replace("’", "'")
        return "".join(ch for ch in tok if ch.isalnum() or ch == "'")

    def _cue(self, seg_id: str, tokens, fallback_frac: float = 0.72) -> float:
        """Absolute time of a spoken word, measured from the actual clip.

        Uses the optional per-segment word timestamps written by align_words.py.
        Falls back to a proportional position inside the segment if alignment
        is absent, so a replacement narration still animates in sync.
        """
        if isinstance(tokens, str):
            tokens = [tokens]
        wanted = {self._norm(t) for t in tokens}
        seg = SEG[seg_id]
        for word in TIMING.get("word_times", {}).get(seg_id, []):
            if self._norm(word["w"]) in wanted:
                return float(seg["start"]) + float(word["start"])
        return float(seg["start"]) + fallback_frac * (float(seg["end"]) - float(seg["start"]))

    def _wait_to(self, target: float):
        now = self._now()
        dt = target - now
        if dt > 1e-3:
            self.wait(dt)
            now = self._now()
        elif dt < -0.05:
            print(f"[S01] late by {-dt:.3f}s at t={target:.2f} (actual {now:.2f})")
        self.clock = now

    def _play(self, *anims, run_time: float = 0.6, **kwargs):
        self._enforce_paint_order()
        self.play(*anims, run_time=run_time, **kwargs)
        self._enforce_paint_order()
        self.clock = self._now()

    def _enforce_paint_order(self):
        """Force backdrop < base < exponent z-order on the power tiles.

        Called before and after each play, and as a scene updater so the order
        also holds on every rendered frame of every animation/transform.
        """
        row = getattr(self, "row", {})
        for base_num, exp_num in POWER_TILES:
            if base_num in row:
                row[base_num].set_z_index(Z_BASE, family=True)
            if exp_num in row:
                row[exp_num].set_z_index(Z_EXP, family=True)
        for obj in (
            getattr(self, "demo_slot", None),
            getattr(self, "slot_r1", None),
            getattr(self, "slot_r2", None),
            getattr(self, "r2_glow", None),
        ):
            if obj is not None:
                obj.set_z_index(Z_BACKDROP, family=True)

    def _play_at(self, when: float, *anims, run_time: float = 0.6, **kwargs):
        self._wait_to(when)
        self._play(*anims, run_time=run_time, **kwargs)

    def _clear_except(self, keep_objs=(), run_time: float = 0.6):
        """Fade out every top-level scene mobject except the kept objects.

        Fading by identity through self.mobjects is important: Manim groups the
        mobjects of LaggedStart animations, so individual object references are
        not always top-level scene entries after a group animation.
        """
        keep = [k for k in keep_objs if any(k is x for x in self.mobjects)]
        targets = [m for m in self.mobjects if all(m is not k for k in keep)]
        if targets:
            self._play(*[FadeOut(m) for m in targets], run_time=run_time)

    # ------------------------------------------------------------------ opening
    def _chapter_marker(self):
        self.chapter = caption("01   ·   THE PUZZLE", size=23, color=MUTED, weight="BOLD")
        self.chapter.to_corner(UL, buff=0.42)
        self._play_at(0.25, FadeIn(self.chapter, shift=RIGHT * 0.15), run_time=0.7)

    def _beat_intro(self):
        # Row of 2n number tiles (n = 3, so 1..6): reveal over the spoken count.
        self.row = {}
        spacing = 1.10
        role_z = {}
        for base_num, exp_num in POWER_TILES:
            role_z[base_num] = Z_BASE
            role_z[exp_num] = Z_EXP
        for i in range(1, 2 * N_MIN + 1):
            x = (i - 3.5) * spacing
            self.row[i] = NumberTile(i, size=0.86).move_to([x, ROW_Y, 0])
            self.row[i].set_z_index(role_z.get(i, Z_BASE), family=True)

        t = max(SEG["L1_2"]["start"] + 0.05,
                self._cue("L1_2", ["one", "1"], 0.18) - 0.12)
        reveal_rt = max(1.8, self._cue("L1_2", ["six", "6"], 0.78) - t + 0.34)
        self._play_at(
            t,
            LaggedStart(*[FadeIn(self.row[i], shift=UP * 0.10) for i in range(1, 7)],
                        lag_ratio=0.14),
            run_time=reveal_rt,
        )

        # One empty power slot introduces the base/exponent idea by itself.
        self.demo_slot = PowerSlot().shift(DEMO_ORIGIN)
        self._play_at(
            SEG["L1_3a"]["start"] + 0.18,
            Create(self.demo_slot.base_frame),
            Create(self.demo_slot.exp_frame),
            run_time=0.88,
        )

        # Labels appear exactly at "a base and an exponent".
        base_lbl = caption("base", size=40, color=BLUE)
        base_lbl.move_to(DEMO_ORIGIN + np.array([BASE_OFFSET[0], -1.34, 0]))
        base_arrow = Arrow(
            start=DEMO_ORIGIN + np.array([BASE_OFFSET[0], -1.00, 0]),
            end=DEMO_ORIGIN + np.array([BASE_OFFSET[0], -0.63, 0]),
            buff=0.02, color=BLUE, stroke_width=2.5,
            max_tip_length_to_length_ratio=0.42,
        )
        exp_lbl = caption("exponent", size=40, color=GOLD)
        exp_lbl.move_to(DEMO_ORIGIN + np.array([2.46, 0.27, 0]))
        exp_arrow = Arrow(
            start=DEMO_ORIGIN + np.array([1.26, 0.27, 0]),
            end=DEMO_ORIGIN + np.array([0.90, 0.27, 0]),
            buff=0.02, color=GOLD, stroke_width=2.5,
            max_tip_length_to_length_ratio=0.5,
        )
        self.role_labels = VGroup(base_lbl, base_arrow, exp_lbl, exp_arrow)
        self._play_at(
            max(SEG["L1_3b"]["start"] + 0.02,
                self._cue("L1_3b", ["base"], 0.07) - 0.05),
            FadeIn(base_lbl, shift=UP * 0.08),
            Create(base_arrow),
            run_time=0.46,
        )
        self._play_at(
            self._cue("L1_3b", ["exponent"], 0.82) - 0.08,
            FadeIn(exp_lbl, shift=LEFT * 0.08),
            Create(exp_arrow),
            run_time=0.48,
        )

        # Tiles from data_n3.json (4 and 3) travel into the power slot: 4^3.
        base4 = NumberTile(BASE_L, size=BASE_SIZE, state="base").move_to(DEMO_ORIGIN + BASE_OFFSET)
        exp3 = NumberTile(EXP_L, size=EXP_SIZE, state="exponent").move_to(DEMO_ORIGIN + EXP_OFFSET)
        self._play_at(
            max(SEG["L1_3c"]["start"] + 0.02,
                self._cue("L1_3c", ["four", "4"], 0.20) - 0.10),
            LaggedStart(
                Transform(self.row[BASE_L], base4, path_arc=-0.38),
                Transform(self.row[EXP_L], exp3, path_arc=0.38),
                lag_ratio=0.32,
            ),
            run_time=1.04,
        )
        self._play(FadeOut(self.demo_slot), run_time=0.18)

        # Split into LEFT and RIGHT groups; two fresh empty power slots appear.
        self._play_at(
            SEG["L1_4a"]["start"] + 0.02,
            FadeOut(self.role_labels),
            run_time=0.34,
        )
        shift = EQ_LEFT_ORIGIN - DEMO_ORIGIN
        self._play(
            self.row[BASE_L].animate.shift(shift),
            self.row[EXP_L].animate.shift(shift),
            run_time=0.82,
        )

        self.slot_r1 = PowerSlot().shift(EQ_R1_ORIGIN)
        self.slot_r2 = PowerSlot().shift(EQ_R2_ORIGIN)
        self._play(
            FadeIn(self.slot_r1, shift=LEFT * 0.28),
            FadeIn(self.slot_r2, shift=LEFT * 0.28),
            run_time=0.72,
        )

        self.eq_sign = MathTex("=", font_size=100, color=INK).move_to([EQ_X, EQ_Y, 0])
        self.left_label = side_label("LEFT", BLUE).move_to([LEFT_X, 1.58, 0])
        self.right_label = side_label("RIGHT", RIGHT_C).move_to([(R1_X + R2_X) / 2, 1.58, 0])
        self._play(
            FadeIn(self.eq_sign, scale=1.25),
            FadeIn(self.left_label, shift=DOWN * 0.08),
            FadeIn(self.right_label, shift=DOWN * 0.08),
            run_time=0.55,
        )

        # "so that the two products are equal": multiplication dot + the "=" beat.
        self.dot = MathTex(r"\cdot", font_size=84, color=INK).move_to([DOT_X, EQ_Y + 0.06, 0])
        self.left_underline = Line(
            [LEFT_X - 0.84, -0.80, 0], [LEFT_X + 0.78, -0.80, 0],
            color=BLUE, stroke_width=2.4, stroke_opacity=0.62,
        )
        self.right_underline = Line(
            [R1_X - 0.80, -0.80, 0], [R2_X + 0.82, -0.80, 0],
            color=RIGHT_C, stroke_width=2.4, stroke_opacity=0.62,
        )
        self._play_at(
            self._cue("L1_4b", ["products"], 0.62) - 0.08,
            FadeIn(self.dot, scale=0.55),
            Create(self.left_underline),
            Create(self.right_underline),
            run_time=0.48,
        )
        self._play_at(
            max(SEG["L1_4b"]["start"] + 0.25,
                self._cue("L1_4b", ["equal"], 1.40) - 0.08),
            Indicate(self.eq_sign, color=GOLD, scale_factor=1.28),
            run_time=0.68,
        )

        self.solution_objs = [
            self.row[i] for i in range(1, 2 * N_MIN + 1)
        ] + [
            self.slot_r1, self.slot_r2, self.eq_sign, self.left_label, self.right_label,
            self.dot, self.left_underline, self.right_underline,
        ]

    # ------------------------------------------------------------------ pause
    def _beat_pause(self):
        # A warm nudge toward the two empty slots as the prompt is spoken.
        self._play_at(
            SEG["L2_1"]["start"] + 0.05,
            LaggedStart(
                Indicate(self.slot_r1, color=GOLD, scale_factor=1.04),
                Indicate(self.slot_r2, color=GOLD, scale_factor=1.04),
                lag_ratio=0.45,
            ),
            run_time=1.75,
        )

        # Six seconds of thinking: remaining tiles breathe gently and return
        # to exactly their starting positions so the L3 flights stay aligned.
        bobbing = [self.row[i] for i in self.row if i not in (BASE_L, EXP_L)]
        t = SEG["L2_1"]["end"] - 0.10
        for _ in range(4):
            self._play_at(
                t,
                *[m.animate(rate_func=there_and_back).shift(UP * 0.055) for m in bobbing],
                run_time=1.42,
            )
            t += 1.42

    # ------------------------------------------------------------------ solution
    def _beat_solution(self):
        # "Here is one answer."
        self._play_at(
            max(SEG["L3_1"]["start"] + 0.05,
                self._cue("L3_1", ["one", "1"], 0.34) - 0.05),
            Indicate(self.eq_sign, color=GOLD, scale_factor=1.18),
            run_time=0.75,
        )

        # "Four cubed on the left."
        left_group = VGroup(self.row[BASE_L], self.row[EXP_L])
        self._play_at(
            max(SEG["L3_2"]["start"] + 0.02,
                self._cue("L3_2", ["four", "4"], 0.0) - 0.05),
            Indicate(left_group, color=BLUE, scale_factor=1.06),
            Indicate(self.left_label, color=INK, scale_factor=1.10),
            run_time=0.88,
        )

        # "Two to the sixth," -> data_n3 tiles fly into the first right slot.
        base2 = NumberTile(BASE_R1, size=BASE_SIZE, state="base").move_to(EQ_R1_ORIGIN + BASE_OFFSET)
        exp6 = NumberTile(EXP_R1, size=EXP_SIZE, state="exponent").move_to(EQ_R1_ORIGIN + EXP_OFFSET)
        self._play_at(
            max(SEG["L3_3a"]["start"] + 0.04,
                self._cue("L3_3a", ["two"], 0.0) - 0.05),
            LaggedStart(
                Transform(self.row[BASE_R1], base2, path_arc=-0.32),
                Transform(self.row[EXP_R1], exp6, path_arc=0.32),
                lag_ratio=0.22,
            ),
            FadeOut(self.slot_r1),
            run_time=1.00,
        )

        # "times one to the fifth, on the right."
        self._play_at(
            max(SEG["L3_3b"]["start"] + 0.02,
                self._cue("L3_3b", ["times"], 0.0) - 0.02),
            FadeIn(self.dot, scale=0.7),
            run_time=0.22,
        )
        base1 = NumberTile(BASE_R2, size=BASE_SIZE, state="base").move_to(EQ_R2_ORIGIN + BASE_OFFSET)
        exp5 = NumberTile(EXP_R2, size=EXP_SIZE, state="exponent").move_to(EQ_R2_ORIGIN + EXP_OFFSET)
        t_fly2 = self._cue("L3_3b", ["one", "1"], 0.28) - 0.10
        self._play_at(
            t_fly2,
            LaggedStart(
                Transform(self.row[BASE_R2], base1, path_arc=-0.34),
                Transform(self.row[EXP_R2], exp5, path_arc=0.34),
                lag_ratio=0.22,
            ),
            FadeOut(self.slot_r2),
            run_time=0.95,
        )

        # All six numbers have been used exactly once: quiet confirmation at the top.
        used_tick = check_path(center=ORIGIN, scale=0.19, color=GREEN, stroke_width=5.4)
        used_txt = caption("every number used exactly once", size=37, color=GREEN)
        self.used_check = VGroup(used_tick, used_txt).arrange(RIGHT, buff=0.20)
        self.used_check.move_to([0, ROW_Y, 0])
        self._play_at(
            max(t_fly2 + 0.98,
                self._cue("L3_3b", ["right"], 0.88) - 0.22),
            FadeIn(self.used_check, shift=DOWN * 0.08),
            Indicate(self.right_label, color=INK, scale_factor=1.10),
            run_time=0.46,
        )
        self.solution_objs.append(self.used_check)

        # "Four cubed is sixty-four."
        self.val_left = MathTex("=", str(LHS_VALUE), font_size=68)
        self.val_left[0].set_color(MUTED)
        self.val_left[1].set_color(GOLD)
        self.val_left.move_to([LEFT_X, -1.42, 0])
        t_val_l = self._cue("L3_4", ["64", "sixty-four", "sixty"], 0.84) - 0.08
        self._play_at(
            t_val_l,
            FadeIn(self.val_left, shift=UP * 0.12),
            run_time=0.48,
        )
        self._play(
            Indicate(left_group, color=BLUE, scale_factor=1.04),
            run_time=0.50,
        )
        self.solution_objs.append(self.val_left)

        # "Two to the sixth is sixty-four."
        self.val_r1 = MathTex("=", str(R1_VALUE), font_size=68)
        self.val_r1[0].set_color(MUTED)
        self.val_r1[1].set_color(GOLD)
        self.val_r1.move_to([R1_X, -1.42, 0])
        t_val_r1 = self._cue("L3_5", ["64", "sixty-four", "sixty"], 0.94) - 0.08
        self._play_at(
            t_val_r1,
            FadeIn(self.val_r1, shift=UP * 0.12),
            run_time=0.48,
        )
        r1_group = VGroup(self.row[BASE_R1], self.row[EXP_R1])
        self._play(
            Indicate(r1_group, color=GOLD, scale_factor=1.05),
            run_time=0.50,
        )
        self.solution_objs.append(self.val_r1)

        # "And one to the fifth is just one,"
        self.val_r2 = MathTex("=", str(R2_VALUE), font_size=68)
        self.val_r2[0].set_color(MUTED)
        self.val_r2[1].set_color(GOLD)
        self.val_r2.move_to([R2_X, -1.42, 0])
        r2_group = VGroup(self.row[BASE_R2], self.row[EXP_R2])
        self.r2_glow = SurroundingRectangle(
            r2_group, color=GOLD, buff=0.11, corner_radius=0.14, stroke_width=3.2,
        )
        self._play_at(
            self._cue("L3_6", ["fifth", "5th"], 0.58) - 0.10,
            Create(self.r2_glow),
            run_time=0.52,
        )
        self._play_at(
            max(SEG["L3_6"]["start"] + 0.4,
                self._cue("L3_6", ["just"], 1.22) - 0.05),
            FadeIn(self.val_r2, shift=UP * 0.12),
            Indicate(self.r2_glow, color="#FFE2BC", scale_factor=1.045),
            run_time=0.52,
        )
        self.solution_objs.extend([self.val_r2, self.r2_glow])

        # "which turns out to be a lovely way to get rid of a number you don't need."
        self.note = caption("changes nothing", size=40, color=GOLD)
        self.note.move_to([R2_X, -2.18, 0])
        self.note_line = Line(
            [R2_X, -1.73, 0], [R2_X, -1.94, 0],
            color=GOLD, stroke_width=2.4, stroke_opacity=0.65,
        )
        self._play_at(
            self._cue("L3_7", ["lovely"], 1.42) - 0.12,
            FadeIn(self.note, shift=UP * 0.08),
            Create(self.note_line),
            run_time=0.52,
        )

        # 64 = 64 x 1: the equality is certified.
        tick_ring = Circle(
            radius=0.25, stroke_color=GREEN, stroke_width=2.8,
            fill_color="#17251B", fill_opacity=0.95,
        ).move_to([EQ_X, 0.98, 0])
        tick_mark = check_path(center=[EQ_X, 0.98, 0], scale=0.16, color=GREEN, stroke_width=4.6)
        self.eq_tick = VGroup(tick_ring, tick_mark)
        self._play_at(
            self._cue("L3_7", ["get", "rid"], 2.74) - 0.12,
            FadeIn(self.eq_tick, scale=0.75),
            Indicate(self.eq_sign, color=GREEN, scale_factor=1.28),
            run_time=0.68,
        )
        self.solution_objs.extend([self.note, self.note_line, self.eq_tick])
        self._wait_to(SEG["L3_7"]["end"])

        # Short breath before the next idea.  Clear by scene membership so
        # every transformed/grouped visual is removed; only the chapter mark stays.
        self._wait_to(SEG["L3_7"]["end"] + 0.10)
        self._clear_except(keep_objs=[self.chapter], run_time=0.68)

    # ------------------------------------------------------------------ 1..8, 1..10, 2n
    def _beat_generalisation(self):
        # "Now do it with the numbers one to eight, as four powers."
        self.l4_objs = []
        self.row4 = {}
        spacing4, size4 = 0.88, 0.78
        for i in range(1, 9):
            x = (i - 4.5) * spacing4
            self.row4[i] = NumberTile(i, size=size4).move_to([x, L4_ROW_Y, 0])
        t_l4_reveal = max(SEG["L4_1"]["start"] + 0.20,
                          self._cue("L4_1", ["one", "1"], 1.06) - 0.15)
        reveal4_rt = max(1.25, self._cue("L4_1", ["eight"], 1.58) - t_l4_reveal + 0.55)
        self._play_at(
            t_l4_reveal,
            LaggedStart(*[FadeIn(self.row4[i], shift=UP * 0.08) for i in range(1, 9)],
                        lag_ratio=0.13),
            run_time=reveal4_rt,
        )
        self.l4_objs.extend(self.row4.values())

        self.n4_label = MathTex("n", "=", "4", font_size=84)
        self.n4_label[0].set_color(BLUE)
        self.n4_label[1].set_color(MUTED)
        self.n4_label[2].set_color(GOLD)
        self.n4_label.move_to([0, 1.80, 0])
        self.n4_caption = caption("four powers", size=40, color=MUTED)
        self.n4_caption.move_to([0, -0.68, 0])
        self._play_at(
            self._cue("L4_1", ["four", "4"], 2.52) - 0.05,
            FadeIn(self.n4_label, shift=DOWN * 0.08),
            run_time=0.40,
        )
        self._play(
            FadeIn(self.n4_caption, shift=UP * 0.06),
            run_time=0.40,
        )
        self.l4_objs.extend([self.n4_label, self.n4_caption])

        # "Then one to ten, as five powers."  Tiles 9 and 10 slide in; the row
        # compresses so every tile stays the same visual weight.
        spacing5, size5 = 0.80, 0.70
        new_positions = {i: np.array([(i - 5.5) * spacing5, L4_ROW_Y, 0]) for i in range(1, 11)}
        self.row5 = dict(self.row4)
        self.t9 = NumberTile(9, size=size5).move_to(new_positions[9])
        self.t10 = NumberTile(10, size=size5).move_to(new_positions[10])
        self.row5[9] = self.t9
        self.row5[10] = self.t10
        compress = []
        for i in range(1, 9):
            target = NumberTile(i, size=size5).move_to(new_positions[i])
            compress.append(Transform(self.row4[i], target))
        self._play_at(
            max(SEG["L4_2"]["start"] + 0.04,
                self._cue("L4_2", ["one", "1"], 0.14) - 0.08),
            LaggedStart(*compress, lag_ratio=0.025),
            FadeIn(self.t9, shift=LEFT * 1.15),
            FadeIn(self.t10, shift=LEFT * 1.15),
            run_time=0.95,
        )
        self.l4_objs.extend([self.t9, self.t10])

        n5_label = MathTex("n", "=", "5", font_size=84)
        n5_label[0].set_color(BLUE)
        n5_label[1].set_color(MUTED)
        n5_label[2].set_color(GOLD)
        n5_label.move_to(self.n4_label)
        n5_cap = caption("five powers", size=40, color=MUTED).move_to(self.n4_caption)
        self._play_at(
            self._cue("L4_2", ["five", "5"], 1.26) - 0.05,
            Transform(self.n4_label, n5_label),
            Transform(self.n4_caption, n5_cap),
            run_time=0.55,
        )

        # "In general:" -> concrete row shrinks and opens out to ... 2n.
        gen_size = 0.64
        gen_positions = {
            i: np.array([(i - 5.5) * 0.74 - 0.80, GEN_ROW_Y, 0]) for i in range(1, 11)
        }
        gen_targets = [
            Transform(self.row5[i], NumberTile(i, size=gen_size).move_to(gen_positions[i]))
            for i in range(1, 11)
        ]
        self.ellipsis = MathTex(r"\cdots", font_size=64, color=MUTED).move_to([3.30, GEN_ROW_Y + 0.07, 0])
        box2n = DashedVMobject(
            RoundedRectangle(width=0.98, height=0.64, corner_radius=0.12,
                             stroke_color=GOLD, stroke_width=2.4, fill_opacity=0.0),
            num_dashes=12, dashed_ratio=0.56,
        ).move_to([4.25, GEN_ROW_Y, 0])
        label2n = MathTex("2n", font_size=54, color=GOLD).move_to(box2n)
        self.tile2n = VGroup(box2n, label2n)
        self._play_at(
            SEG["L4_3a"]["start"] + 0.02,
            FadeOut(self.n4_label),
            FadeOut(self.n4_caption),
            LaggedStart(*gen_targets, lag_ratio=0.025),
            FadeIn(self.ellipsis, shift=LEFT * 0.12),
            FadeIn(self.tile2n, shift=LEFT * 0.12),
            run_time=0.98,
        )
        self.l4_objs.extend([self.ellipsis, self.tile2n])

        # "n powers from the numbers one to two n."
        formula = MathTex(
            r"n", r"\ \text{powers from}\ ", r"1, 2, \dots, 2n",
            font_size=70,
        )
        formula[0].set_color(BLUE)
        formula[1].set_color(INK)
        formula[2].set_color(GOLD)
        formula.move_to([0, 1.38, 0])
        self._play_at(
            max(SEG["L4_3b"]["start"] + 0.01,
                self._cue("L4_3b", ["n"], 0.0) - 0.02),
            Write(formula),
            run_time=1.18,
        )
        self.l4_objs.append(formula)

        bracket_line = Line(
            [-4.50, -1.18, 0], [4.82, -1.18, 0],
            color=MUTED, stroke_width=2.2, stroke_opacity=0.6,
        )
        bracket_tl = Line([-4.50, -1.18, 0], [-4.50, -1.32, 0],
                          color=MUTED, stroke_width=2.2, stroke_opacity=0.6)
        bracket_tr = Line([4.82, -1.18, 0], [4.82, -1.32, 0],
                          color=MUTED, stroke_width=2.2, stroke_opacity=0.6)
        bracket_txt = caption("2n numbers", size=36, color=MUTED).move_to([0.16, -1.70, 0])
        self.bracket = VGroup(bracket_line, bracket_tl, bracket_tr, bracket_txt)
        self._play_at(
            max(SEG["L4_3b"]["start"] + 1.25,
                self._cue("L4_3b", ["numbers"], 1.00) - 0.05),
            Create(bracket_line), Create(bracket_tl), Create(bracket_tr),
            FadeIn(bracket_txt, shift=UP * 0.06),
            run_time=0.56,
        )
        self.l4_objs.append(self.bracket)

        # Clean hand-off to the title card.
        self._wait_to(SEG["L4_3b"]["end"] + 0.22)
        self._clear_except(keep_objs=[], run_time=0.58)

    # ------------------------------------------------------------------ title card
    def _beat_title(self):
        # Soft halo behind the title for depth without clutter.
        self.halo = Circle(radius=3.5, stroke_opacity=0, fill_color="#22313B", fill_opacity=0.30)
        self.halo.move_to([0, 0.30, 0])

        self.title = MathTex(r"\text{Power Products}", font_size=136, color=INK)
        self.title.move_to([0, 0.72, 0])
        # safety: keep generous side margins on a 16:9 frame
        if self.title.width > 10.4:
            self.title.scale_to_fit_width(10.4)
        self._play_at(
            SEG["L5_1a"]["start"] + 0.04,
            FadeIn(self.halo),
            Write(self.title),
            run_time=1.45,
        )

        self.attribution = caption("ERICH FRIEDMAN   ·   DECEMBER 2000", size=26, color=MUTED, weight="BOLD")
        self.attribution.move_to([0, 2.20, 0])
        self._play(
            FadeIn(self.attribution, shift=DOWN * 0.08),
            run_time=0.55,
        )

        # "for every n from three on."
        subtitle = MathTex(r"\text{for every }", r"n \ge 3", font_size=80)
        subtitle[0].set_color(INK)
        subtitle[1].set_color(GOLD)
        subtitle.move_to([0, -0.50, 0])
        self.subtitle = subtitle
        t_sub = max(SEG["L5_1b"]["start"] + 0.5,
                    self._cue("L5_1b", ["for"], 1.60) - 0.12)
        self._play_at(t_sub, Write(self.subtitle), run_time=1.25)

        # Gold underline beneath n >= 3.
        xs = [self.subtitle[1].get_left()[0], self.subtitle[1].get_right()[0]]
        self.sub_underline = Line(
            [xs[0], -0.94, 0], [xs[1], -0.94, 0],
            color=GOLD, stroke_width=3.4, stroke_opacity=0.9,
        )
        self._play_at(
            max(t_sub + 0.8,
                self._cue("L5_1b", ["three", "3"], 3.10) - 0.08),
            Create(self.sub_underline),
            run_time=0.56,
        )

        # "This video is about a proof that the answer is yes."
        self._play_at(
            self._cue("L5_2", ["answer"], 2.08) - 0.10,
            Indicate(self.subtitle, color=GOLD, scale_factor=1.055),
            self.halo.animate(rate_func=there_and_back).scale(1.055),
            run_time=0.95,
        )

        # "Every n."
        self._play_at(
            max(SEG["L5_3"]["start"] + 0.04,
                self._cue("L5_3", ["every"], 0.0) - 0.02),
            Indicate(self.subtitle, color=GOLD, scale_factor=1.09),
            Indicate(self.sub_underline, color=GOLD, scale_factor=1.015),
            run_time=0.70,
        )

        # "And it is a proof that a computer has checked,"
        badge, tick, _, _ = lean_badge()
        badge_shift = np.array([0.0, -1.98, 0.0])
        badge.shift(badge_shift)
        tick.shift(badge_shift)
        self.badge = badge
        self.badge_tick = tick
        self._play_at(
            max(SEG["L5_4a"]["start"] + 0.4,
                self._cue("L5_4a", ["computer"], 1.34) - 0.20),
            FadeIn(self.badge, shift=UP * 0.10),
            run_time=0.70,
        )

        # "step by step," -> the tick draws inside the ring.
        self._play_at(
            self._cue("L5_4b", ["step"], 0.0) + 0.02,
            Create(self.badge_tick),
            run_time=0.78,
        )
        self._play(
            Indicate(self.badge, color="#7FB2FF", scale_factor=1.025),
            run_time=0.62,
        )

        # "all the way down to the axioms."
        self.axioms = caption(
            "axioms:  propext  ·  Classical.choice  ·  Quot.sound",
            size=27, color=MUTED,
        )
        self.axioms.move_to([0, -2.92, 0])
        self._play_at(
            max(SEG["L5_4b"]["start"] + 1.6,
                self._cue("L5_4b", ["axioms"], 2.36) - 0.25),
            FadeIn(self.axioms, shift=UP * 0.06),
            run_time=0.62,
        )
        self._wait_to(SEG["L5_4b"]["end"])
        # Hold the finished card for a breath.
        self._wait_to(TOTAL - 0.82)

    def _finish(self):
        self._clear_except(keep_objs=[], run_time=0.82)
        self._wait_to(TOTAL)
