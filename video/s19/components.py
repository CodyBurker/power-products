"""Shared visual objects for the Power Products explainer (S01 pilot).

Palette and object conventions follow research/beautiful/MANIM_PLAN.md §0–1.
"""

from __future__ import annotations

from manim import (
    AnimationGroup, Arc, Circle, DashedVMobject, DecimalNumber, Dot, FadeIn,
    FadeOut, Line, MathTex, RoundedRectangle, Text, VGroup, VMobject, ORIGIN,
    LEFT, RIGHT, DOWN, UP, PI, there_and_back, ValueTracker,
)
import numpy as np

# ---- palette (MANIM_PLAN.md §0) ------------------------------------------------
BG = "#1C1C1C"
INK = "#F3F0E9"
MUTED = "#9D9D9D"
DIM = "#5C5C5C"
HAIR = "#3B3B3B"

BLUE = "#58C4DD"
RED = "#FC6255"
RIGHT_C = "#FF8B7E"      # slightly softer red for labels/text on dark
GOLD = "#F0AC5F"
TEAL = "#5CD0B3"
ORANGE = "#FF862F"
GREEN = "#83C167"
PURPLE = "#9A72AC"
SILVER = "#D0D0D0"
SLATE = "#6C7A89"
TWOS = "#9CDCEB"          # light-blue for the prime 2 (ladder V colour)
BROWN = "#A0703C"         # crumbs (MANIM_PLAN §0)

# Tile states.  Bases are cool-blue and slightly larger; exponents are warm-gold
# and smaller, so role is legible at a glance even on a phone.
TILE_STYLES = {
    "neutral": dict(stroke=INK, fill="#242424", fill_opacity=1.0, sw=2.4,
                    text=INK, fs=58),
    "ghost":   dict(stroke=DIM, fill="#202020", fill_opacity=0.65, sw=2.0,
                    text=MUTED, fs=52),
    "ticked":  dict(stroke=GREEN, fill="#1D2C22", fill_opacity=1.0, sw=2.2,
                    text="#E6F4E6", fs=52),
    "base":    dict(stroke="#8FD8EA", fill="#20313A", fill_opacity=1.0, sw=2.8,
                    text=INK, fs=74),
    "exponent": dict(stroke=GOLD, fill="#3A2C1D", fill_opacity=1.0, sw=2.6,
                     text="#FFE2BC", fs=48),
}

BASE_SIZE = 1.08
EXP_SIZE = 0.70
BASE_OFFSET = np.array([-0.40, 0.0, 0.0])
EXP_OFFSET = np.array([0.50, 0.20, 0.0])

# Equation anchors (symmetrical about x = 0, total width ~8.2 units).
EQ_Y = 0.05
LEFT_X = -3.21
EQ_X = -1.355
R1_X = 0.50
DOT_X = 1.855
R2_X = 3.21

ROW_Y = 2.47


class NumberTile(VGroup):
    """A number in a rounded square.  The number itself never changes identity."""

    def __init__(self, number, size: float = 0.86, state: str = "neutral", **kwargs):
        super().__init__(**kwargs)
        self.number = number
        self.size = size
        self.state = state
        st = TILE_STYLES[state]
        self.box = RoundedRectangle(
            width=size, height=size, corner_radius=0.19 * size,
            stroke_color=st["stroke"], stroke_width=st["sw"],
            fill_color=st["fill"], fill_opacity=st["fill_opacity"],
        )
        fs = st["fs"] * (size / 0.90)
        self.label = MathTex(str(number), font_size=fs, color=st["text"])
        # Fit gracefully inside the tile, including two-character labels (10, 2n).
        max_h = 0.56 * size
        max_w = 0.72 * size
        if self.label.height > max_h:
            self.label.scale(max_h / self.label.height)
        if self.label.width > max_w:
            self.label.scale(max_w / self.label.width)
        self.label.move_to(self.box)
        self.add(self.box, self.label)


class PowerSlot(VGroup):
    """Ghost frame for one power: large base square + small raised exponent square."""

    def __init__(self, base_size: float = BASE_SIZE, exp_size: float = EXP_SIZE,
                 color: str = "#B8B8B8", opacity: float = 0.88):
        super().__init__()
        base = RoundedRectangle(
            width=base_size, height=base_size, corner_radius=0.19 * base_size,
            stroke_color=color, stroke_width=2.5, fill_opacity=0.0,
        ).move_to(BASE_OFFSET)
        exp = RoundedRectangle(
            width=exp_size, height=exp_size, corner_radius=0.19 * exp_size,
            stroke_color=color, stroke_width=2.3, fill_opacity=0.0,
        ).move_to(EXP_OFFSET)
        self.base_frame = DashedVMobject(base, num_dashes=10, dashed_ratio=0.56)
        self.exp_frame = DashedVMobject(exp, num_dashes=7, dashed_ratio=0.56)
        self.base_frame.set_stroke(opacity=opacity)
        self.exp_frame.set_stroke(opacity=opacity)
        self.add(self.base_frame, self.exp_frame)


def check_path(center=ORIGIN, scale: float = 0.21, color: str = GREEN,
               stroke_width: float = 5.5) -> VMobject:
    """A simple hand-drawn tick mark."""
    c = np.array(center, dtype=float)
    pts = [
        c + np.array([-0.95, 0.02, 0.0]) * scale,
        c + np.array([-0.22, -0.62, 0.0]) * scale,
        c + np.array([0.95, 0.62, 0.0]) * scale,
    ]
    path = VMobject(stroke_color=color, stroke_width=stroke_width)
    path.set_points_as_corners(pts)
    return path


def caption(text: str, size: float = 32, color: str = INK, weight: str = "NORMAL"):
    return Text(text, font="Lato", font_size=size, color=color, weight=weight)


def side_label(text: str, color: str):
    return VGroup(
        caption(text, size=30, color=color, weight="BOLD"),
        Line(LEFT * 0.72, RIGHT * 0.72, stroke_color=color, stroke_width=2.2,
             stroke_opacity=0.55),
    ).arrange(DOWN, buff=0.16)


def lean_badge():
    """Returns (badge_group, check_path, text_parts) for the Lean indicator."""
    pill = RoundedRectangle(
        width=6.4, height=0.92, corner_radius=0.46,
        stroke_color="#4C8DFF", stroke_width=2.2,
        fill_color="#141E2B", fill_opacity=1.0,
    )
    ring = Circle(radius=0.27, stroke_color=GREEN, stroke_width=3.0,
                  fill_color="#17251B", fill_opacity=1.0)
    ring.move_to([-2.62, 0.0, 0.0])
    tick = check_path(center=ring.get_center(), scale=0.17, color=GREEN, stroke_width=4.6)
    t1 = caption("kernel-checked in", size=33, color=INK)
    t2 = caption("Lean 4", size=35, color="#7FB2FF", weight="BOLD")
    inside = VGroup(t1, t2).arrange(RIGHT, buff=0.15)
    inside.move_to([0.42, 0.0, 0.0])
    g = VGroup(pill, ring, inside)
    return g, tick, t1, t2


class FactorChip(VGroup):
    """A small rounded chip holding a factor/prime count (factors and tallies)."""

    def __init__(self, number, color: str, size: float = 0.30,
                 filled: bool = True, text_color: str | None = None, **kwargs):
        super().__init__(**kwargs)
        self.number = number
        self.size = size
        self.color = color
        self.box = RoundedRectangle(
            width=size, height=size, corner_radius=0.22 * size,
            stroke_color=color, stroke_width=2.0,
            fill_color=color if filled else "#202020",
            fill_opacity=0.24 if filled else 0.9,
        )
        self.label = MathTex(
            str(number), font_size=34 * (size / 0.30),
            color=text_color or color,
        )
        max_h, max_w = 0.56 * size, 0.72 * size
        if self.label.height > max_h:
            self.label.scale(max_h / self.label.height)
        if self.label.width > max_w:
            self.label.scale(max_w / self.label.width)
        self.label.move_to(self.box)
        self.add(self.box, self.label)


def prime_chip(p: int, color: str, size: float = 0.44, active: bool = True):
    """A small prime badge used in the top-centre prime counter."""
    return FactorChip(p, color, size=size, filled=active,
                      text_color=INK if active else MUTED)


class ExpBadge(VGroup):
    """Small warm exponent badge attached to a base cell's upper-right corner.

    The rim carries the side of the equation: BLUE for LEFT, RED for RIGHT.
    The fill stays warm so exponents remain visually distinct from the cool
    blue base tiles.
    """

    def __init__(self, label, side: str, size: float = 0.48, **kwargs):
        super().__init__(**kwargs)
        self.text = str(label)
        self.side = side
        self.size = size
        edge = BLUE if side == "L" else RED
        fill = "#14303A" if side == "L" else "#3A1B17"
        self.box = RoundedRectangle(
            width=size, height=size, corner_radius=0.24 * size,
            stroke_color=edge, stroke_width=3.0,
            fill_color=fill, fill_opacity=1.0,
        )
        self.label = MathTex(self.text, font_size=38 * (size / 0.48),
                             color="#FFE7C4")
        max_h, max_w = 0.56 * size, 0.72 * size
        if self.label.height > max_h:
            self.label.scale(max_h / self.label.height)
        if self.label.width > max_w:
            self.label.scale(max_w / self.label.width)
        self.label.move_to(self.box)
        self.add(self.box, self.label)


class TorqueMeter(VGroup):
    """Semicircular global torque dial with a needle and integer readout.

    The needle maps value v in [-span, span] onto the upper semicircle with
    0 at the top; the readout is driven by ``tracker`` so it animates with the
    needle.  Call ``animate_to(value)`` inside ``scene.play``.
    """

    def __init__(self, center, width: float = 3.45, height: float = 2.72,
                 span: float = 180.0, **kwargs):
        super().__init__(**kwargs)
        self.center_pos = np.array([center[0], center[1], 0.0], dtype=float)
        self.span = float(span)
        self.card = RoundedRectangle(
            width=width, height=height, corner_radius=0.20,
            stroke_color="#8A8A8A", stroke_width=2.0,
            fill_color="#1F1F1F", fill_opacity=0.94,
        ).move_to(self.center_pos)
        top = self.center_pos[1] + height / 2
        self.title = caption("GLOBAL TORQUE", size=18, color=MUTED, weight="BOLD")
        self.title.move_to([self.center_pos[0], top - 0.19, 0.0])
        self.dial_center = np.array([self.center_pos[0], self.center_pos[1] + 0.14, 0.0])
        self.radius = 0.76
        self.arc = Arc(
            radius=self.radius, start_angle=0.0, angle=PI,
            arc_center=self.dial_center,
            stroke_color=MUTED, stroke_width=3.2,
        )
        self.ticks = VGroup()
        for deg in (0, 30, 60, 90, 120, 150, 180):
            ang = deg * PI / 180.0
            direction = np.array([np.cos(ang), np.sin(ang), 0.0])
            self.ticks.add(Line(
                self.dial_center + direction * (self.radius * 0.86),
                self.dial_center + direction * self.radius,
                stroke_color=MUTED, stroke_width=1.6, stroke_opacity=0.8,
            ))
        self.zero_mark = MathTex("0", font_size=14, color=MUTED).move_to(
            self.dial_center + np.array([0.0, self.radius + 0.10, 0.0])
        )
        self.needle = Line(
            self.dial_center,
            self.dial_center + np.array([0.0, self.radius * 0.80, 0.0]),
            stroke_color=GOLD, stroke_width=5.0,
        )
        self.pivot = Dot(self.dial_center, radius=0.055, color=INK)
        self.tracker = ValueTracker(0.0)
        self.readout = DecimalNumber(0, num_decimal_places=0, font_size=56, color=INK)
        self.readout.move_to([self.center_pos[0],
                              self.center_pos[1] - height / 2 + 0.50, 0.0])
        self.readout.add_updater(
            lambda m: m.set_value(int(round(self.tracker.get_value())))
        )
        self.readout.add_updater(
            lambda m: m.set_color(
                GREEN if abs(self.tracker.get_value()) < 0.5
                else (BLUE if self.tracker.get_value() > 0 else RIGHT_C)
            )
        )
        self.needle.add_updater(self._update_needle)
        self.add(self.card, self.title, self.arc, self.ticks, self.zero_mark,
                 self.needle, self.pivot, self.readout)

    def _update_needle(self, mob) -> None:
        v = max(-self.span, min(self.span, float(self.tracker.get_value())))
        ang = PI / 2.0 - (v / self.span) * (PI / 2.0)
        direction = np.array([np.cos(ang), np.sin(ang), 0.0])
        mob.put_start_and_end_on(self.dial_center,
                                 self.dial_center + direction * (self.radius * 0.80))

    def animate_to(self, value: float):
        return self.tracker.animate.set_value(float(value))
