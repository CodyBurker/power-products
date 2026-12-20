"""Shared visual objects for the Power Products explainer (S01 pilot).

Palette and object conventions follow research/beautiful/MANIM_PLAN.md §0–1.
"""

from __future__ import annotations

from manim import (
    AnimationGroup, Arc, Circle, DashedVMobject, Dot, FadeIn, FadeOut,
    Line, MathTex, Rotate, RoundedRectangle, Text, Transform, VGroup, VMobject,
    ORIGIN, LEFT, RIGHT, DOWN, UP,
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


class CrumbDisc(VGroup):
    """Round crumb token (exponent disc).  Side L = blue rim, R = red rim."""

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


class CoinPiece(VGroup):
    """Symbolic exponent tile with a side rim (blue L / red R) for a coin cell."""

    def __init__(self, label: str, side: str, size: float = 0.52, **kwargs):
        super().__init__(**kwargs)
        self.side = side
        self.size = size
        edge = BLUE if side == "L" else RED
        fill = "#14303A" if side == "L" else "#3A1B17"
        self.box = RoundedRectangle(
            width=size, height=size, corner_radius=0.20 * size,
            stroke_color=edge, stroke_width=2.8,
            fill_color=fill, fill_opacity=1.0,
        )
        self.label = MathTex(label, font_size=38 * (size / 0.52),
                             color="#FFE7C4")
        max_h, max_w = 0.52 * size, 0.74 * size
        if self.label.height > max_h:
            self.label.scale(max_h / self.label.height)
        if self.label.width > max_w:
            self.label.scale(max_w / self.label.width)
        self.label.move_to(self.box)
        self.add(self.box, self.label)


class TorqueMeter(VGroup):
    """Compact semicircular torque dial with a needle and integer readout.

    Positive values are blue (LEFT-side weights, pulling down), negative values
    red (RIGHT-side weights, pulling up).  ``anim_to(value)`` returns an
    animation that swings the needle and updates the readout; ``value`` is
    updated immediately so callers can chain the next animation.
    """

    def __init__(self, value: int = 0, vmin: int = -20, vmax: int = 20,
                 radius: float = 0.36, label: str = "torque",
                 readout_fs: float = 32, label_fs: float = 18, **kwargs):
        super().__init__(**kwargs)
        if vmax <= vmin:
            raise ValueError("vmax must exceed vmin")
        self.vmin, self.vmax = int(vmin), int(vmax)
        self.value = int(value)
        self.radius = radius
        self.readout_fs = readout_fs
        self.angle_left = 5 * np.pi / 6
        self.angle_right = np.pi / 6
        self.arc = Arc(radius=radius, start_angle=np.pi / 6,
                       angle=2 * np.pi / 3, color=INK, stroke_width=2.4,
                       stroke_opacity=0.75)
        self.ticks = VGroup()
        for i in range(5):
            frac = i / 4.0
            a = self.angle_right + frac * (self.angle_left - self.angle_right)
            r0 = radius - (0.055 if i in (0, 4) else 0.04)
            r1 = radius + 0.02
            self.ticks.add(Line([np.cos(a) * r0, np.sin(a) * r0, 0.0],
                                [np.cos(a) * r1, np.sin(a) * r1, 0.0],
                                color=INK, stroke_width=1.6, stroke_opacity=0.65))
        self.neg_sign = MathTex("-", font_size=26, color=RIGHT_C).move_to(
            [np.cos(self.angle_left) * (radius + 0.16),
             np.sin(self.angle_left) * (radius + 0.16), 0.0])
        self.pos_sign = MathTex("+", font_size=26, color=BLUE).move_to(
            [np.cos(self.angle_right) * (radius + 0.16),
             np.sin(self.angle_right) * (radius + 0.16), 0.0])
        self.needle = Line([0.0, 0.0, 0.0], [0.0, 0.0, 0.0], color=GOLD,
                           stroke_width=3.2)
        self.pin = Dot(point=ORIGIN, radius=0.045, color=GOLD)
        self.readout = MathTex(self._fmt(self.value), font_size=readout_fs,
                               color=self._color(self.value)).move_to([0.0, -0.27 * (readout_fs / 32.0), 0.0])
        self.cap = (caption(label, size=label_fs, color=MUTED).move_to(
            [0.0, radius + 0.20, 0.0]) if label else VMobject())
        self.add(self.arc, self.ticks, self.neg_sign, self.pos_sign,
                 self.cap, self.needle, self.pin, self.readout)
        self._set_needle(self.value)

    @staticmethod
    def _fmt(v: int) -> str:
        return f"+{v}" if v > 0 else str(v)

    @staticmethod
    def _color(v: int) -> str:
        if v > 0:
            return BLUE
        if v < 0:
            return RIGHT_C
        return INK

    def _angle_for(self, v: int) -> float:
        v = max(self.vmin, min(self.vmax, int(v)))
        frac = (v - self.vmin) / float(self.vmax - self.vmin)
        return self.angle_right + frac * (self.angle_left - self.angle_right)

    def _set_needle(self, v: int) -> None:
        a = self._angle_for(v)
        end = [np.cos(a) * self.radius * 0.84, np.sin(a) * self.radius * 0.84, 0.0]
        self.needle.put_start_and_end_on(ORIGIN, end)

    def anim_to(self, v: int, run_time: float = 0.55):
        v = int(v)
        old_angle = self._angle_for(self.value)
        new_angle = self._angle_for(v)
        new_readout = MathTex(self._fmt(v), font_size=self.readout_fs,
                              color=self._color(v)).move_to(self.readout.get_center())
        center = self.get_center()
        anims = AnimationGroup(
            Rotate(self.needle, angle=new_angle - old_angle, about_point=center),
            Transform(self.readout, new_readout),
        )
        self.value = v
        return anims
