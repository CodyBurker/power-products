#!/usr/bin/env python3
"""Extract timestamped frames and assemble review/delivery contact sheets."""

from __future__ import annotations

import argparse
import shutil
import subprocess
import tempfile
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent


def fmt(t: float) -> str:
    m = int(t // 60)
    s = t - 60 * m
    return f"{m}:{s:05.2f}"


def extract(video: Path, t: float, out: Path, width: int) -> Image.Image:
    cmd = [
        "ffmpeg", "-y", "-loglevel", "error", "-ss", f"{t:.3f}", "-i", str(video),
        "-frames:v", "1", "-vf", f"scale={width}:-2", str(out),
    ]
    subprocess.run(cmd, check=True)
    return Image.open(out).convert("RGB")


def make_sheet(video: Path, times: list[float], out: Path, cols: int = 4,
               tile_width: int = 480, title: str | None = None) -> None:
    tmp = Path(tempfile.mkdtemp(prefix="s01_sheet_"))
    try:
        frames = []
        for i, t in enumerate(times):
            img = extract(video, t, tmp / f"f{i:03d}.png", tile_width)
            frames.append((t, img))
        w, h = frames[0][1].size
        label_h = 34
        pad = 10
        header_h = 54 if title else 0
        rows = (len(frames) + cols - 1) // cols
        sheet_w = cols * w + (cols + 1) * pad
        sheet_h = header_h + rows * (h + label_h) + (rows + 1) * pad
        sheet = Image.new("RGB", (sheet_w, sheet_h), "#101010")
        draw = ImageDraw.Draw(sheet)
        try:
            font = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", 22)
            hfont = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", 30)
        except Exception:
            font = ImageFont.load_default()
            hfont = font
        if title:
            draw.text((pad, 12), title, fill="#F0AC5F", font=hfont)
        for idx, (t, img) in enumerate(frames):
            r, c = divmod(idx, cols)
            x = pad + c * (w + pad)
            y = header_h + pad + r * (h + label_h + pad)
            sheet.paste(img, (x, y))
            draw.rectangle([x, y + h, x + w, y + h + label_h], fill="#1C1C1C")
            draw.text((x + 8, y + h + 5), f"t = {t:6.2f}s  ({fmt(t)})", fill="#F3F0E9", font=font)
        out.parent.mkdir(parents=True, exist_ok=True)
        sheet.save(out, quality=92)
        print(f"[sheet] {out}  ({len(frames)} frames, {sheet_w}x{sheet_h})")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--video", type=Path, required=True)
    ap.add_argument("--times", required=True, help="comma-separated seconds")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cols", type=int, default=4)
    ap.add_argument("--tile-width", type=int, default=480)
    ap.add_argument("--title", default=None)
    args = ap.parse_args()
    times = [float(x) for x in args.times.split(",") if x.strip()]
    make_sheet(args.video, times, args.out, cols=args.cols,
               tile_width=args.tile_width, title=args.title)


if __name__ == "__main__":
    main()
