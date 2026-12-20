#!/usr/bin/env python3
"""Timing record for EXPLAINER_SCRIPT.md.

Counts the words of the SPOKEN column of every scene table, adds the `PAUSE n s` marks of the
ON SCREEN column and a fixed transition per scene, converts at WPM words per minute, writes the
time range into each scene's `**Time:** … ·` line and the table between the TIMING markers.
Usage (repository root):  python3 research/beautiful/explainer/timing.py [--check]
"""
import re, sys, os

WPM = 150
TRANSITION_S = 2
PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "EXPLAINER_SCRIPT.md")


def mmss(t):
    t = int(round(t))
    return f"{t // 60}:{t % 60:02d}"


def main():
    src = open(PATH).read()
    parts = re.split(r"(?m)^(### S\d\d — .*)$", src)
    head, scenes = parts[0], []
    for i in range(1, len(parts), 2):
        scenes.append([parts[i], parts[i + 1]])
    rows, t = [], 0.0
    for sc in scenes:
        title, body = sc
        words, pause = 0, 0
        for line in body.split("\n## ")[0].splitlines():
            if not line.startswith("| ") or line.startswith("| SPOKEN") or line.startswith("|---"):
                continue
            cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
            if len(cells) != 2:
                raise SystemExit(f"bad table row in {title}: {line[:60]}")
            spoken, screen = cells
            words += len(re.findall(r"[A-Za-z0-9’'-]+", spoken))
            pause += sum(int(x) for x in re.findall(r"PAUSE (\d+) s", screen))
        dur = words / WPM * 60 + pause + TRANSITION_S
        start, t = t, t + dur
        sid = title.split()[1]
        rows.append((sid, title.split("— ", 1)[1], words, pause, dur, start, t))
        sc[1] = re.sub(r"\*\*Time:\*\* [^·\n]*·", f"**Time:** {mmss(start)}–{mmss(t)} ·", body, count=1)
    total_w = sum(r[2] for r in rows); total_p = sum(r[3] for r in rows)
    table = ["| scene | title | spoken words | pauses (s) | duration | range |", "|---|---|---|---|---|---|"]
    for sid, ti, w, p, d, a, b in rows:
        table.append(f"| {sid} | {ti} | {w} | {p} | {mmss(d)} | {mmss(a)}–{mmss(b)} |")
    table.append(f"| **total** | {len(rows)} scenes | **{total_w}** | **{total_p}** | **{mmss(t)}** | |")
    table.append("")
    table.append(f"Speech {mmss(total_w / WPM * 60)} at {WPM} wpm + pauses {mmss(total_p)} + "
                 f"transitions {mmss(TRANSITION_S * len(rows))} = **{mmss(t)}** "
                 f"({t / 60:.1f} min; target 20–30 min: {'OK' if 20 * 60 <= t <= 30 * 60 else 'OUT OF RANGE'}).")
    out = head + "".join(a + b for a, b in scenes)
    out = re.sub(r"<!-- TIMING:BEGIN -->.*<!-- TIMING:END -->",
                 "<!-- TIMING:BEGIN -->\n" + "\n".join(table) + "\n<!-- TIMING:END -->", out, flags=re.S)
    if "--check" not in sys.argv:
        open(PATH, "w").write(out)
    print("\n".join(table))


if __name__ == "__main__":
    main()
