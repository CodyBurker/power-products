#!/usr/bin/env python3
"""Stitch the 22-scene Power Products explainer into one 1080p60 master.

Inputs are the per-scene preview renders (21 files; S02+S03 are combined).
Output: output/PowerProducts_explainer_1080p.mp4 plus a contact sheet.

Pipeline, per segment:
  * video: fps=60 (30 fps sources duplicated), 1920x1080, yuv420p, H.264 High,
    CRF 18, tune animation, closed GOP every 2 s;
  * audio: uniform +1.0 dB gain, 20 ms fade in/out at the segment edges (pop
    control), padded/trimmed to the exact video frame duration, AAC 192 kbit/s
    48 kHz stereo;
  * exact per-segment durations (frames/60) so joins stay frame-accurate.

Then stream-copy concatenation (concat demuxer), MP4 chapters per scene,
faststart, and a 7x3 labelled contact sheet (PIL).
"""
import json
import os
import re
import shutil
import subprocess
import sys

WORK = "/home/cody/work"
REPO = "/home/cody/work/pp-stitch"
OUTDIR = os.path.join(REPO, "output")
PARTS = os.path.join(OUTDIR, ".parts")
SCRIPT_MD = os.path.join(REPO, "research/beautiful/EXPLAINER_SCRIPT.md")

FPS = 60
GAIN_DB = 1.0
FADE = 0.02
CRF = "18"
PRESET = "fast"

# (segment id, scene ids for the script timing table, input path)
SEGMENTS = [
    ("S01", ["S01"], f"{WORK}/pp-video/video/s01/build/S01_preview.mp4"),
    ("S02_S03", ["S02", "S03"], f"{WORK}/pp-video/video/s02_s03/build/S02_S03_preview.mp4"),
    ("S04", ["S04"], f"{WORK}/pp-s04/video/s04/build/S04_preview.mp4"),
    ("S05", ["S05"], f"{WORK}/pp-s05r/video/s05/build/S05_preview.mp4"),
]
for n in range(6, 23):
    SEGMENTS.append((f"S{n:02d}", [f"S{n:02d}"], f"{WORK}/pp-s{n:02d}/video/s{n:02d}/build/S{n:02d}_preview.mp4"))


def run(cmd, capture=True):
    p = subprocess.run(cmd, stdout=subprocess.PIPE if capture else None,
                       stderr=subprocess.PIPE if capture else None, text=True)
    if p.returncode != 0:
        sys.stderr.write("CMD FAILED: " + " ".join(cmd) + "\n" + (p.stderr or "")[-3000:] + "\n")
        raise SystemExit(1)
    return p


def probe(path):
    out = run(["ffprobe", "-v", "error", "-print_format", "json",
               "-show_format", "-show_streams", path]).stdout
    return json.loads(out)


def parse_script():
    """Return {scene: (title, duration_s)} from the Timing record table."""
    txt = open(SCRIPT_MD, encoding="utf-8").read()
    m = re.search(r"<!-- TIMING:BEGIN -->(.*?)<!-- TIMING:END -->", txt, re.S)
    block = m.group(1) if m else txt
    scenes = {}
    for line in block.splitlines():
        row = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(row) >= 6 and re.fullmatch(r"S\d\d", row[0]):
            mm, ss = row[4].split(":")
            scenes[row[0]] = (row[1], int(mm) * 60 + int(ss))
    return scenes


def encode_part(seg_id, path, dst):
    info = probe(path)
    v = next(s for s in info["streams"] if s["codec_type"] == "video")
    a = next(s for s in info["streams"] if s["codec_type"] == "audio")
    num, den = (int(x) for x in v["r_frame_rate"].split("/"))
    in_fps = num / den
    nb = int(v.get("nb_frames") or round(float(v["duration"]) * in_fps))
    dur = nb / in_fps                     # exact video length of the source
    out_frames = round(dur * FPS)
    dur = out_frames / FPS                # exact length after fps=60
    fade_st = max(0.0, dur - FADE)
    vf = (f"fps={FPS}:round=near,scale=1920:1080:flags=lanczos,"
          f"format=yuv420p,setsar=1")
    af = (f"volume={GAIN_DB}dB,afade=t=in:st=0:d={FADE},"
          f"afade=t=out:st={fade_st:.6f}:d={FADE},"
          f"apad=whole_dur={dur:.6f},atrim=0:{dur:.6f},asetpts=N/SR/TB")
    cmd = [
        "ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", path,
        "-vf", vf, "-af", af,
        "-c:v", "libx264", "-preset", PRESET, "-crf", CRF,
        "-tune", "animation", "-profile:v", "high", "-level", "4.2",
        "-pix_fmt", "yuv420p", "-r", str(FPS), "-g", str(FPS * 2),
        "-keyint_min", str(FPS), "-bf", "2",
        "-c:a", "aac", "-b:a", "192k", "-ar", "48000", "-ac", "2",
        "-t", f"{dur:.6f}", "-map_metadata", "-1", "-movflags", "+faststart",
        dst,
    ]
    run(cmd)
    pinfo = probe(dst)
    pv = next(s for s in pinfo["streams"] if s["codec_type"] == "video")
    pa = next(s for s in pinfo["streams"] if s["codec_type"] == "audio")
    return {
        "seg": seg_id, "src": path, "part": dst,
        "src_fps": in_fps, "src_frames": nb, "src_dur": nb / in_fps,
        "frames": int(pv["nb_frames"]), "dur": int(pv["nb_frames"]) / FPS,
        "v_dur": float(pv["duration"]), "a_dur": float(pa["duration"]),
        "size": os.path.getsize(dst),
    }


def chapters_meta(parts, script):
    lines = [";FFMETADATA1", "title=Power Products — Coins, crumbs, change"]
    t = 0.0
    for p in parts:
        titles = " / ".join(script.get(s, (s, 0))[0] for s in p["scenes"])
        sid = p["seg"].replace("_", "+")
        start = int(round(t * 1000))
        end = int(round((t + p["dur"]) * 1000))
        lines += ["[CHAPTER]", "TIMEBASE=1/1000", f"START={start}", f"END={end}",
                  f"title={sid} — {titles}"]
        t += p["dur"]
    return "\n".join(lines) + "\n", t


def make_contact_sheet(parts, script):
    from PIL import Image, ImageDraw, ImageFont
    frames_dir = os.path.join(PARTS, "frames")
    os.makedirs(frames_dir, exist_ok=True)
    panels = []
    for p in parts:
        seek = p["dur"] * 0.45
        fpath = os.path.join(frames_dir, p["seg"] + ".png")
        run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-ss", f"{seek:.3f}",
             "-i", p["part"], "-frames:v", "1", "-vf", "scale=480:270", fpath])
        panels.append((p, fpath))
    cols, rows = 7, 3
    pw, ph, lh = 480, 270, 46
    sheet = Image.new("RGB", (cols * pw, rows * (ph + lh)), (18, 18, 22))
    draw = ImageDraw.Draw(sheet)
    font_path = "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"
    f1 = ImageFont.truetype(font_path, 17)
    f2 = ImageFont.truetype(font_path, 12)
    for i, (p, fpath) in enumerate(panels):
        r, c = divmod(i, cols)
        x, y = c * pw, r * (ph + lh)
        img = Image.open(fpath).convert("RGB")
        sheet.paste(img, (x, y))
        sid = p["seg"].replace("_", "+")
        titles = " / ".join(script.get(s, (s, 0))[0] for s in p["scenes"])
        draw.text((x + 8, y + ph + 6), f"{sid} — {titles}"[:52], fill=(240, 240, 245), font=f1)
        draw.text((x + 8, y + ph + 26), f"{p['dur']:.1f} s  ·  {p['src_fps']:.0f} fps src",
                  fill=(150, 155, 170), font=f2)
    out = os.path.join(OUTDIR, "PowerProducts_explainer_contact_sheet.jpg")
    sheet.save(out, quality=88)
    return out


def main():
    script = parse_script()
    os.makedirs(PARTS, exist_ok=True)
    if "--reuse" not in sys.argv:
        for f in os.listdir(PARTS):
            fp = os.path.join(PARTS, f)
            if os.path.isfile(fp):
                os.remove(fp)

    parts, segs = [], []
    print(f"{'seg':8s} {'src_fps':>7s} {'src_dur':>8s} {'out_frames':>10s} {'out_dur':>8s} {'a_dur':>8s}  status")
    for seg_id, scenes, path in SEGMENTS:
        if not os.path.isfile(path):
            print(f"MISSING {seg_id}: {path}")
            raise SystemExit(1)
        dst = os.path.join(PARTS, f"{seg_id}.mp4")
        if "--reuse" in sys.argv and os.path.isfile(dst):
            pinfo = probe(dst)
            pv = next(s for s in pinfo["streams"] if s["codec_type"] == "video")
            pa = next(s for s in pinfo["streams"] if s["codec_type"] == "audio")
            src = probe(path)
            sv = next(s for s in src["streams"] if s["codec_type"] == "video")
            num, den = (int(x) for x in sv["r_frame_rate"].split("/"))
            in_fps = num / den
            nb = int(sv.get("nb_frames") or round(float(sv["duration"]) * in_fps))
            p = {"seg": seg_id, "src": path, "part": dst, "src_fps": in_fps,
                 "src_frames": nb, "src_dur": nb / in_fps,
                 "frames": int(pv["nb_frames"]), "dur": int(pv["nb_frames"]) / FPS,
                 "v_dur": float(pv["duration"]), "a_dur": float(pa["duration"]),
                 "size": os.path.getsize(dst)}
        else:
            p = encode_part(seg_id, path, dst)
        p["scenes"] = scenes
        parts.append(p)
        segs.extend(("+".join(scenes), p["dur"]))
        sdur = sum(script.get(s, (s, 0))[1] for s in scenes)
        delta = p["dur"] - sdur
        flag = "MISMATCH" if abs(delta) > 1 else "ok"
        print(f"{seg_id:8s} {p['src_fps']:7.0f} {p['src_dur']:8.3f} {p['frames']:10d} "
              f"{p['dur']:8.3f} {p['a_dur']:8.3f}  script={sdur}s delta={delta:+.2f}s {flag}")

    total = sum(p["dur"] for p in parts)
    print(f"TOTAL duration {total:.3f} s = {int(total)//60}:{total%60:06.3f} "
          f"({len(parts)} files, {sum(p['frames'] for p in parts)} frames @ {FPS} fps)")

    # concat list
    lst = os.path.join(PARTS, "concat.txt")
    with open(lst, "w", encoding="utf-8") as fh:
        for p in parts:
            fh.write(f"file '{p['part']}'\n")

    meta_txt, chap_total = chapters_meta(parts, script)
    meta = os.path.join(PARTS, "chapters.ffmeta")
    with open(meta, "w", encoding="utf-8") as fh:
        fh.write(meta_txt)

    master = os.path.join(OUTDIR, "PowerProducts_explainer_1080p.mp4")
    run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
         "-f", "concat", "-safe", "0", "-i", lst,
         "-i", meta,
         "-map", "0:v:0", "-map", "0:a:0", "-map_metadata", "1", "-map_chapters", "1",
         "-c", "copy", "-movflags", "+faststart", master])

    sheet = make_contact_sheet(parts, script)
    print(f"MASTER {master} {os.path.getsize(master)} bytes")
    print(f"CONTACT {sheet} {os.path.getsize(sheet)} bytes")
    print(f"CHAPTERS total {chap_total:.3f} s")


if __name__ == "__main__":
    main()
