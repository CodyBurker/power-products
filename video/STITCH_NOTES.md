# STITCH_NOTES — Power Products explainer master cut

Final assembly of the 22-scene explainer (revised `research/beautiful/EXPLAINER_SCRIPT.md`)
from the per-scene preview renders. Built by `video/stitch_master.py` on branch
`video/master-cut` (2026-12-21).

Output: `output/PowerProducts_explainer_1080p.mp4` (150,320,167 bytes ≈ 143 MiB; 21:50.88).
Contact sheet: `output/PowerProducts_explainer_contact_sheet.jpg` (7×3, one frame per file).
`output/` is gitignored; the master is not committed.

## Master specification

| property | value |
|---|---|
| container | MP4, faststart (`moov` before mdat) |
| video | H.264 High @ level 4.2, 1920×1080, yuv420p, 60 fps CFR, CRF 18, tune animation, GOP 120 (keyframe every 2 s), bf 2 |
| audio | AAC 192 kbit/s, 48 kHz stereo |
| duration | 1310.883 s video (78,653 frames), 1310.903 s container |
| loudness | −15.9 LUFS integrated, LRA 2.3 LU, true peak −3.0 dBFS |
| chapters | 21 (one per segment; S02+S03 share a chapter), cumulative durations |

### Frame rate and audio choices

* **60 fps uniform.** 18 of the 21 input files are 60 fps; S01, S02+S03 and S04 are 30 fps.
  The master runs at 60 fps and the three 30 fps segments are converted with `fps=60`
  (frame duplication, no motion interpolation — interpolation would invent artefacts on
  Manim's sharp text and vector edges and could alter timing). Output is exact 2× frame
  duplication for those segments.
* **Loudness.** All 21 inputs measured −16.71 to −17.30 LUFS integrated (spread 0.6 LU) and
  −4.41 to −3.95 dBTP, i.e. they are already level-matched. A single uniform **+1.0 dB**
  gain is applied to every segment instead of per-scene dynamic loudnorm, keeping scene
  relative level and avoiding pumping. Result: −15.9 LUFS, −3.0 dBTP.
* **Cuts.** Each segment gets a 20 ms fade-in and 20 ms fade-out on audio (pop control) and
  is padded/trimmed to its exact video frame duration (frames/60) so joins are sample-accurate.
  No crossfades are added; scenes already end on their own transition hold.

## Per-scene duration check

Script duration = header time range in `EXPLAINER_SCRIPT.md` (the timing table rounds to
whole seconds; header ranges are used here). Actual = master part duration after 60 fps
normalisation. S02 and S03 arrive as one combined file (S02 0:33 + S03 1:06 = 99 s script).

| scene | script range | script (s) | actual (s) | delta (s) | flag |
|---|---|---|---:|---:|---:|---|
| S01 | 0:00–1:25 | 85 | 80.067 | −4.93 | mismatch |
| S02+S03 | 1:25–3:04 | 99 | 105.300 | +6.30 | mismatch |
| S04 | 3:04–5:14 | 130 | 125.300 | −4.70 | mismatch |
| S05 | 5:14–6:16 | 62 | 58.083 | −3.92 | mismatch |
| S06 | 6:16–7:43 | 87 | 89.250 | +2.25 | mismatch |
| S07 | 7:43–8:51 | 68 | 64.500 | −3.50 | mismatch |
| S08 | 8:51–9:41 | 50 | 44.983 | −5.02 | mismatch |
| S09 | 9:41–10:35 | 54 | 52.617 | −1.38 | mismatch |
| S10 | 10:35–11:22 | 47 | 44.700 | −2.30 | mismatch |
| S11 | 11:22–12:55 | 93 | 86.833 | −6.17 | mismatch |
| S12 | 12:55–14:10 | 75 | 73.800 | −1.20 | mismatch |
| S13 | 14:10–15:27 | 77 | 72.583 | −4.42 | mismatch |
| S14 | 15:27–15:57 | 30 | 27.967 | −2.03 | mismatch |
| S15 | 15:57–16:33 | 36 | 32.767 | −3.23 | mismatch |
| S16 | 16:33–17:59 | 86 | 81.250 | −4.75 | mismatch |
| S17 | 17:59–18:50 | 51 | 50.867 | −0.13 | ok |
| S18 | 18:50–20:10 | 80 | 76.750 | −3.25 | mismatch |
| S19 | 20:10–20:49 | 39 | 41.500 | +2.50 | mismatch |
| S20 | 20:49–21:26 | 37 | 39.417 | +2.42 | mismatch |
| S21 | 21:26–21:54 | 28 | 25.950 | −2.05 | mismatch |
| S22 | 21:54–22:33 | 39 | 36.400 | −2.60 | mismatch |
| **total** | **0:00–22:33** | **1353** | **1310.883** | **−42.12** | 3.1 % short |

20 of 21 segments differ from the script timing record by more than 1 s (only S17 matches
within 1 s); the master is **21:50.9 instead of 22:33**, 42 s shorter in total. The rendered
audio is faster than the script's 150 wpm estimate / pause budget. All input files were
present, decodable, and technically consistent; no scene was omitted. The scene renders are
the authoritative timing for the cut; if the exact script timings are wanted, the narration
would need re-timing (not done here).

## Input probe summary

All 21 inputs: H.264 High, 1920×1080, yuv420p, AAC 48 kHz stereo. S01, S02+S03, S04 = 30 fps
(2402, 3159, 3759 frames); S05–S22 = 60 fps. Input audio already level-matched (see above).

## Caveats

* The four joins around S05→S06, S06→S07, S07→S08 and S08→S09 (30 fps→60 fps transition
  onwards) carry a 0.33 ms PTS rounding trim from concat timestamping (5 ticks at 1/15360);
  total drift 1.3 ms over the whole master, no frame dropped, undetectable in playback.
  `r_frame_rate` is 60/1; `avg_frame_rate` reads 59.998 because of these trims plus AAC tail.
* Audio track is 21 ms longer than video (AAC frame padding at the tail): container duration
  1310.903 s vs video 1310.883 s. Harmless trailing silence.
* Chapters come from cumulative scene durations and are stored as MP4 chapter atoms; some
  players ignore them. Chapter titles use the scene header titles; the combined S02+S03
  chapter is titled "S02+S03 — A bigger solution / One prime at a time".
* The contact-sheet frame is taken at 45 % of each segment, scaled to 480×270; labels are
  truncated to 52 characters.
* Chapter/timestamp metadata used the segment durations; the master's own 60 fps parts are
  intermediate encodes (`output/.parts/`, gitignored) from which the final is stream-copied,
  so there is a single H.264 encode generation — no generation loss beyond the input previews.
