#!/usr/bin/env bash
# Retry n values that have no stored solution, varying the reserve size and the repair timeout.
# Usage: scripts/retry_failed.sh "176 206 ..."   (skips n already saved; commits + pushes each hit)
set -uo pipefail
cd "$(dirname "$0")/.."
DIR=data/cube_solutions
CSV=data/cube_sweep.csv
for n in $1; do
  f="$DIR/n$(printf %05d "$n").json.gz"
  for r in 8 24 12 20 32 40; do
    [ -f "$f" ] && break
    .venv/bin/python scripts/cube_construct.py "$n" "$n" --reserve "$r" --timeout 120 \
      --solutions-dir "$DIR" --csv "$CSV"
  done
  if [ -f "$f" ]; then
    flock .git/agent.lock bash -c "git add $f $CSV && git commit -qm 'data: cube-construction solution for n = $n (retry)

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01H563APhxShmEAJZf6ZMGvQ' && for i in 1 2 3 4; do git fetch -q origin master && git merge -q --no-edit FETCH_HEAD && git push -q origin HEAD && git push -q origin HEAD:master && break; sleep \$((2**i)); done"
  fi
done
