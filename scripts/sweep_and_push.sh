#!/usr/bin/env bash
# Run the cube construction for a list of n, saving every verified solution under
# data/cube_solutions/ and a summary line in data/cube_sweep.csv, and commit + push the new
# results at least every PUSH_EVERY seconds so a session failure loses at most that much work.
# Usage: scripts/sweep_and_push.sh "41 42 43 ..."     (n values; skips n already saved)
# Git operations take the lock .git/agent.lock; manual commits should use the same lock:
#   flock .git/agent.lock git commit ...
set -uo pipefail
cd "$(dirname "$0")/.."
PUSH_EVERY=${PUSH_EVERY:-300}
BRANCH=$(git rev-parse --abbrev-ref HEAD)
DIR=data/cube_solutions
CSV=data/cube_sweep.csv
[ -f "$CSV" ] || echo "n,ok,cubes,leftover,seconds" > "$CSV"
last=$(date +%s)
push() {
  flock .git/agent.lock bash -c "git add $DIR $CSV && git commit -qm 'data: cube-construction solutions up to n = $1

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01H563APhxShmEAJZf6ZMGvQ' && for i in 1 2 3 4; do git fetch -q origin master && git merge -q --no-edit FETCH_HEAD && git push -q origin HEAD && git push -q origin HEAD:master && break; sleep \$((2**i)); done" \
    && echo "pushed through n=$1"
}
for n in $1; do
  if [ -f "$DIR/n$(printf %05d "$n").json.gz" ]; then continue; fi
  .venv/bin/python scripts/cube_construct.py "$n" "$n" --timeout 30 --solutions-dir "$DIR" --csv "$CSV"
  now=$(date +%s)
  if [ $((now - last)) -ge "$PUSH_EVERY" ]; then push "$n"; last=$now; fi
done
push "end"
