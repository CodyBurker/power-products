#!/usr/bin/env python3
"""Verified data for S21 -- "What \"checked by a computer\" means".

Sources read-only from the repository (never edited here):

* ``research/beautiful/explainer/data_n3.json`` -- the LEAN literal certificate
  for n = 3 (``certified_n_3`` in ``PowerProducts.lean``).  Every displayed
  integer of the concrete n = 3 witness is derived from this file and the
  equality 4^3 = 2^6 * 1^5 = 64 is re-checked exactly.
* ``PowerProducts.lean`` -- the immutable specification.  The displayed
  ``def PowerProductConjecture`` lines are extracted verbatim and asserted to
  be the two-line statement in the explainer.
* ``research/beautiful/data/audit_coinsn_87324ff.log`` -- the verified audit of
  exp/fc-lean @ 87324ff.  The theorem count (115), the axiom list and the
  proved-theorem name are parsed from the log, and every reported ``#print
  axioms`` line is checked to use only those axioms.

Run:  python video/s21/make_data.py
Writes: video/s21/data/s21_data.json
"""

from __future__ import annotations

import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "data" / "s21_data.json"
N3_LEAN = ROOT / "research/beautiful/explainer/data_n3.json"
SPEC = ROOT / "PowerProducts.lean"
AUDIT_LOG = ROOT / "research/beautiful/data/audit_coinsn_87324ff.log"

THEOREM_NAME = "power_products_coins_notes"
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
STATEMENT_LINES = [
    "def PowerProductConjecture : Prop :=",
    "  \u2200 n : Nat, n \u2265 3 \u2192 Nonempty (Solution n)",
]
THEOREM_LINE = "theorem power_products_coins_notes : PowerProductConjecture"


def extract_statement() -> list[str]:
    """Pull the exact PowerProductConjecture definition out of the spec file."""
    lines = SPEC.read_text().splitlines()
    start = None
    for i, line in enumerate(lines):
        if line.startswith("def PowerProductConjecture : Prop :="):
            start = i
            break
    if start is None:
        raise SystemExit("PowerProductConjecture definition not found in PowerProducts.lean")
    block = lines[start:start + 2]
    if block != STATEMENT_LINES:
        raise SystemExit(
            "unexpected PowerProductConjecture statement in PowerProducts.lean:\n"
            + "\n".join(repr(x) for x in block)
        )
    # The spec's own Solution structure must still be the one referred to.
    joined = "\n".join(lines)
    if "structure Solution (n : Nat) where" not in joined:
        raise SystemExit("Solution structure not found in PowerProducts.lean")
    return block


def read_audit() -> dict:
    text = AUDIT_LOG.read_text()
    m = re.search(
        r"ok: (\d+) theorems, axioms within \{([^}]*)\}", text)
    if not m:
        raise SystemExit("theorem/axiom summary line not found in audit log")
    theorem_count = int(m.group(1))
    axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
    if sorted(axioms) != sorted(ALLOWED_AXIOMS):
        raise SystemExit(f"audit axiom set changed: {axioms}")
    dep_lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    if not dep_lines:
        raise SystemExit("no #print axioms lines found in audit log")
    seen_axioms = set()
    names = []
    owner_is_proved = False
    for name, ax in dep_lines:
        got = [a.strip() for a in ax.split(",") if a.strip()]
        if not set(got) <= set(ALLOWED_AXIOMS):
            raise SystemExit(f"{name} depends on axioms outside {ALLOWED_AXIOMS}: {got}")
        seen_axioms.update(got)
        names.append(name.split(".")[-1])
        if name.split(".")[-1] == THEOREM_NAME:
            owner_is_proved = True
    if not owner_is_proved:
        raise SystemExit(f"{THEOREM_NAME} missing from the audit axioms lines")
    if f"power_products_coins_notes : PowerProductConjecture is PROVED" not in text:
        raise SystemExit("audit log does not record the theorem as PROVED")
    # Every axiom of the allowed set should actually be used by the development.
    if seen_axioms != set(ALLOWED_AXIOMS):
        raise SystemExit(f"audit lines mention axioms {sorted(seen_axioms)}, not {ALLOWED_AXIOMS}")
    return {
        "theorem_count": theorem_count,
        "axioms": axioms,
        "axioms_line": "axioms: " + ", ".join(axioms),
        "printed_theorems": names,
    }


def read_n3() -> dict:
    src = json.loads(N3_LEAN.read_text())
    n = int(src["n"])
    N = 2 * n
    lhs = [(int(b), int(e)) for b, e in src["lhs"]]
    rhs = [(int(b), int(e)) for b, e in src["rhs"]]
    flat = [x for pair in lhs + rhs for x in pair]
    if sorted(flat) != list(range(1, N + 1)):
        raise SystemExit(f"n=3 data is not a permutation of 1..{N}: {flat}")
    lhs_val = 1
    for b, e in lhs:
        lhs_val *= b ** e
    rhs_val = 1
    for b, e in rhs:
        rhs_val *= b ** e
    if lhs_val != rhs_val:
        raise SystemExit(f"n=3 products differ: {lhs_val} != {rhs_val}")
    digits = len(str(lhs_val))
    if digits != int(src["checks"]["product_digits"]):
        raise SystemExit(
            f"product digits mismatch: computed {digits}, data {src['checks']['product_digits']}")
    bases = sorted(b for b, _ in lhs + rhs)
    exps = sorted(e for _, e in lhs + rhs)
    if sorted(bases + exps) != list(range(1, N + 1)):
        raise SystemExit("bases + exponents are not a permutation of 1..2n")
    if sorted(set(bases) | set(exps)) != list(range(1, N + 1)):
        raise SystemExit("a number appears in both roles for n = 3")
    # Side of each exponent token: lhs entries are LEFT, rhs entries are RIGHT.
    sides = {}
    for b, e in lhs:
        sides[e] = {"base": b, "side": "L"}
    for b, e in rhs:
        sides[e] = {"base": b, "side": "R"}
    return {
        "n": n,
        "N": N,
        "lhs": lhs,
        "rhs": rhs,
        "bases": bases,
        "exponents": exps,
        "exp_side": sides,
        "lhs_value": lhs_val,
        "rhs_value": rhs_val,
        "product_digits": digits,
        "source_file": "research/beautiful/explainer/data_n3.json",
        "source_theorem": src["source"]["theorem"],
    }


def main() -> None:
    statement = extract_statement()
    audit = read_audit()
    n3 = read_n3()
    if n3["n"] != 3:
        raise SystemExit("data_n3.json does not describe n = 3")
    if not THEOREM_LINE.startswith("theorem " + THEOREM_NAME):
        raise SystemExit("theorem line / name mismatch")
    data = {
        "scene": "S21",
        "statement_lines": statement,
        "theorem_line": THEOREM_LINE,
        "theorem_name": THEOREM_NAME,
        "axioms": audit["axioms"],
        "axioms_line": audit["axioms_line"],
        "theorem_count": audit["theorem_count"],
        "audit_log": "research/beautiful/data/audit_coinsn_87324ff.log",
        "n3": n3,
        "map_label": "script \u2194 Lean map:",
        "map_file": "LEAN_MAP.md",
        "map_caption": "script \u2194 Lean map: LEAN_MAP.md",
    }
    if data["map_caption"] != f"{data['map_label']} {data['map_file']}":
        raise SystemExit("map caption does not match its label + file name")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(f"[data] statement extracted verbatim from PowerProducts.lean:")
    for line in statement:
        print("   ", line)
    print(f"[data] theorem {THEOREM_NAME} : PowerProductConjecture, PROVED; "
          f"{audit['theorem_count']} theorems on {audit['axioms_line']}")
    print(f"[data] n=3 from data_n3.json: {n3['lhs']} vs {n3['rhs']} -> "
          f"{n3['lhs_value']} = {n3['rhs_value']} ({n3['product_digits']} digits)")
    print(f"[data] bases={n3['bases']} exponents={n3['exponents']} "
          f"exp_side={n3['exp_side']}")
    print(f"[data] wrote {OUT}")


if __name__ == "__main__":
    main()
