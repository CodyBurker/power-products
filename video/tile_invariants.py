#!/usr/bin/env python3
"""Tile conservation invariant for the Power Products explainer scenes.

Every number 1 .. 2n is a single physical token.  At every moment it lives in
exactly one place:

    "board"          still on the board / rack as an unassigned number
    "pool"           inside the exponent pool box
    "badge:<base>"   attached to <base> as its exponent badge
    "tile" / "tile:<name>"
                     grouped inside a movable tile / card (S07's column-3 tile)
    "ladder" / "ladder:<name>"
                     parked on a ladder diagram (S05's odd / even ladders)

A scene must NEVER FadeIn a fresh badge copy while the original token still
exists.  An exponent assignment is a physical move of the SAME token (e.g. a
Manim Transform / MoveAlongPath of the existing NumberTile) and the ledger is
updated as the token changes location.  If a number is duplicated or missing,
``check_tile_conservation`` raises ``TileConservationError`` with a readable
diff (missing list, duplicated number -> locations, active-by-location map).

How future S0x scenes use it
----------------------------
1. In the scene, create one ledger for the full range::

       from tile_invariants import TileLedger
       self.ledger = TileLedger(range(1, 2 * n + 1))   # initial="board"

2. Keep ONE mobject per number (``self.tiles[m]``).  Never construct a visible
   duplicate tile/badge.  Animate the existing mobject with ``Transform`` or
   ``MoveAlongPath`` and update the ledger::

       self.ledger.move(m, "pool")
       self.ledger.move(m, f"badge:{base}")

3. Call ``self.ledger.check()`` after each assignment beat and at the end of
   the scene.  Write a small JSON audit from the scene (see S04's
   ``build/tile_audit.json``) and require it in the QA gate.

4. In the scene's QA gate, call ``check_tile_conservation(registry)`` on the
   ledger snapshot (or a static plan registry) and fail the gate if it raises.
   ``selftest()`` proves the checker catches duplicates, gaps and bad locations.

Registry formats accepted by ``check_tile_conservation``
--------------------------------------------------------
* a ``TileLedger``;
* a mapping ``{number: location}``;
* a mapping ``{location: iterable_of_numbers}``;
* an iterable of ``(number, location)`` records (duplicates allowed, so the
  checker can report them).

``expected`` defaults to ``1 .. max(number)``; pass the explicit number range
when a trailing number could be missing.
"""

from __future__ import annotations

from collections import Counter
from typing import Iterable, Mapping


class TileConservationError(AssertionError):
    """Raised when a number is duplicated, missing, unexpected or misplaced."""


def validate_location(location: str) -> str:
    """Return the normalized location string or raise ValueError."""
    if location in ("board", "pool", "ladder", "tile"):
        return location
    if isinstance(location, str) and location.startswith("badge:"):
        base = location.split(":", 1)[1]
        if base.isdigit():
            return location
    if isinstance(location, str) and location.startswith(("ladder:", "tile:")):
        name = location.split(":", 1)[1]
        if name and all(ch.isalnum() or ch in "_-" for ch in name):
            return location
    raise ValueError(
        f"invalid tile location {location!r}; expected 'board', 'pool', "
        "'ladder:[:name]', 'tile:[:name]' or 'badge:<positive base>'"
    )


def _normalize_registry(registry):
    records = []
    if isinstance(registry, TileLedger):
        records = [(int(n), validate_location(loc)) for n, loc in registry.entries]
        expected = list(registry.expected)
        return records, expected
    if isinstance(registry, Mapping):
        keys = list(registry.keys())
        if keys and all(isinstance(k, str) for k in keys) and any(
            k in ("board", "pool", "ladder", "tile") or k.startswith("badge:")
            or k.startswith("ladder:") or k.startswith("tile:") for k in keys
        ):
            # {location: [numbers]}
            for loc, nums in registry.items():
                validate_location(loc)
                for n in nums:
                    records.append((int(n), loc))
        else:
            # {number: location}
            for n, loc in registry.items():
                records.append((int(n), validate_location(str(loc))))
        return records, None
    # iterable of (number, location)
    for item in registry:
        n, loc = item
        records.append((int(n), validate_location(str(loc))))
    return records, None


def check_tile_conservation(registry, expected: Iterable[int] | None = None) -> dict:
    """Verify every expected number appears exactly once among active tiles.

    Returns ``{number: location}`` on success (usable as a registry snapshot).
    Raises ``TileConservationError`` with a readable diff otherwise.
    """
    records, ledger_expected = _normalize_registry(registry)
    if expected is None:
        expected = ledger_expected
    if expected is None:
        seen_max = max((n for n, _ in records), default=0)
        expected = range(1, seen_max + 1)
    expected_set = sorted(set(int(n) for n in expected))

    num_counts = Counter(n for n, _ in records)
    by_number = {}
    for n, loc in records:
        by_number.setdefault(n, []).append(loc)
    by_location = {}
    for n, loc in records:
        by_location.setdefault(loc, []).append(n)

    missing = [n for n in expected_set if num_counts[n] == 0]
    duplicated = {n: by_number[n] for n in sorted(num_counts) if num_counts[n] > 1}
    unexpected = sorted(n for n in num_counts if n not in set(expected_set))

    if missing or duplicated or unexpected:
        lines = ["tile conservation violated"]
        lines.append(
            f"  expected {len(expected_set)} unique numbers"
            + (f" in {expected_set[0]}..{expected_set[-1]}" if expected_set else "")
        )
        lines.append(
            f"  missing ({len(missing)}): "
            + (", ".join(str(n) for n in missing) if missing else "none")
        )
        if duplicated:
            dup_txt = "; ".join(
                f"{n} appears {len(locs)}x at {locs}"
                for n, locs in duplicated.items()
            )
            lines.append(f"  duplicated ({len(duplicated)}): {dup_txt}")
        else:
            lines.append("  duplicated (0): none")
        if unexpected:
            lines.append("  unexpected: " + ", ".join(str(n) for n in unexpected))
        loc_txt = "; ".join(
            f"{loc}: {sorted(nums)}" for loc, nums in sorted(by_location.items())
        )
        lines.append(f"  active by location: {loc_txt}")
        raise TileConservationError("\n".join(lines))

    return {n: by_number[n][0] for n in expected_set}


class TileLedger:
    """Mutable record of one active token per number and its current location."""

    def __init__(self, numbers: Iterable[int], initial: str | None = "board"):
        self.expected = sorted(set(int(n) for n in numbers))
        self.entries: list[list] = []  # [number, location]
        self.history: list[tuple] = []
        if initial is not None:
            validate_location(initial)
            for n in self.expected:
                self.entries.append([n, initial])
            self.check()

    def place(self, number: int, location: str) -> None:
        """Add a new active token.  Duplicates are recorded and caught by check()."""
        validate_location(location)
        number = int(number)
        self.entries.append([number, location])
        self.history.append(("place", number, location))

    def move(self, number: int, new_location: str) -> tuple[str, str]:
        """Move the unique active token for ``number`` to ``new_location``."""
        validate_location(new_location)
        number = int(number)
        matches = [e for e in self.entries if e[0] == number]
        if len(matches) != 1:
            self.check()  # raises a readable diff for missing/duplicated tokens
            raise TileConservationError(
                f"cannot move {number}: found {len(matches)} active tokens"
            )
        old = matches[0][1]
        matches[0][1] = new_location
        self.history.append(("move", number, old, new_location))
        return old, new_location

    def location_of(self, number: int) -> str:
        matches = [e for e in self.entries if e[0] == int(number)]
        if len(matches) != 1:
            self.check()
            raise TileConservationError(
                f"expected exactly one token for {number}, got {len(matches)}"
            )
        return matches[0][1]

    def check(self, expected: Iterable[int] | None = None) -> dict:
        return check_tile_conservation(
            self, expected=self.expected if expected is None else expected
        )

    def locations(self) -> dict:
        return self.check()

    def by_location(self) -> dict:
        locs = self.check()
        out: dict[str, list[int]] = {}
        for n, loc in locs.items():
            out.setdefault(loc, []).append(n)
        return {loc: sorted(nums) for loc, nums in sorted(out.items())}

    def summary(self) -> str:
        locs = self.by_location()
        return "; ".join(f"{loc}={nums}" for loc, nums in locs.items())


def selftest() -> None:
    """Negative tests proving the checker rejects duplicates, gaps, bad locations."""
    ok = TileLedger(range(1, 5))
    ok.move(2, "pool")
    ok.move(3, "badge:1")
    ok.move(4, "tile")
    assert ok.locations()[3] == "badge:1"
    assert ok.locations()[4] == "tile"

    # duplicate: number 2 appears in pool and on the board
    dup = list(ok.entries) + [[2, "board"]]
    try:
        check_tile_conservation(dup, expected=range(1, 5))
    except TileConservationError as exc:
        assert "duplicated" in str(exc) and "2 appears 2x" in str(exc), str(exc)
    else:
        raise AssertionError("duplicate registry was not rejected")

    # missing: number 4 removed
    missing = [[n, loc] for n, loc in ok.entries if n != 4]
    try:
        check_tile_conservation(missing, expected=range(1, 5))
    except TileConservationError as exc:
        assert "missing (1): 4" in str(exc), str(exc)
    else:
        raise AssertionError("missing registry was not rejected")

    # invalid location
    try:
        validate_location("shelf")
    except ValueError:
        pass
    else:
        raise AssertionError("invalid location was not rejected")


if __name__ == "__main__":
    selftest()
    print("[tile_invariants] selftest OK")
