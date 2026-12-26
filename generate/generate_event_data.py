#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# ///
"""Generate untrusted candidate gap-8 lower-member data for the Lean checker.

The only input read by this program is the independent audit's Route A pair CSV.  Lean
independently checks the emitted list against `Pair` over the full finite range.
"""

from __future__ import annotations

import csv
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "audit/data/pairs_route_a.csv"
OUTPUT = ROOT / "Gap8/Generated/EventData.lean"


def read_events() -> list[int]:
    with INPUT.open(newline="", encoding="utf-8") as source:
        rows = list(csv.DictReader(source))
    if not rows or set(rows[0]) != {"event_index", "lower_member"}:
        raise ValueError("unexpected Route A CSV header")
    events = [int(row["lower_member"]) for row in rows]
    indexes = [int(row["event_index"]) for row in rows]
    if indexes != list(range(1, len(events) + 1)):
        raise ValueError("event indexes are not consecutive")
    if len(events) != 640 or any(left >= right for left, right in zip(events, events[1:])):
        raise ValueError("candidate data is not the expected increasing 640-event prefix")
    return events


def render(events: list[int]) -> str:
    rows = ["  " + ", ".join(str(value) for value in events[start : start + 10])
            for start in range(0, len(events), 10)]
    body = ",\n".join(rows)
    return f"""import Gap8.Definitions

namespace Gap8.Generated

/-- Untrusted candidate lower members emitted deterministically from the Route A sieve. -/
def generatedEvents : List ℕ := [
{body}
]

end Gap8.Generated
"""


def main() -> None:
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(render(read_events()), encoding="utf-8")


if __name__ == "__main__":
    main()
