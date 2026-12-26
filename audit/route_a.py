#!/usr/bin/env python3
"""Route A: a full, ordinary Eratosthenes sieve for gap-8 lower members."""

from __future__ import annotations

import argparse
import csv
from pathlib import Path

LOWER_CUTOFF = 42_743
PRIMALITY_CUTOFF = LOWER_CUTOFF + 8


def enumerate_gap8_pairs() -> list[int]:
    """Sieve every integer through 42,751, then scan every permitted lower member."""
    prime = bytearray(b"\x01") * (PRIMALITY_CUTOFF + 1)
    prime[0:2] = b"\x00\x00"
    q = 2
    while q * q <= PRIMALITY_CUTOFF:
        if prime[q]:
            prime[q * q : PRIMALITY_CUTOFF + 1 : q] = b"\x00" * (
                ((PRIMALITY_CUTOFF - q * q) // q) + 1
            )
        q += 1
    return [p for p in range(LOWER_CUTOFF + 1) if prime[p] and prime[p + 8]]


def write_pairs(path: Path, pairs: list[int]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(["event_index", "lower_member"])
        writer.writerows(enumerate(pairs, start=1))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    pairs = enumerate_gap8_pairs()
    write_pairs(args.output, pairs)
    print(f"route=A events={len(pairs)} candidate_upper_prime={LOWER_CUTOFF + 8 in [p + 8 for p in pairs if p == LOWER_CUTOFF]}")


if __name__ == "__main__":
    main()
