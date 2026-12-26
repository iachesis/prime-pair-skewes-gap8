#!/usr/bin/env python3
"""Check the committed gap-eight computational data with exact arithmetic."""

from __future__ import annotations

import csv
import json
from fractions import Fraction
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"
COUNT = 640
CUTOFF = 42743
PRODUCT_CUTOFF = 65536


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def rows(name: str, fields: set[str]) -> list[dict[str, str]]:
    with (DATA / name).open(newline="", encoding="utf-8") as source:
        reader = csv.DictReader(source)
        require(reader.fieldnames is not None and fields <= set(reader.fieldnames),
                f"{name}: missing columns")
        result = list(reader)
    require(len(result) == COUNT, f"{name}: expected {COUNT} rows")
    return result


def rational(numerator: str, denominator: str) -> Fraction:
    den = int(denominator, 16)
    require(den > 0, "nonpositive rational denominator")
    return Fraction(int(numerator, 16), den)


def interval(row: dict[str, str], prefix: str) -> tuple[Fraction, Fraction]:
    lo = rational(row[f"{prefix}_lower_numerator_hex"],
                  row[f"{prefix}_lower_denominator_hex"])
    hi = rational(row[f"{prefix}_upper_numerator_hex"],
                  row[f"{prefix}_upper_denominator_hex"])
    require(lo <= hi, f"inverted {prefix} interval")
    return lo, hi


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d <= n // d:
        if n % d == 0:
            return False
        d += 1
    return True


def coefficient_interval() -> tuple[Fraction, Fraction]:
    record = json.loads((DATA / "c8_interval.json").read_text(encoding="utf-8"))
    require(record["cutoff_inclusive"] == PRODUCT_CUTOFF, "unexpected product cutoff")
    factors = [q for q in range(3, PRODUCT_CUTOFF + 1) if is_prime(q)]
    require(record["factor_count"] == len(factors), "incorrect factor count")
    product = Fraction(1)
    for q in factors:
        product *= Fraction(q * (q - 2), (q - 1) ** 2)
    stored = record["finite_product_p_n"]
    require(product == rational(stored["numerator_hex"], stored["denominator_hex"]),
            "finite product mismatch")
    lower_record, upper_record = record["c_minus"], record["c_plus"]
    lower = rational(lower_record["numerator_hex"], lower_record["denominator_hex"])
    upper = rational(upper_record["numerator_hex"], upper_record["denominator_hex"])
    require(lower == 2 * product * Fraction(PRODUCT_CUTOFF - 2, PRODUCT_CUTOFF - 1)
            and upper == 2 * product and 0 < lower < upper < 2,
            "invalid C8 interval")
    return lower, upper


def main() -> None:
    pair_fields = {"event_index", "lower_member"}
    a = rows("pairs_route_a.csv", pair_fields)
    b = rows("pairs_route_b.csv", pair_fields)
    require(a == b, "Route A and Route B disagree")
    members = [int(row["lower_member"]) for row in a]
    require([int(row["event_index"]) for row in a] == list(range(1, COUNT + 1)),
            "pair event indexes are incomplete")
    require(members == sorted(set(members)), "pair lower members are not strictly increasing")
    require(members[-2:] == [42719, CUTOFF] and is_prime(CUTOFF)
            and is_prime(CUTOFF + 8), "terminal pair identities are incorrect")

    c_lower, c_upper = coefficient_interval()
    li2 = rows("li2_event_intervals.csv", {
        "event_index", "lower_member", "li2_lower_numerator_hex",
        "li2_lower_denominator_hex", "li2_upper_numerator_hex",
        "li2_upper_denominator_hex",
    })
    discrepancies = rows("discrepancy_intervals.csv", {
        "event_index", "lower_member", "d8_lower_numerator_hex",
        "d8_lower_denominator_hex", "d8_upper_numerator_hex",
        "d8_upper_denominator_hex",
    })

    for index, (member, li_row, d_row) in enumerate(zip(members, li2, discrepancies), 1):
        for row in (li_row, d_row):
            require(int(row["event_index"]) == index
                    and int(row["lower_member"]) == member,
                    f"event alignment fails at {index}")
        li_lower, li_upper = interval(li_row, "li2")
        d_lower, d_upper = interval(d_row, "d8")
        require(0 <= li_lower, f"negative Li2 lower bound at {index}")
        require((d_lower, d_upper) ==
                (Fraction(index) - c_upper * li_upper,
                 Fraction(index) - c_lower * li_lower),
                f"discrepancy recomposition fails at {index}")
        if index < COUNT:
            require(d_upper < 0, f"event {index} is not strictly negative")
        else:
            require(d_lower > 0, "event 640 is not strictly positive")

    print("Verified: matching 640-event routes, C8 product/interval, "
          "aligned Li2 and discrepancy intervals, and all 640 strict signs.")


if __name__ == "__main__":
    main()
