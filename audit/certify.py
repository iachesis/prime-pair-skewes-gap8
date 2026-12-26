#!/usr/bin/env python3
"""Exact C8 and rational/dyadic Li2 interval certificate for the gap-eight audit.

No binary floating-point operation participates in this module.  Fractions are
used locally for the prescribed atanh bounds and all stored quadrature values
are outward-rounded dyadic integers.
"""

from __future__ import annotations

import argparse
import csv
import json
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Iterable


def floor_dyadic(value: Fraction, bits: int) -> int:
    """Exact floor(value * 2**bits), for nonnegative rational values."""
    if value < 0:
        raise ValueError("certificate quantities must be nonnegative")
    return (value.numerator << bits) // value.denominator


def ceil_dyadic(value: Fraction, bits: int) -> int:
    """Exact ceiling(value * 2**bits), for nonnegative rational values."""
    if value < 0:
        raise ValueError("certificate quantities must be nonnegative")
    scaled = value.numerator << bits
    return (scaled + value.denominator - 1) // value.denominator


def atanh_log_bounds(y: Fraction, terms_k: int) -> tuple[Fraction, Fraction]:
    """Bounds log(y) for 1 <= y <= 2 using K-inclusive atanh terms."""
    if not (Fraction(1) <= y <= Fraction(2)):
        raise ValueError("atanh range reduction requires 1 <= y <= 2")
    z = (y - 1) / (y + 1)
    series = sum((z ** (2 * j + 1) / (2 * j + 1) for j in range(terms_k + 1)), Fraction())
    lower = 2 * series
    remainder = 2 * z ** (2 * terms_k + 3) / ((2 * terms_k + 3) * (1 - z * z))
    return lower, lower + remainder


def log_bounds(t: Fraction, terms_k: int) -> tuple[Fraction, Fraction]:
    """Exact rational lower/upper bounds for natural log at a mesh node."""
    if t < 1:
        raise ValueError("only positive mesh nodes are supported")
    integer_part = t.numerator // t.denominator
    exponent = integer_part.bit_length() - 1
    scaled = t / (1 << exponent)
    log2_lower, log2_upper = atanh_log_bounds(Fraction(2), terms_k)
    local_lower, local_upper = atanh_log_bounds(scaled, terms_k)
    return exponent * log2_lower + local_lower, exponent * log2_upper + local_upper


def is_prime_analytic(n: int) -> bool:
    """Analytic-only direct primality routine, independent of Routes A and B."""
    if n < 2:
        return False
    divisor = 2
    while divisor <= n // divisor:
        if n % divisor == 0:
            return False
        divisor += 1
    return True


@dataclass(frozen=True)
class C8Interval:
    cutoff: int
    factor_count: int
    product: Fraction
    lower: Fraction
    upper: Fraction


def c8_interval(cutoff: int) -> C8Interval:
    product = Fraction(1)
    count = 0
    for q in range(3, cutoff + 1):
        if is_prime_analytic(q):
            product *= Fraction(q * (q - 2), (q - 1) ** 2)
            count += 1
    lower = 2 * product * Fraction(cutoff - 2, cutoff - 1)
    upper = 2 * product
    if not (0 < lower < upper < 2):
        raise AssertionError("invalid C8 interval")
    return C8Interval(cutoff, count, product, lower, upper)


def hex_fraction(value: Fraction) -> dict[str, str]:
    return {"numerator_hex": format(value.numerator, "x"), "denominator_hex": format(value.denominator, "x")}


def read_pairs(path: Path) -> list[int]:
    with path.open(newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle))
    pairs = [int(row["lower_member"]) for row in rows]
    if pairs != sorted(set(pairs)):
        raise ValueError("pair list must be strictly increasing and unique")
    return pairs


def function_dyadic_bounds(node: Fraction, terms_k: int, bits: int) -> tuple[int, int]:
    log_lower, log_upper = log_bounds(node, terms_k)
    if log_lower <= 0:
        raise AssertionError("positive mesh node must have positive logarithm")
    lower = Fraction(1, 1) / (log_upper * log_upper)
    upper = Fraction(1, 1) / (log_lower * log_lower)
    return floor_dyadic(lower, bits), ceil_dyadic(upper, bits)


def li2_event_intervals(event_points: Iterable[int], mesh_denominator: int, terms_k: int, bits: int) -> list[tuple[int, int, int]]:
    """Return (p, lower_integer, upper_integer) over 2*mesh_denominator*2**bits."""
    events = list(event_points)
    if events != sorted(set(events)) or any(p < 2 for p in events):
        raise ValueError("events must be distinct, increasing integers >= 2")
    if mesh_denominator < 8 or mesh_denominator & (mesh_denominator - 1):
        raise ValueError("mesh denominator must be a prescribed dyadic refinement: 8,16,32,...")
    target_cells = {mesh_denominator * (p - 2): p for p in events}
    maximum_cells = max(target_cells, default=0)
    cache: dict[int, tuple[int, int]] = {}

    def f_bounds(units: int) -> tuple[int, int]:
        if units not in cache:
            cache[units] = function_dyadic_bounds(Fraction(units, 2 * mesh_denominator), terms_k, bits)
        return cache[units]

    lower_sum = 0
    upper_sum = 0
    results: list[tuple[int, int, int]] = []
    if 0 in target_cells:
        results.append((target_cells[0], 0, 0))
    for cell in range(maximum_cells):
        left_units = 4 * mesh_denominator + 2 * cell
        midpoint_units = left_units + 1
        right_units = left_units + 2
        midpoint_lower, _ = f_bounds(midpoint_units)
        _, left_upper = f_bounds(left_units)
        _, right_upper = f_bounds(right_units)
        # Stored scale is 2*mesh_denominator*2**bits:
        # h*f_mid = 2*f_mid/scale; h/2*(f_left+f_right) = sum/scale.
        lower_sum += 2 * midpoint_lower
        upper_sum += left_upper + right_upper
        completed = cell + 1
        if completed in target_cells:
            results.append((target_cells[completed], lower_sum, upper_sum))
    if len(results) != len(events):
        raise AssertionError("not every event received an interval")
    if any(lower > upper for _, lower, upper in results):
        raise AssertionError("inverted Li2 interval")
    return results


def write_c8(path: Path, certificate: C8Interval) -> None:
    payload = {
        "schema": "gap8-audit-c8-interval-v1",
        "cutoff_inclusive": certificate.cutoff,
        "prime_generation": "analytic-only exhaustive integer trial division through floor(sqrt(q))",
        "factor_count": certificate.factor_count,
        "finite_product_p_n": hex_fraction(certificate.product),
        "c_minus": hex_fraction(certificate.lower),
        "c_plus": hex_fraction(certificate.upper),
        "derivation": "C_minus=2*P_N*(1-1/(N-1)); C_plus=2*P_N",
        "authoritative_representation": "exact signed hexadecimal numerator and positive hexadecimal denominator",
    }
    path.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def write_li2(path: Path, rows: list[tuple[int, int, int]], bits: int, mesh_denominator: int) -> None:
    denominator = 2 * mesh_denominator * (1 << bits)
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(["event_index", "lower_member", "li2_lower_numerator_hex", "li2_lower_denominator_hex", "li2_upper_numerator_hex", "li2_upper_denominator_hex"])
        for index, (p, lower, upper) in enumerate(rows, start=1):
            writer.writerow([index, p, format(lower, "x"), format(denominator, "x"), format(upper, "x"), format(denominator, "x")])


def sign_verdict(d_lower: Fraction, d_upper: Fraction, expected: str) -> str:
    if expected == "NEGATIVE":
        if d_upper < 0:
            return "PASS"
        if d_lower > 0:
            return "FALSIFIED"
    elif expected == "POSITIVE":
        if d_lower > 0:
            return "PASS"
        if d_upper < 0:
            return "FALSIFIED"
    else:
        raise ValueError("expected sign must be NEGATIVE or POSITIVE")
    return "UNRESOLVED"


def write_discrepancies(path: Path, li_rows: list[tuple[int, int, int]], bits: int, mesh_denominator: int, c8: C8Interval) -> tuple[int, Fraction, Fraction, int, int]:
    li_denominator = 2 * mesh_denominator * (1 << bits)
    tightest_index = 0
    tightest_upper: Fraction | None = None
    candidate_lower: Fraction | None = None
    candidate_upper: Fraction | None = None
    unresolved = 0
    falsified = 0
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(["event_index", "lower_member", "d8_lower_numerator_hex", "d8_lower_denominator_hex", "d8_upper_numerator_hex", "d8_upper_denominator_hex", "required_verdict"])
        for index, (p, li_lower_integer, li_upper_integer) in enumerate(li_rows, start=1):
            li_lower = Fraction(li_lower_integer, li_denominator)
            li_upper = Fraction(li_upper_integer, li_denominator)
            d_lower = Fraction(index) - c8.upper * li_upper
            d_upper = Fraction(index) - c8.lower * li_lower
            if index < len(li_rows):
                verdict = sign_verdict(d_lower, d_upper, "NEGATIVE")
                if verdict == "UNRESOLVED":
                    unresolved += 1
                elif verdict == "FALSIFIED":
                    falsified += 1
                if tightest_upper is None or d_upper > tightest_upper:
                    tightest_index, tightest_upper = index, d_upper
            else:
                verdict = sign_verdict(d_lower, d_upper, "POSITIVE")
                if verdict == "UNRESOLVED":
                    unresolved += 1
                elif verdict == "FALSIFIED":
                    falsified += 1
                candidate_lower, candidate_upper = d_lower, d_upper
            writer.writerow([index, p, format(d_lower.numerator, "x"), format(d_lower.denominator, "x"), format(d_upper.numerator, "x"), format(d_upper.denominator, "x"), verdict])
    assert tightest_upper is not None and candidate_lower is not None and candidate_upper is not None
    return tightest_index, candidate_lower, candidate_upper, unresolved, falsified


def parameters_for_refinement(level: int) -> dict[str, int]:
    if level < 0:
        raise ValueError("refinement level must be nonnegative")
    return {
        "refinement_level": level,
        "N": 1 << (16 + level),
        "mesh_denominator": 1 << (3 + level),
        "K": 12 + 2 * level,
        # Double the dyadic precision at each refinement level.
        "dyadic_fractional_bits": 128 << level,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--pairs", required=True, type=Path)
    parser.add_argument("--c8-output", required=True, type=Path)
    parser.add_argument("--li2-output", required=True, type=Path)
    parser.add_argument("--discrepancy-output", required=True, type=Path)
    parser.add_argument("--summary-output", required=True, type=Path)
    parser.add_argument("--refinement-level", type=int, default=0)
    args = parser.parse_args()
    pairs = read_pairs(args.pairs)
    parameters = parameters_for_refinement(args.refinement_level)
    c8 = c8_interval(parameters["N"])
    li_rows = li2_event_intervals(pairs, parameters["mesh_denominator"], parameters["K"], parameters["dyadic_fractional_bits"])
    args.c8_output.parent.mkdir(parents=True, exist_ok=True)
    write_c8(args.c8_output, c8)
    write_li2(args.li2_output, li_rows, parameters["dyadic_fractional_bits"], parameters["mesh_denominator"])
    tightest_index, candidate_lower, candidate_upper, unresolved, falsified = write_discrepancies(args.discrepancy_output, li_rows, parameters["dyadic_fractional_bits"], parameters["mesh_denominator"], c8)
    li_denominator = 2 * parameters["mesh_denominator"] * (1 << parameters["dyadic_fractional_bits"])
    summary = {
        "parameters": {**parameters, "h": f"1/{parameters['mesh_denominator']}"},
        "event_count": len(pairs),
        "li2_common_denominator_hex": format(li_denominator, "x"),
        "tightest_earlier_negative_event": tightest_index,
        "candidate_d8_lower": hex_fraction(candidate_lower),
        "candidate_d8_upper": hex_fraction(candidate_upper),
        "unresolved_signs": unresolved,
        "falsified_signs": falsified,
    }
    args.summary_output.write_text(json.dumps(summary, sort_keys=True, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
