# Independent computation

This directory holds a computational check of the gap-eight result.
`data/pairs_route_a.csv` supplies event positions to two Lean data
generators, whose outputs are checked inside Lean. No audit data file is
assumed as a theorem premise.

[`route_a.py`](route_a.py) uses an Eratosthenes sieve through 42751.
[`route_b.cpp`](route_b.cpp) uses direct trial division and shares no
prime table or sieve with Route A. The two ordered sequences in `data/`
match at all 640 events; their final lower members are 42719 and 42743.
[`certify.py`](certify.py) constructs exact rational bounds for `C 8`
and outward-rounded dyadic bounds for `li2` at those
events. `data/discrepancy_intervals.csv` contains the corresponding
interval at every event, including the 62.8 MB full certificate.

For the committed calculation, the finite product uses primes through
`N = 65536`; its exact tail bounds are
`2 P_N (1 − 1/(N − 1)) ≤ C 8 ≤ 2 P_N`. The integral uses a mesh of
width `1/8`, an atanh/log expansion through `K = 12`, and `B = 128`
dyadic fractional bits. Range reduction brings each logarithm argument
into [1, 2]; the positive atanh-series remainder bounds its truncation.
On every mesh cell, `1/(log t)^2` is convex for `t ≥ 2`, so its midpoint
sum is a lower integral bound and its trapezoid sum an upper bound. The
code rounds the resulting rational bounds outward to dyadic integers.
These are the parameters and methods used to produce the committed
intervals; the quick verifier below checks their recorded relationships
without repeating the mesh calculation.

To inspect the committed data without recomputing it, run from the repository
root:

```sh
uv run --no-project python audit/verify.py
```

The verifier compares both routes, checks sequential event indices and the
candidate pair, reads the coefficient interval and aligned Li₂ intervals,
recomputes each discrepancy interval exactly as
`[index − C_upper × Li2_upper, index − C_lower × Li2_lower]`, and
requires strict negativity at events 1–639 and strict positivity at event
640. Hexadecimal numerators and denominators in the data are exact integers,
not floating-point displays. A `PASS` field in the preserved discrepancy
CSV records the original per-row sign result; the verifier derives signs
again from the interval endpoints.

The source programs can be rerun independently. These commands write to a
separate scratch directory and do not alter the committed data:

```sh
mkdir -p .build/gap8-audit
uv run --no-project python audit/route_a.py --output .build/gap8-audit/pairs_route_a.csv
c++ -std=c++20 -O2 audit/route_b.cpp -o .build/gap8-audit/route_b
.build/gap8-audit/route_b --output .build/gap8-audit/pairs_route_b.csv
uv run --no-project python audit/certify.py \
  --pairs .build/gap8-audit/pairs_route_a.csv \
  --c8-output .build/gap8-audit/c8_interval.json \
  --li2-output .build/gap8-audit/li2_event_intervals.csv \
  --discrepancy-output .build/gap8-audit/discrepancy_intervals.csv \
  --summary-output .build/gap8-audit/summary.json
```

The interval generation uses a dense integration mesh and can be expensive.
Compare the five new files with those in `audit/data/`.
The verifier checks the saved intervals directly.
