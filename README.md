# Prime pairs at gap eight

At **42,743**, the count of prime pairs at distance eight first exceeds
the Hardy–Littlewood estimate. The pair **(42,743, 42,751)** brings the
count to **640**. The previous pair is (42,719, 42,727).

## What counts as a crossing?

We [count](Gap8/Definitions.lean) a pair `(p, p + 8)` as soon as the
cutoff `x` reaches the smaller prime `p`. Other primes may lie between
the two members. Write `π₈(x)` for the count and `D₈(x)` for the discrepancy.

```text
C₈ = 2 ∏(1 - 1/(q - 1)²),  over primes q > 2,
Li₂(x) = ∫₂ˣ dt/(log t)²,
D₈(x) = π₈(x) - C₈ Li₂(x).
```

The discrepancy is the count minus the [estimate](Gap8/Coefficients.lean).
We seek the first cutoff at which this difference is strictly positive.
Between pairs the count stays fixed while the estimate grows, so a first
crossing can occur only when a pair enters the count. The proof uses
the estimate without assuming the Hardy–Littlewood conjecture.

## The result in Lean

```lean
Gap8.gap8_first_crossing_with_count :
  Gap8.FirstCrossingWithCount 8 42743 640

Gap8.gap8_first_real_crossing :
  Gap8.IsFirstRealCrossing 8 42743
```

The first theorem proves that both members of the crossing pair are
prime, gives the count and shows that this is the first pair with a
positive discrepancy. The second covers every real cutoff from 2 to the
crossing.

## How the proof works

Lean lists all 640 pairs. To bound the coefficient, it multiplies a
finite set of factors and bounds the contribution of the remaining
primes. It then bounds the integral at each pair and checks the sign
of the discrepancy.

## What the proof relies on

Both final theorems use `propext`, `Classical.choice` and `Quot.sound`.
They also depend on seven calculations made with `native_decide`.
Each adds a named equality axiom, so the proof relies on Lean’s
compiler and native evaluator.
[AxiomReport.lean](Gap8/AxiomReport.lean) lists the axioms.
Both theorems use the following seven names.

```text
Gap8.completeSignCheck_eq_true._native.native_decide.ax_1_1
Gap8.computedEvents_getElem_639_eq_42743._native.native_decide.ax_1_1
Gap8.computedEvents_length_eq_640._native.native_decide.ax_1_1
Gap8.computedLi2Snapshots_eq_expected._native.native_decide.ax_1_1
Gap8.generatedEvents_eq_computed._native.native_decide.ax_1_1
Gap8.pairCount_8_42743_eq_computedEvents_length._native.native_decide.ax_1_1
Gap8.prefixFold_65536_eq_expected._native.native_decide.ax_1_1
```

Passing to real cutoffs requires no further native evaluation.

## Independent numerical calculation

A Python sieve and a separate C++ program using trial division find
the same 640 pairs in the same order. [Rational intervals](audit/README.md)
put the discrepancy below zero at the first 639 pairs and above zero
at the last. Two input generators use the sieve’s list. Lean checks
the list against its own enumeration.

## How to reproduce the result

See [REPRODUCE.md](REPRODUCE.md) for instructions.
The numerical calculation and the Lean proof were reproduced on
27 September 2026 and again on 26 December 2026.

## Author, citation and licences

Oleksandr Ozeran
([ORCID 0009-0007-6054-4228](https://orcid.org/0009-0007-6054-4228)).
See [CITATION.cff](CITATION.cff) for citation details.

The paper on gap eight has DOI
[10.5281/zenodo.25645765](https://doi.org/10.5281/zenodo.25645765).
The companion paper on gap six has DOI
[10.5281/zenodo.25645790](https://doi.org/10.5281/zenodo.25645790).

The original code is licensed under [BSD 3-Clause](LICENSE).
The data and scientific documentation are licensed under
[CC BY 4.0](LICENSE-DATA). Lean and mathlib have their own licences.

## Earlier manuscript

Oleksandr Ozeran obtained the values for gaps six and eight independently.
He submitted
[*Skewes Numbers for Prime Pairs at Gaps Six and Eight*](arxiv-submit-7876258-2026-07-29.pdf)
to arXiv as `submit/7876258`. The original text reflects the literature as
the author knew it in July.

> Submitted to arXiv on 29 July 2026, declined on 30 July 2026, not posted
