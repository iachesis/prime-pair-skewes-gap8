# Reproduce the gap-eight result

Run the commands from the directory containing this file. Use `uv` for
Python and `elan` for Lean and Lake.
The file `lean-toolchain` selects Lean 4.33.1. The package uses mathlib
4.33.1 and the dependency versions in `lake-manifest.json`. There is
no need to run `lake update`.

## Regenerate the Lean inputs

The three Python scripts write new copies of the supplied Lean inputs.
The first and third scripts use
[`audit/data/pairs_route_a.csv`](audit/data/pairs_route_a.csv).
The second computes the finite product with integer arithmetic.

The last command uses Git to compare the new files with the originals.
If you downloaded a ZIP, extract it twice. Run the scripts in one copy
and compare the three files with the other copy instead of using Git.

```sh
uv run --no-project python generate/generate_event_data.py
uv run --no-project python generate/generate_prefix_product_data.py
uv run --no-project python generate/generate_li2_snapshot_data.py
git diff --exit-code -- Gap8/Generated/EventData.lean Gap8/Generated/PrefixProductData.lean Gap8/Generated/Li2SnapshotData.lean
```

The third script visits 341,928 cells to bound the integral. Allow
time for this step. Lean checks the generated values against its own
definitions.

## Check the proof and the saved results

The first command builds the Lean proof. The second prints the axioms.

```sh
lake build Gap8
lake env lean Gap8/AxiomReport.lean
```

Building mathlib from source can take more than an hour. Printing the
axioms may also take time because Lean evaluates some large expressions.

Look for `Gap8.gap8_first_crossing_with_count` and
`Gap8.gap8_first_real_crossing`. Each should list the same ten axioms.
They are `propext`, `Classical.choice`, `Quot.sound` and the seven named
equality axioms from native evaluation listed in [README.md](README.md).

The equality axioms require trust in Lean’s compiler and native
evaluator. The report lists them without independently checking
the calculations.

Run the following command to check the saved numerical results.

```sh
uv run --no-project python audit/verify.py
```

The program compares the two lists of 640 pairs and checks that the
indices and intervals agree. It tests both primes in the last pair
and checks the finite product for the coefficient. Using the saved
integral bounds, it recalculates each discrepancy interval and checks
its sign. It leaves the data unchanged.

## Repeat the numerical calculation

Follow [the numerical guide](audit/README.md) to count the pairs again
by two methods, calculate the integral bounds and check the discrepancy
at each pair. The guide explains the methods and file formats.

## Reproduction dates

The numerical calculation and the Lean proof were reproduced on
27 September 2026 and again on 26 December 2026.
