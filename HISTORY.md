# History and related work

## Version 1.3.0 · 31 December 2026

The [corner lemma](lean/CornerGain.lean), [growing divisibility theorem](lean/GrowingDivisibility.lean) and [record-count bound](lean/GrowingDensity.lean) are now proved in Lean. The manuscript gives a sufficient logarithmic threshold for the least common multiple and an explicit exponential estimate for the count of records, including zero. The proof does not claim an optimal threshold.

The [determinant enumerator](computations/Enumerate.lean) is evaluated from proved Lean definitions. The [Python recount](computations/recount.py) reconstructs all six columns using the determinant signatures and a direct divisor sum. The tests compare all rows through 666, complete signature sets through 666 and unreduced grids through 8. Section 8.3 describes this correspondence. The earlier formal comparison, kernel check and final deduction are now Sections 8.4, 8.5 and 8.6.

The [theorem map](docs/theorem-map.md) covers the previous 95 targets and 34 new targets. The [declaration index](docs/lean-declarations.csv) includes the 849 supporting results in the axiom audit. The release retains the historical [18-target Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000316&version=1) and the original Left to Solve attributions.

## Version 1.2.0 · 24 December 2026

The first two theorems now have unconditional Lean proofs. The development derives the exact isosceles correction, accounts for the single missing label, identifies the Gaussian rotation orbits and proves the uniform estimate. The three-polygon comparison uses a checked division tree with 535 successive intervals. It retains the two earlier reductions as implications and supplies their inputs locally.

The revised manuscript describes the distinct finite arguments in Sections 6 and 8.4. The [v1.2.0 theorem map](https://github.com/yxchen-leo/record-lattice-triangles/blob/v1.2.0/docs/theorem-map.md) distinguishes the 95 independent comparisons from the larger axiom audit. Section 7 was then a paper argument. Earlier editions and the historical Left to Solve submissions are unchanged.

## Repository release v1.1.0 · 20 December 2026

The revised paper gives an explicit family proving $T(n)\ge n$ for $n\ge2$ and states the separate conditions on geometric counts, the finite comparison and the weight estimate. It distinguishes the strict comparison in Theorem 1.2 from the earlier weak reduction. The constants, four exceptional comparisons and conclusions of the paper are unchanged.

The [Lean project](lean/README.md) now uses Lean 4.35.0. It proves infinitude, the correspondence of ranks, the exact reduction to records at indices at least 106, and the deduction of both formulations from the strict comparison. It preserves strictness through both branches of the conditional proof. Shared ray and arithmetic data are defined once within the proof project. The independent comparison file has 31 targets. [Two additional programs](computations/README.md) check the alternative sieve by column counts and recount the initial 666 positive rows by determinant rays.

## Repository release v1.0.1 · 18 December 2026

Restore the complete strict inequality for the second sieve and the lattice index in GitHub math. Clarify the counting convention and the scope of the Lean implication. The manuscript and proof sources are unchanged from v1.0.0.

## Problem and prior work

Felix Huber introduced the counts [A372915](https://oeis.org/A372915)
and their record indices [A372916](https://oeis.org/A372916) in 2024.
His two divisibility conjectures motivate the paper. The
[table of counts](https://oeis.org/A372915/b372915.txt) provides a check
on the enumeration. All positive indices through 666 were recomputed.
The comparisons in the proof use no counts taken from the table.

The arithmetic of rotations of the square lattice is classical.
For background see M. J. C. Loquias and P. Zeiner,
[Coincidence isometries of a shifted square lattice](https://arxiv.org/abs/1002.0519).
Here the rotation test is applied to primitive vectors of the same
lattice of index $2n$ under a box constraint.

## Formal and computational work on Left to Solve

* [PR 111678](https://github.com/lefttosolve2/open-math-agents/pull/111678)
  by AlfredMelson gives the grid formulation of the conjectures.
* [PR 297652](https://github.com/lefttosolve2/open-math-agents/pull/297652)
  by para1lel proves the determinant parametrization and separates
  the initial range from the unbounded comparison.
* The [public board](https://lefttosolve.com/api/desk/board?problem=oeis-a372916)
  records a search through 10,000 by AmitPinchasi.
* [PR 311866](https://github.com/lefttosolve2/open-math-agents/pull/311866)
  by yxchen-leo contains a Lean verification of the finite table required
  in the first step. It merged on 20 December 2026. An earlier submission by mjkang-estrella for that
  step also appeared in the site's queue (receipt 105818). No priority
  claim is made for the table or its formal verification.

* [PR 312541](https://github.com/lefttosolve2/open-math-agents/pull/312541)
  by yxchen-leo splits the remaining comparison into four inputs. It
  merged on 20 December 2026. That merge accepts the reduction. The
  fourth input has a local arithmetic proof in this repository.
* [PR 328123](https://github.com/lefttosolve2/open-math-agents/pull/328123)
  by survexman is a separate submission for the fourth input, made
  after the initial release of this project. Its live status is on
  GitHub. The proof here does not import that submission.

The problem statements, proof searches and publication records were
reviewed on 18 December 2026. Searches for the two OEIS identifiers,
lattice triangle record indices and related terms did not locate a prior
proof of both conjectures. The search has limits, including unindexed
manuscripts and pending submissions. Please report relevant prior work.

## Version 1.0.0 · 18 December 2026

The manuscript derives a count by primitive directions, an exact correction
for rational rotations, a uniform main term and an effective comparison.
Two integer calculations complete the proof of the record conjectures.
Section 7 gives a growing divisibility threshold and an upper bound on
the number of records. The release includes a separate comparison using
three polygons, the refreshed initial table, the divisor proof and the
conditional formal implication. See the [formalization map](docs/lean-bridge.md)
for the hypotheses still needed in Lean.
