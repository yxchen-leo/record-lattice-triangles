# History and related work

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
  in the first step. An earlier submission by mjkang-estrella for that
  step also appeared in the site's queue (receipt 105818). No priority
  claim is made for the table or its formal verification.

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
