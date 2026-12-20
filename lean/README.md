# Lean proofs

[Read the statement file](Challenge.lean) · [Solution](Solution.lean) · [Theorem map](../docs/theorem-map.md) · [Reproduction](../docs/reproducibility.md)

Lean proves that the record sequence is infinite, determines its first 32 terms and proves the equivalence between the two OEIS assertions and the catalogue formulation. It proves that the strict comparison in Theorem 1.2 implies both conjectures, and derives the strict comparison under three explicit hypotheses. The integer replacement, several geometric estimates and the equivalence between determinant rays and grid counts hold without these hypotheses.

Theorem 1.2 and the divisibility clauses of Theorem 1.1 remain conditional in Lean. The three missing proofs concern a geometric bound, the finite sieve using the extra polygon at 13, and a uniform approximation with a weight comparison. The paper uses one fewer polygon and four direct comparisons. Theorem 7.2 and Corollary 7.3 are on paper. The C and Python checks are external to Lean.

## Rebuild

From this directory, use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` as pinned in [the manifest](lake-manifest.json).

~~~sh
lake exe cache get
lake build Challenge Solution Audit
cd ..
python -B scripts/check_lean.py
~~~

The independent [statement file](Challenge.lean) contains 31 specification placeholders. It imports Mathlib only. These statements are compared against their counterparts in [Solution](Solution.lean) and its imports. The proof modules do not import the statement file and contain no placeholders. The [audit](audit.json) also lists the 165 auxiliary declarations. With bubblewrap and user namespaces on Linux, add `--lake-comparator` to the last command to run the Lake comparator as well.

## Where to start

* [GridSpec](GridSpec.lean), [Sequence](Sequence.lean) and [AssembleRecords](AssembleRecords.lean) connect the definition on the grid with the indexed sequence. The sequence uses zero-based ranks internally.
* [RayData](RayData.lean) defines the count and table once. [GridToRay](GridToRay.lean) relates them to the grid. [RayCount](RayCount.lean) proves correctness of the finite enumeration and [RayTable](RayTable.lean) checks it through 105.
* [DivData](DivData.lean) gives the divisor sum and exact witness used both by the arithmetic proof and the second reduction. [DivResult](DivResult.lean) assembles the cases.
* [RangeSpec](RangeSpec.lean) states the four inputs. [RangeBridge](RangeBridge.lean) preserves strictness. [RecordResults](RecordResults.lean) supplies the fourth input and converts the strict comparison to the catalogue and indexed forms.

## Module imports

| Module | Direct imports |
| --- | --- |
| [Challenge](Challenge.lean) | `Mathlib.Data.Nat.Pairing`, `Mathlib.Data.Nat.Dist`, `Mathlib.Data.Int.GCD`, `Mathlib.Data.List.Sort`, `Mathlib.Data.Finset.Card`, `Mathlib.Data.Nat.GCD.Basic`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Data.Fintype.Basic`, `Mathlib.Data.Finset.Prod`, `Mathlib.NumberTheory.Divisors`, `Mathlib.Data.Nat.PrimeFin`, `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Nat.Nth`, `Mathlib.Data.Finset.Max`, `Mathlib.Data.Nat.Prime.Basic`, `Mathlib.Algebra.Order.Ring.Abs` |
| [DirectionGram](DirectionGram.lean) | `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Positivity` |
| [DivData](DivData.lean) | `Mathlib.NumberTheory.Divisors` |
| [RayData](RayData.lean) | `Mathlib.Data.Nat.Pairing`, `Mathlib.Data.Nat.Dist`, `Mathlib.Data.Int.GCD`, `Mathlib.Data.List.Sort`, `Mathlib.Data.Finset.Card`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.IntervalCases`, `Mathlib.Data.Nat.GCD.Basic` |
| [LongEdge](LongEdge.lean) | `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`, `Mathlib.Algebra.Order.Ring.Abs` |
| [DivSigma](DivSigma.lean) | `DivData`, `Mathlib.NumberTheory.ArithmeticFunction.Misc`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring` |
| [GridSpec](GridSpec.lean) | `RayData`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Data.Fintype.Basic`, `Mathlib.Data.Finset.Prod` |
| [RangeSpec](RangeSpec.lean) | `RayData`, `DivData`, `Mathlib.NumberTheory.Divisors`, `Mathlib.Data.Nat.PrimeFin`, `Mathlib.Data.Finset.Prod`, `Mathlib.Basic.Real.Basic`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.NormNum` |
| [RayCount](RayCount.lean) | `RayData` |
| [DivLarge](DivLarge.lean) | `DivSigma` |
| [DivTree](DivTree.lean) | `DivSigma` |
| [GridToRay](GridToRay.lean) | `GridSpec`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.NormNum`, `Mathlib.Data.Int.ModEq` |
| [Sequence](Sequence.lean) | `GridSpec`, `Mathlib.Data.Nat.Nth`, `Mathlib.Data.Finset.Max`, `Mathlib.Data.Nat.Prime.Basic`, `Mathlib.Tactic.NormNum` |
| [RayTable](RayTable.lean) | `RayCount` |
| [DivTree2](DivTree2.lean) | `DivTree` |
| [DivTree3](DivTree3.lean) | `DivTree` |
| [DivTree6](DivTree6.lean) | `DivTree` |
| [AssembleRecords](AssembleRecords.lean) | `GridToRay`, `RayTable`, `Sequence` |
| [DivResult](DivResult.lean) | `DivLarge`, `DivTree2`, `DivTree3`, `DivTree6` |
| [RangeBridge](RangeBridge.lean) | `RangeSpec`, `AssembleRecords` |
| [RecordResults](RecordResults.lean) | `DivResult`, `RangeBridge`, `RayTable`, `LongEdge`, `DirectionGram` |
| [Solution](Solution.lean) | `RecordResults` |
| [Audit](Audit.lean) | `Solution` |

[Attribution](../NOTICE) · [Upstream notice](UPSTREAM-NOTICE.txt)
