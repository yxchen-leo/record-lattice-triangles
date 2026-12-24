# Lean proofs

[Read the statement file](Challenge.lean) · [Solution](Solution.lean) · [Theorem map](../docs/theorem-map.md) · [Reproduction](../docs/reproducibility.md)

[RecordTheorem.lean](RecordTheorem.lean) is the final proof. It establishes both of Huber's conjectures on the grid and for the indexed sequence. The [infinitude proof](Sequence.lean) is independent of the comparison. In the namespace `LatticeTriangles` the following statements have no unproved inputs.

| Name | Domain and conclusion |
| --- | --- |
| `strict_comparison` | For every $n\ge106$ with $6\nmid n$, some positive $m<n$ divisible by six has $T(m)>T(n)$ |
| `record_conjectures` | Both clauses in the catalogue, with 5 a record and exactly four earlier records |
| `indexed_records` | `Nat.nth IsRecord 4 = 5`, the value at position 4 is the only one coprime to six, and all values from position 32 are divisible by six, using zero-based positions |
| `record_tail` | Every record index at least 106 is divisible by six |

Earlier conditional statements remain available for reuse. Their inputs are now theorems. The growing divisibility bound and the record-count corollary in Section 7 of the paper are outside this project.

## Rebuild

From this directory, use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` as pinned in [the manifest](lake-manifest.json).

~~~sh
lake exe cache get
lake build Challenge Solution Audit
cd ..
python -B scripts/check_lean.py
~~~

The independent [statement file](Challenge.lean) contains 95 specification placeholders. It imports Mathlib only. These statements are compared against their counterparts in [Solution](Solution.lean) and its imports. The proof modules do not import the statement file and contain no placeholders. The [audit](audit.json) also lists the 775 auxiliary declarations. With bubblewrap and user namespaces on Linux, add `--lake-comparator` to the last command to run the Lake comparator as well.

## Where to start

* [GridSpec](GridSpec.lean), [Sequence](Sequence.lean) and [AssembleRecords](AssembleRecords.lean) connect the definition on the grid with the indexed sequence. The sequence uses zero-based ranks internally.
* [RayData](RayData.lean) defines the count and table once. [GridToRay](GridToRay.lean) relates them to the grid. [RayCount](RayCount.lean) proves correctness of the finite enumeration and [RayTable](RayTable.lean) checks it through 105.
* [DivData](DivData.lean) gives the divisor sum and exact witness used both by the arithmetic proof and the second reduction. [DivResult](DivResult.lean) assembles the cases.
* [RangeSpec](RangeSpec.lean) states the four inputs. [RangeBridge](RangeBridge.lean) preserves strictness. [RecordResults](RecordResults.lean) supplies the fourth input and converts the strict comparison to the catalogue and indexed forms.

* [IsoCount](IsoCount.lean) and [IsoProduct](IsoProduct.lean) give the exact correction. [IsoBridge](IsoBridge.lean) converts the oriented estimate and the three-polygon sieve to inequalities on the grid.
* [MissingLabel](MissingLabel.lean) and [FreeCorrection](FreeCorrection.lean) relate the free labels to the divisor sum. [GridIdentity](GridIdentity.lean) proves the marked count formula using the actual rotations, and [DirectionEstimate](DirectionEstimate.lean) proves both oriented bounds.
* [NormFrames](NormFrames.lean) proves admissibility for the actual areas. [PrimitiveTiling](PrimitiveTiling.lean), [WindowExpansion](WindowExpansion.lean) and [MarkedEstimate](MarkedEstimate.lean) give the uniform estimate used in the unbounded range.
* [TableSound](TableSound.lean) checks the three direction tables. [SievePrune](SievePrune.lean) proves the bound at a tree node. [SieveTree](SieveTree.lean) and [SieveChain](SieveChain.lean) prove that no eligible index is skipped. [ShortComparisons](ShortComparisons.lean) handles the two close cases. Ten interval blocks are joined in [RecordTheorem](RecordTheorem.lean).

## Module imports

The rows are in the order used by the isolated build. Each proof module has its own header. A change to the project sources, library roots or import order must agree with [audit.json](audit.json).

| Module | Direct imports |
| --- | --- |
| [Challenge](Challenge.lean) | `Mathlib.Data.Nat.Pairing`, `Mathlib.Data.Nat.Dist`, `Mathlib.Data.Int.GCD`, `Mathlib.Data.List.Sort`, `Mathlib.Data.Finset.Card`, `Mathlib.Data.Nat.GCD.Basic`, `Mathlib.Data.Fintype.Prod`, `Mathlib.Data.Fintype.Basic`, `Mathlib.Data.Finset.Prod`, `Mathlib.NumberTheory.Divisors`, `Mathlib.Data.Nat.PrimeFin`, `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Nat.Nth`, `Mathlib.Data.Finset.Max`, `Mathlib.Data.Nat.Prime.Basic`, `Mathlib.Algebra.Order.Ring.Abs`, `Mathlib.NumberTheory.SumTwoSquares`, `Mathlib.NumberTheory.ArithmeticFunction.Zeta`, `Mathlib.NumberTheory.ArithmeticFunction.Misc`, `Mathlib.Data.Nat.Totient`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.NumberTheory.ArithmeticFunction.Moebius`, `Mathlib.Analysis.Complex.Isometry`, `Mathlib.MeasureTheory.Measure.Lebesgue.Complex`, `Mathlib.MeasureTheory.Measure.Real` |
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
| [IsoArithmetic](IsoArithmetic.lean) | `GridSpec`, `Mathlib.NumberTheory.Divisors`, `Mathlib.Data.Nat.Prime.Basic`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.NormNum` |
| [IsoData](IsoData.lean) | `IsoArithmetic`, `Mathlib.NumberTheory.SumTwoSquares`, `Mathlib.NumberTheory.Padics.PadicVal.Basic` |
| [IsoFit](IsoFit.lean) | `IsoData` |
| [IsoCount](IsoCount.lean) | `IsoFit` |
| [IsoProduct](IsoProduct.lean) | `IsoCount`, `Mathlib.NumberTheory.ArithmeticFunction.Zeta` |
| [IsoSharp](IsoSharp.lean) | `IsoProduct` |
| [IsoBridge](IsoBridge.lean) | `IsoSharp`, `RecordResults` |
| [WeightMass](WeightMass.lean) | `DivSigma`, `Mathlib.Basic.Real.Basic`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.LinearCombination` |
| [WeightParts](WeightParts.lean) | `WeightMass`, `Mathlib.Data.Nat.Totient` |
| [WeightAverage](WeightAverage.lean) | `WeightParts` |
| [WeightIncrement](WeightIncrement.lean) | `WeightAverage` |
| [WeightBounds](WeightBounds.lean) | `WeightIncrement` |
| [WeightGrowth](WeightGrowth.lean) | `WeightBounds` |
| [WeightTransfer](WeightTransfer.lean) | `WeightGrowth` |
| [WeightMain](WeightMain.lean) | `WeightTransfer`, `RangeBridge`, `Mathlib.Analysis.Real.Pi.Bounds` |
| [MarkedConversion](MarkedConversion.lean) | `IsoBridge`, `Mathlib.NumberTheory.Harmonic.Bounds` |
| [UniformCutoff](UniformCutoff.lean) | `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.GCongr` |
| [LatticeCorrection](LatticeCorrection.lean) | `WeightBounds`, `RangeSpec` |
| [MarkedEstimate](MarkedEstimate.lean) | `MarkedConversion`, `UniformCutoff`, `WeightMain` |
| [ZetaInv](ZetaInv.lean) | `WeightMain`, `Mathlib.NumberTheory.LSeries.Dirichlet`, `Mathlib.NumberTheory.ZetaValues` |
| [TileBounds](TileBounds.lean) | `WeightMain`, `UniformCutoff` |
| [PrimitiveError](PrimitiveError.lean) | `ZetaInv`, `TileBounds`, `MarkedConversion` |
| [PrimitiveWindow](PrimitiveWindow.lean) | `WeightMain`, `UniformCutoff` |
| [PrimitiveInversion](PrimitiveInversion.lean) | `PrimitiveWindow`, `PrimitiveError` |
| [TileCells](TileCells.lean) | `PrimitiveWindow`, `Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar`, `Mathlib.MeasureTheory.Measure.Real`, `Mathlib.MeasureTheory.Measure.Haar.NormedSpace` |
| [WindowArea](WindowArea.lean) | `PrimitiveWindow`, `Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar`, `Mathlib.MeasureTheory.Measure.Real`, `Mathlib.MeasureTheory.Measure.Haar.NormedSpace` |
| [PrimitiveTiling](PrimitiveTiling.lean) | `TileCells`, `WindowArea`, `PrimitiveInversion` |
| [SquareGauge](SquareGauge.lean) | `WindowArea`, `Mathlib.Analysis.Complex.Isometry`, `Mathlib.MeasureTheory.Measure.Lebesgue.Complex` |
| [SquareArea](SquareArea.lean) | `SquareGauge`, `PrimitiveTiling`, `Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls` |
| [NormFrames](NormFrames.lean) | `SquareArea`, `Mathlib.NumberTheory.SumTwoSquares` |
| [OrientedLabels](OrientedLabels.lean) | `IsoSharp` |
| [PrimeCost](PrimeCost.lean) | `UniformCutoff`, `Mathlib.NumberTheory.ArithmeticFunction.Zeta`, `Mathlib.Tactic.IntervalCases` |
| [GridLabels](GridLabels.lean) | `OrientedLabels` |
| [PrimeBounds](PrimeBounds.lean) | `PrimeCost` |
| [RotatedFrames](RotatedFrames.lean) | `NormFrames`, `MarkedEstimate` |
| [FrameBasics](FrameBasics.lean) | `GridLabels`, `DirectionGram`, `LongEdge` |
| [WindowSums](WindowSums.lean) | `RotatedFrames` |
| [ErrorProduct](ErrorProduct.lean) | `PrimeBounds`, `WindowSums` |
| [FrameGrid](FrameGrid.lean) | `FrameBasics` |
| [PrimitiveEdge](PrimitiveEdge.lean) | `FrameBasics`, `Mathlib.Data.Int.GCD` |
| [Partners](Partners.lean) | `PrimitiveEdge`, `Mathlib.Data.Int.Interval` |
| [SplitKernel](SplitKernel.lean) | `ErrorProduct`, `Mathlib.NumberTheory.ArithmeticFunction.Moebius` |
| [EmbeddedMarks](EmbeddedMarks.lean) | `Partners`, `FrameGrid` |
| [UnsignedKernel](UnsignedKernel.lean) | `SplitKernel` |
| [ReducedPairs](ReducedPairs.lean) | `EmbeddedMarks` |
| [SignedKernel](SignedKernel.lean) | `UnsignedKernel` |
| [AreaKernel](AreaKernel.lean) | `SignedKernel` |
| [MissingLabel](MissingLabel.lean) | `ReducedPairs`, `Mathlib.Tactic.IntervalCases` |
| [FrameSpan](FrameSpan.lean) | `MissingLabel` |
| [WindowTerm](WindowTerm.lean) | `AreaKernel` |
| [TriangularBasis](TriangularBasis.lean) | `FrameSpan` |
| [WindowExpansion](WindowExpansion.lean) | `WindowTerm` |
| [EmbeddedWindow](EmbeddedWindow.lean) | `EmbeddedMarks`, `WindowExpansion` |
| [UniqueBasis](UniqueBasis.lean) | `TriangularBasis` |
| [BalancedBasis](BalancedBasis.lean) | `UniqueBasis` |
| [ChooseBalanced](ChooseBalanced.lean) | `BalancedBasis` |
| [CommonAxis](CommonAxis.lean) | `ChooseBalanced` |
| [BalancedOrbit](BalancedOrbit.lean) | `CommonAxis` |
| [FreeCount](FreeCount.lean) | `BalancedOrbit` |
| [GaussianFrame](GaussianFrame.lean) | `FreeCount`, `Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity` |
| [GaussianPrimes](GaussianPrimes.lean) | `GaussianFrame`, `Mathlib.NumberTheory.SumTwoSquares` |
| [CoprimeRatio](CoprimeRatio.lean) | `GaussianPrimes` |
| [RegularFrame](RegularFrame.lean) | `CoprimeRatio`, `AreaKernel` |
| [UniqueReduction](UniqueReduction.lean) | `RegularFrame` |
| [RotationCount](RotationCount.lean) | `UniqueReduction` |
| [PrimeProducts](PrimeProducts.lean) | `RotationCount` |
| [RadicalSum](RadicalSum.lean) | `PrimeProducts` |
| [RegularTotal](RegularTotal.lean) | `RadicalSum` |
| [FreeCorrection](FreeCorrection.lean) | `RegularTotal`, `MissingLabel`, `LatticeCorrection` |
| [GaussianWindow](GaussianWindow.lean) | `FreeCorrection`, `EmbeddedWindow` |
| [WindowPreimage](WindowPreimage.lean) | `GaussianWindow` |
| [GridIdentity](GridIdentity.lean) | `WindowPreimage` |
| [DirectionQuarter](DirectionQuarter.lean) | `GridIdentity` |
| [DirectionCount](DirectionCount.lean) | `DirectionQuarter` |
| [ConjugateSquares](ConjugateSquares.lean) | `DirectionCount` |
| [PolygonStep](PolygonStep.lean) | `DirectionCount` |
| [KeepLabels](KeepLabels.lean) | `ConjugateSquares` |
| [PolygonPeriod](PolygonPeriod.lean) | `PolygonStep` |
| [DirectionTable](DirectionTable.lean) | `PolygonPeriod` |
| [PolygonContents](PolygonContents.lean) | `PolygonPeriod` |
| [RigidDirections](RigidDirections.lean) | `KeepLabels` |
| [DirectionEstimate](DirectionEstimate.lean) | `RigidDirections` |
| [PolygonError](PolygonError.lean) | `PolygonContents` |
| [TableSound](TableSound.lean) | `DirectionTable`, `PolygonContents` |
| [DirectionBounds](DirectionBounds.lean) | `TableSound`, `PolygonError` |
| [SieveDivisors](SieveDivisors.lean) | `DirectionBounds` |
| [FactorLists](FactorLists.lean) | `SieveDivisors`, `DivSigma` |
| [RoughBounds](RoughBounds.lean) | `FactorLists` |
| [SieveScores](SieveScores.lean) | `FactorLists`, `ConjugateSquares` |
| [SievePrune](SievePrune.lean) | `SieveScores`, `RoughBounds` |
| [SieveTree](SieveTree.lean) | `SievePrune` |
| [SieveChain](SieveChain.lean) | `SieveTree` |
| [ShortComparisons](ShortComparisons.lean) | `SieveChain`, `DirectionEstimate` |
| [SieveBlock00](SieveBlock00.lean) | `SieveChain` |
| [SieveBlock01](SieveBlock01.lean) | `SieveChain` |
| [SieveBlock02](SieveBlock02.lean) | `SieveChain` |
| [SieveBlock03](SieveBlock03.lean) | `SieveChain` |
| [SieveBlock04](SieveBlock04.lean) | `SieveChain` |
| [SieveBlock05](SieveBlock05.lean) | `SieveChain` |
| [SieveBlock06](SieveBlock06.lean) | `SieveChain` |
| [SieveBlock07](SieveBlock07.lean) | `SieveChain` |
| [SieveBlock08](SieveBlock08.lean) | `SieveChain` |
| [SieveBlock09](SieveBlock09.lean) | `SieveChain` |
| [RecordTheorem](RecordTheorem.lean) | `ShortComparisons`, `SieveBlock00`, `SieveBlock01`, `SieveBlock02`, `SieveBlock03`, `SieveBlock04`, `SieveBlock05`, `SieveBlock06`, `SieveBlock07`, `SieveBlock08`, `SieveBlock09` |
| [Solution](Solution.lean) | `MarkedEstimate`, `LatticeCorrection`, `SquareArea`, `RecordTheorem` |
| [Audit](Audit.lean) | `Solution` |

[Attribution](../NOTICE) · [Upstream notice](UPSTREAM-NOTICE.txt)
