# Record indices for congruence classes of lattice triangles

Chen Yanxi · Lean 4.35.0 · [Paper](https://github.com/yxchen-leo/record-lattice-triangles/blob/eb32235f2c5a20902144b18bc46c94df85a2ec28/output/pdf/RecordLatticeTriangles.pdf) · [Complete source](https://github.com/yxchen-leo/record-lattice-triangles/tree/eb32235f2c5a20902144b18bc46c94df85a2ec28) · [Theorem map](https://github.com/yxchen-leo/record-lattice-triangles/blob/eb32235f2c5a20902144b18bc46c94df85a2ec28/docs/theorem-map.md)

For each positive integer $n$, count triangles of area $n$ with lattice vertices in the closed square $[0,n]^2$. Two triangles have the same signature when their sorted lists of squared side lengths agree. This identifies congruence classes, including reflections. We assign count zero at index zero and include it as the first strict record.

Felix Huber asked about the record indices [A372916](https://oeis.org/A372916) of the counts [A372915](https://oeis.org/A372915). The fifth record, 5, is the only one coprime to six. All records from the 33rd onward are divisible by six. The [final proof](lean/RecordTheorem.lean) gives a stronger assertion. For every $n\geq 106$ with $6\nmid n$, some positive multiple of six below $n$ has a strictly larger count. There are infinitely many records.

For every positive integer area $n$, the number of isosceles classes plus one is the product over $p^e\parallel n$ of $e+1$ for $p\equiv 3\pmod 4$ and $2e+1$ otherwise. In particular the empty product at $n=1$ gives zero classes.

## From the grid to the record sequence

The [solution](lean/Solution.lean) proves that the determinant enumeration counts exactly the grid signatures. It checks the initial table from 0 through 105 and proves the finite comparison from 106 through 5,000,000. The [sieve](lean/SieveChain.lean) uses three direction tables and 535 adjacent intervals, with [separate comparisons](lean/ShortComparisons.lean) at 189 and 315. The checks use kernel reduction. No result file or external enumeration is assumed.

For the remaining indices, the proof combines a divisor witness with a uniform estimate derived from primitive lattice counts and areas of rotated squares. The reductions with explicit hypotheses remain usable on their own. The [final theorems](lean/RecordTheorem.lean) discharge the geometric, sieve and analytic inputs. Position 32 in the zero-based enumeration is the 33rd record. Section 7 of the paper gives further asymptotic divisibility and record-count bounds outside this Lean comparison.

## Independent statements

This v2 candidate compares all 95 statements from the [full configuration](https://github.com/yxchen-leo/record-lattice-triangles/blob/eb32235f2c5a20902144b18bc46c94df85a2ec28/lean/comparator.json). [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000316&version=1) compared 18. The 77 additional statements were previously included in the auxiliary axiom audit. The [audit list](lean/audit.json) retains 775 supporting declarations. All proof modules and dependency pins match the linked source. The only additions to the independent statement source are definition docstrings.

Each row links to the full Lean proposition and its proof. The summaries identify the corresponding arguments. All parameters, hypotheses and endpoint conventions appear in the linked statements.

| No. | Statement | Paper and scope | Proof |
| --- | --- | --- | --- |
| 1 | [`RecordTriangleClaim.box`](lean/Challenge.lean#L240-L246) | Lemma 2.1. Integer coordinate spans under the determinant and longest edge bounds. | [Lean](lean/Solution.lean#L11) |
| 2 | [`RecordTriangleClaim.gram`](lean/Challenge.lean#L248-L252) | Lemma 2.2. Restrict the first basis coefficient and its partner when t is at least twice the inner product. | [Lean](lean/Solution.lean#L19) |
| 3 | [`RecordTriangleClaim.initialTable`](lean/Challenge.lean#L254-L256) | Proposition 6.2 and Theorem 1.1. Exact ray counts for all 106 indices from 0 through 105. | [Lean](lean/Solution.lean#L25) |
| 4 | [`RecordTriangleClaim.initialRecords`](lean/Challenge.lean#L258-L260) | Theorem 1.1. Exact list of strict records for the ray counts through 105. | [Lean](lean/Solution.lean#L29) |
| 5 | [`RecordTriangleClaim.divisorReplacement`](lean/Challenge.lean#L262-L263) | Lemma 5.1 and Section 8.3. The arithmetic witness for all n at least 5,000,000 with six not dividing n. | [Lean](lean/Solution.lean#L33) |
| 6 | [`RecordTriangleClaim.conditionalRecords`](lean/Challenge.lean#L265-L269) | Theorem 1.1. Catalogue form assuming the three hypotheses proved in Sections 8.3 and 8.4. | [Lean](lean/Solution.lean#L36) |
| 7 | [`LatticeTriangles.projection_interval`](lean/Challenge.lean#L280-L283) | Lemma 2.2. The projection on a longest edge lies strictly between its endpoints. | [Lean](lean/DirectionGram.lean#L62) |
| 8 | [`LatticeTriangles.thin_lengths`](lean/Challenge.lean#L285-L289) | Lemma 2.3. The possible shortest squared lengths are 1, 2 and 4 when the reduced partner is too long. | [Lean](lean/DirectionGram.lean#L68) |
| 9 | [`LatticeTriangles.count_lower`](lean/Challenge.lean#L291-L292) | Proof of Theorem 1.1. At least n ordinary congruence classes for every n at least two. | [Lean](lean/Sequence.lean#L44) |
| 10 | [`LatticeTriangles.records_infinite`](lean/Challenge.lean#L294-L295) | Theorem 1.1. Infinitely many strict records for the grid counts. | [Lean](lean/Sequence.lean#L57) |
| 11 | [`LatticeTriangles.nth_strictMono`](lean/Challenge.lean#L297-L298) | Section 1. The enumeration of the strict records is strictly increasing. | [Lean](lean/Sequence.lean#L70) |
| 12 | [`LatticeTriangles.nth_record`](lean/Challenge.lean#L300-L301) | Section 1. Every term of the enumeration is a strict record. | [Lean](lean/Sequence.lean#L73) |
| 13 | [`LatticeTriangles.nth_rank`](lean/Challenge.lean#L303-L304) | Sections 1 and 8.5. Exactly j earlier records precede the term of zero-based rank j. | [Lean](lean/Sequence.lean#L79) |
| 14 | [`LatticeTriangles.nth_inverse`](lean/Challenge.lean#L306-L308) | Sections 1 and 8.3. The term at the number of previous records recovers the record. | [Lean](lean/Sequence.lean#L82) |
| 15 | [`LatticeTriangles.indexed_iff`](lean/Challenge.lean#L310-L314) | Theorem 1.1. Equivalence of the sequence formulation and the catalogue predicate, counting zero first. | [Lean](lean/Sequence.lean#L93) |
| 16 | [`OMA.R_oeis_a372916_R1.grid_eq_ray`](lean/Challenge.lean#L320-L321) | Proposition 6.2. Equality of grid and determinant-ray counts for every n including zero. | [Lean](lean/GridToRay.lean#L248) |
| 17 | [`OMA.R_oeis_a372916_R1.grid_records`](lean/Challenge.lean#L323-L325) | Theorem 1.1. Exact record list through 105 for the original grid formulation. | [Lean](lean/AssembleRecords.lean#L19) |
| 18 | [`OMA.R_oeis_a372916_R1.grid_rank`](lean/Challenge.lean#L327-L329) | Theorem 1.1. Read the prior record count for any index through 106 from the finite list. | [Lean](lean/AssembleRecords.lean#L26) |
| 19 | [`OMA.R_oeis_a372916_R1.fifth`](lean/Challenge.lean#L331-L332) | Theorem 1.1. The fifth record is 5. | [Lean](lean/AssembleRecords.lean#L38) |
| 20 | [`OMA.R_oeis_a372916_R1.thirty_second`](lean/Challenge.lean#L334-L335) | Section 1 and proof of Theorem 1.1. The thirty-second record is 105. | [Lean](lean/AssembleRecords.lean#L41) |
| 21 | [`OMA.R_oeis_a372916_R1.past_prefix`](lean/Challenge.lean#L337-L338) | Proof of Theorem 1.1. A record is in position at least 33 exactly when its index is at least 106. | [Lean](lean/AssembleRecords.lean#L44) |
| 22 | [`OMA.R_oeis_a372916_R1.tail_iff`](lean/Challenge.lean#L340-L341) | Theorem 1.1. After checking the initial list, both conjectures are equivalent to divisibility of all records from index 106. | [Lean](lean/AssembleRecords.lean#L54) |
| 23 | [`OMA.R_oeis_a372916_R1.from_comparison`](lean/Challenge.lean#L343-L344) | Reduction of Theorem 1.1 to the weak comparison of the first Left to Solve reduction. | [Lean](lean/AssembleRecords.lean#L78) |
| 24 | [`OMA.R_oeis_a372916_R1_H2_R1.scale_gain`](lean/Challenge.lean#L350-L354) | Lemma 5.1. Convert the divisor inequality and the weight comparison into the main term factor 53/50. | [Lean](lean/RangeBridge.lean#L9) |
| 25 | [`OMA.R_oeis_a372916_R1_H2_R1.compare_counts`](lean/Challenge.lean#L356-L362) | Section 8.3. Two errors bounded by one fortieth still allow strict comparison under the stated main term gain. | [Lean](lean/RangeBridge.lean#L26) |
| 26 | [`OMA.R_oeis_a372916_R1_H2_R1.finite_strict`](lean/Challenge.lean#L364-L366) | Proposition 6.2, alternative proof in Section 8.4. Strict comparison given the geometric bound and the three-polygon sieve. | [Lean](lean/RangeBridge.lean#L44) |
| 27 | [`LatticeTriangles.strict_transfer`](lean/Challenge.lean#L374-L375) | Theorem 1.2 implies the weak comparison in the first reduction, including the change from grid counts to rays. | [Lean](lean/RecordResults.lean#L27) |
| 28 | [`LatticeTriangles.original_of_strict`](lean/Challenge.lean#L377-L378) | Theorem 1.2 implies both record assertions in the catalogue form. | [Lean](lean/RecordResults.lean#L30) |
| 29 | [`LatticeTriangles.indexed_of_strict`](lean/Challenge.lean#L380-L384) | Theorem 1.2 implies the two assertions about the sequence indexed as in OEIS. | [Lean](lean/RecordResults.lean#L35) |
| 30 | [`LatticeTriangles.strict_conditional`](lean/Challenge.lean#L386-L387) | Theorem 1.2 with the three hypotheses proved in Sections 8.3 and 8.4. The earlier multiple is positive and its grid count is strictly larger. | [Lean](lean/RecordResults.lean#L41) |
| 31 | [`LatticeTriangles.conditional_indexed`](lean/Challenge.lean#L389-L393) | Theorem 1.1 in the sequence formulation, assuming the three hypotheses proved in Sections 8.3 and 8.4. | [Lean](lean/RecordResults.lean#L53) |
| 32 | [`RecordTriangleClaim.isoscelesFormula`](lean/Challenge.lean#L402-L409) | Section 8.1, equation (8.1). Product formula for one plus the number of isosceles grid signatures for every positive index. | [Lean](lean/Solution.lean#L45) |
| 33 | [`LatticeTriangles.side_identity`](lean/Challenge.lean#L458-L463) | Section 2. Heron's identity for squared grid lengths and prescribed area. | [Lean](lean/IsoArithmetic.lean#L25) |
| 34 | [`LatticeTriangles.iso_factors`](lean/Challenge.lean#L465-L467) | Section 2. Factor the squared base as four times a divisor of the square of the index. | [Lean](lean/IsoArithmetic.lean#L47) |
| 35 | [`LatticeTriangles.no_equilateral`](lean/Challenge.lean#L469-L472) | Section 2. Exclude a positive integral equilateral triangle. | [Lean](lean/IsoArithmetic.lean#L102) |
| 36 | [`LatticeTriangles.split_norm`](lean/Challenge.lean#L474-L477) | Section 8.1. Split a sum-of-two-squares divisor into its square and common norm factors. | [Lean](lean/IsoData.lean#L48) |
| 37 | [`LatticeTriangles.realize_norm`](lean/Challenge.lean#L479-L481) | Section 8.1. Every proper norm divisor yields an isosceles triangle in the box. | [Lean](lean/IsoFit.lean#L87) |
| 38 | [`LatticeTriangles.iso_param`](lean/Challenge.lean#L483-L485) | Section 8.1. Every isosceles signature comes from a proper norm divisor. | [Lean](lean/IsoCount.lean#L51) |
| 39 | [`LatticeTriangles.iso_injective`](lean/Challenge.lean#L487-L488) | Section 8.1. Injectivity of the map from the half-base parameter to the sorted squared lengths. | [Lean](lean/IsoCount.lean#L81) |
| 40 | [`LatticeTriangles.iso_image`](lean/Challenge.lean#L490-L492) | Section 8.1. Equality of the grid set with the image of the proper norm divisors. | [Lean](lean/IsoCount.lean#L99) |
| 41 | [`LatticeTriangles.iso_count`](lean/Challenge.lean#L494-L496) | Section 8.1. Removing the last square divisor changes the cardinality by one. | [Lean](lean/IsoCount.lean#L110) |
| 42 | [`LatticeTriangles.iso_bound`](lean/Challenge.lean#L498-L500) | Equation (2.2). Bound the isosceles count plus one by the number of divisors of the square. | [Lean](lean/IsoCount.lean#L116) |
| 43 | [`LatticeTriangles.norm_product`](lean/Challenge.lean#L502-L504) | Equation (8.1). Evaluate the norm-divisor count prime by prime. | [Lean](lean/IsoProduct.lean#L86) |
| 44 | [`LatticeTriangles.divisor_lower`](lean/Challenge.lean#L506-L508) | Section 8.1. Lower bound the correction by the ordinary divisor count. | [Lean](lean/IsoSharp.lean#L18) |
| 45 | [`LatticeTriangles.divisor_equality`](lean/Challenge.lean#L510-L513) | Section 8.1. Criterion for equality with the divisor count of the square. | [Lean](lean/IsoSharp.lean#L30) |
| 46 | [`LatticeTriangles.count_with_product`](lean/Challenge.lean#L515-L518) | Sections 2 and 8.1. Recover twice the grid count from the oriented count and the prime product. | [Lean](lean/IsoSharp.lean#L77) |
| 47 | [`LatticeTriangles.corrected`](lean/Challenge.lean#L520-L523) | Section 8.4. From the oriented estimate to the corrected inequalities, including the equality case. | [Lean](lean/IsoBridge.lean#L34) |
| 48 | [`LatticeTriangles.original_geometry`](lean/Challenge.lean#L525-L526) | Section 8.4. Recover the geometric part H1 from the oriented estimate. | [Lean](lean/IsoBridge.lean#L51) |
| 49 | [`LatticeTriangles.precise_of_old`](lean/Challenge.lean#L528-L529) | Section 8.4. Deduce the comparison with exact corrections from the divisor test H2. | [Lean](lean/IsoBridge.lean#L60) |
| 50 | [`LatticeTriangles.precise_finite`](lean/Challenge.lean#L531-L534) | Section 8.4. Finite strict comparison assuming the oriented estimate and corrected sieve. | [Lean](lean/IsoBridge.lean#L66) |
| 51 | [`LatticeTriangles.precise_strict`](lean/Challenge.lean#L536-L538) | Theorem 1.2. Reduction to the oriented estimate, corrected sieve and uniform estimate. | [Lean](lean/IsoBridge.lean#L74) |
| 52 | [`LatticeTriangles.precise_records`](lean/Challenge.lean#L540-L542) | Theorem 1.1. Conditional version using the corrected comparison. | [Lean](lean/IsoBridge.lean#L81) |
| 53 | [`LatticeTriangles.Weight.ratio_mul`](lean/Challenge.lean#L593-L596) | Lemma 4.3. The marginal divisor-sum ratio decreases on multiplication and stays equal under coprimality. | [Lean](lean/WeightMass.lean#L95) |
| 54 | [`LatticeTriangles.Weight.reciprocal_sum`](lean/Challenge.lean#L598-L600) | Section 4. Write the normalized mass as a reciprocal divisor sum. | [Lean](lean/WeightBounds.lean#L32) |
| 55 | [`LatticeTriangles.Weight.average_formula`](lean/Challenge.lean#L602-L605) | Definition 4. The totient-weighted average in divisor-product form. | [Lean](lean/WeightAverage.lean#L48) |
| 56 | [`LatticeTriangles.Weight.increment`](lean/Challenge.lean#L607-L611) | Lemma 4.3. Change in the unnormalized sum when one prime exponent increases. | [Lean](lean/WeightIncrement.lean#L63) |
| 57 | [`LatticeTriangles.Weight.average_range`](lean/Challenge.lean#L613-L615) | Lemma 4.3. Bounds for the weighted average of an admissible area function. | [Lean](lean/WeightMain.lean#L49) |
| 58 | [`LatticeTriangles.Weight.growth`](lean/Challenge.lean#L617-L621) | Lemma 4.3. Both weight ratios, including equality for a quotient with no split prime. | [Lean](lean/WeightGrowth.lean#L72) |
| 59 | [`LatticeTriangles.Weight.exchange`](lean/Challenge.lean#L623-L627) | Section 5. Weight exchange with a nonsplit replacement factor. | [Lean](lean/WeightTransfer.lean#L44) |
| 60 | [`LatticeTriangles.Weight.replacement`](lean/Challenge.lean#L629-L633) | Section 8.3. The ratio test for a replacement from the specified list. | [Lean](lean/WeightTransfer.lean#L91) |
| 61 | [`LatticeTriangles.Weight.lower`](lean/Challenge.lean#L635-L637) | Section 8.3. Strict lower bound of nine tenths for the normalized main weight. | [Lean](lean/WeightMain.lean#L57) |
| 62 | [`LatticeTriangles.H_formula`](lean/Challenge.lean#L658-L661) | Equation (3.1). Express the correction using the split part and the divisor sum on the remaining core. | [Lean](lean/LatticeCorrection.lean#L57) |
| 63 | [`LatticeTriangles.H_lower`](lean/Challenge.lean#L663-L664) | Section 3. Lower bound for the correction by twice the index. | [Lean](lean/MarkedConversion.lean#L28) |
| 64 | [`LatticeTriangles.H_upper`](lean/Challenge.lean#L666-L668) | Section 3. Logarithmic upper bound for the correction. | [Lean](lean/MarkedConversion.lean#L34) |
| 65 | [`LatticeTriangles.adjusted_exact`](lean/Challenge.lean#L670-L672) | Sections 2 and 8.3. Exact conversion from the adjusted count to the grid count. | [Lean](lean/MarkedConversion.lean#L59) |
| 66 | [`LatticeTriangles.conversion`](lean/Challenge.lean#L674-L677) | Section 4. Bound twice the grid count between the adjusted count and its logarithmic correction. | [Lean](lean/MarkedConversion.lean#L66) |
| 67 | [`LatticeTriangles.uniform_errors`](lean/Challenge.lean#L679-L682) | Proposition 5.2. Uniform bounds for the separate errors with cutoff 5,000,000. | [Lean](lean/UniformCutoff.lean#L59) |
| 68 | [`LatticeTriangles.error_cutoff`](lean/Challenge.lean#L684-L687) | Sections 5 and 8.3. Combined errors at the comparison scale. | [Lean](lean/UniformCutoff.lean#L82) |
| 69 | [`LatticeTriangles.grid_error`](lean/Challenge.lean#L689-L692) | Section 8.3. Transfer a marked-count discrepancy to the actual grid count. | [Lean](lean/MarkedEstimate.lean#L31) |
| 70 | [`LatticeTriangles.uniform_of_marked`](lean/Challenge.lean#L694-L696) | Section 8.3. Recover H3 from the area assumptions and the marked estimate. | [Lean](lean/MarkedEstimate.lean#L40) |
| 71 | [`LatticeTriangles.main_gain`](lean/Challenge.lean#L698-L701) | Lemma 5.1. An earlier index with main term gain at least 53/50 for any admissible area function. | [Lean](lean/MarkedEstimate.lean#L50) |
| 72 | [`LatticeTriangles.large_of_marked`](lean/Challenge.lean#L703-L706) | Proposition 5.2. Strict comparison at large indices assuming the area and marked estimates. | [Lean](lean/MarkedEstimate.lean#L55) |
| 73 | [`LatticeTriangles.comparison_of_marked`](lean/Challenge.lean#L708-L710) | Theorem 1.2. Reduction to four specified inputs using the corrected sieve. | [Lean](lean/MarkedEstimate.lean#L60) |
| 74 | [`LatticeTriangles.records_of_marked`](lean/Challenge.lean#L712-L714) | Theorem 1.1. Deduction from the same four inputs. | [Lean](lean/MarkedEstimate.lean#L64) |
| 75 | [`LatticeTriangles.Primitive.inv_zeta_sum`](lean/Challenge.lean#L723-L724) | Lemma 4.1. The Möbius Dirichlet series at two. | [Lean](lean/ZetaInv.lean#L23) |
| 76 | [`LatticeTriangles.Primitive.zeta_tail`](lean/Challenge.lean#L726-L728) | Lemma 4.1. Bound its absolute truncation error by the reciprocal cutoff. | [Lean](lean/ZetaInv.lean#L59) |
| 77 | [`LatticeTriangles.Primitive.inversion`](lean/Challenge.lean#L760-L762) | Lemma 4.1. Recover the primitive count by Möbius inversion with a finite cutoff. | [Lean](lean/PrimitiveInversion.lean#L35) |
| 78 | [`LatticeTriangles.Primitive.region_area`](lean/Challenge.lean#L773-L775) | Lemma 4.1. Quadratic scaling of area for a gauge region. | [Lean](lean/WindowArea.lean#L50) |
| 79 | [`LatticeTriangles.Primitive.tiling`](lean/Challenge.lean#L783-L785) | Lemma 4.1. Inner and outer bounds from the unit-square tiling. | [Lean](lean/PrimitiveTiling.lean#L52) |
| 80 | [`LatticeTriangles.Primitive.count_error`](lean/Challenge.lean#L787-L790) | Lemma 4.1. Uniform primitive-point error for gauges with the stated area bounds. | [Lean](lean/PrimitiveTiling.lean#L76) |
| 81 | [`LatticeTriangles.Squares.valid`](lean/Challenge.lean#L809-L810) | Definition 3. The minimum of rotated square gauges has the required regularity. | [Lean](lean/SquareGauge.lean#L89) |
| 82 | [`LatticeTriangles.Squares.frame_comparison`](lean/Challenge.lean#L812-L815) | Section 3.2. Area comparison under rotated frame inclusion. | [Lean](lean/SquareArea.lean#L34) |
| 83 | [`LatticeTriangles.Squares.lower_area`](lean/Challenge.lean#L817-L818) | Section 3.2. Normalized area is at least one. | [Lean](lean/SquareArea.lean#L49) |
| 84 | [`LatticeTriangles.Squares.upper_area`](lean/Challenge.lean#L820-L821) | Section 3.2. Normalized area is at most half of pi. | [Lean](lean/SquareArea.lean#L67) |
| 85 | [`LatticeTriangles.Squares.primitive_discrepancy`](lean/Challenge.lean#L823-L825) | Lemma 4.1. Primitive discrepancy for each nonempty finite family of rotated squares. | [Lean](lean/SquareArea.lean#L84) |
| 86 | [`LatticeTriangles.Marks.direction_estimate`](lean/Challenge.lean#L832-L833) | Section 8.4. Oriented estimate for every n at least three, with the reverse bound when the selected prime exhausts the split part. | [Lean](lean/DirectionEstimate.lean#L78) |
| 87 | [`LatticeTriangles.area_estimate`](lean/Challenge.lean#L840-L841) | Sections 3 and 4. A single area function is admissible and satisfies the marked-count estimate. | [Lean](lean/RecordTheorem.lean#L43) |
| 88 | [`LatticeTriangles.geometry`](lean/Challenge.lean#L843-L844) | Section 8.4. Both geometric inequalities of H1 on the full stated domain. | [Lean](lean/RecordTheorem.lean#L46) |
| 89 | [`LatticeTriangles.finite_sieve`](lean/Challenge.lean#L846-L847) | Section 8.4, equation (8.2). H2 for all eligible indices from 106 through 5,000,000. | [Lean](lean/RecordTheorem.lean#L49) |
| 90 | [`LatticeTriangles.precise_sieve`](lean/Challenge.lean#L849-L850) | Section 8.4. The same finite test with the exact isosceles correction at both indices. | [Lean](lean/RecordTheorem.lean#L52) |
| 91 | [`LatticeTriangles.uniform_estimate`](lean/Challenge.lean#L852-L853) | Section 8.3. H3 with the lower bound, the uniform error and the replacement inequality. | [Lean](lean/RecordTheorem.lean#L55) |
| 92 | [`LatticeTriangles.strict_comparison`](lean/Challenge.lean#L855-L856) | Theorem 1.2. Strict comparison at every index at least 106 not divisible by six. | [Lean](lean/RecordTheorem.lean#L58) |
| 93 | [`LatticeTriangles.record_conjectures`](lean/Challenge.lean#L858-L859) | Theorem 1.1. The two conjectures in the catalogue formulation, including the rank of five. | [Lean](lean/RecordTheorem.lean#L61) |
| 94 | [`LatticeTriangles.record_tail`](lean/Challenge.lean#L861-L862) | Theorem 1.1. Every record index at least 106 is divisible by six. | [Lean](lean/RecordTheorem.lean#L64) |
| 95 | [`LatticeTriangles.indexed_records`](lean/Challenge.lean#L866-L870) | Theorem 1.1. Both conclusions for the indexed sequence with zero-based ranks four and 32. | [Lean](lean/RecordTheorem.lean#L69) |

## Reproduce

Run these commands from the repository root with the pinned Lean toolchain available.

~~~sh
cd lean
lake exe cache get
lake build Solution Challenge Audit
lake comparator --config comparator.json
~~~

There are 95 deliberate placeholders in the question. The proof graph does not import the question. The [audit](lean/Audit.lean) reports the axioms of all 870 selected and supporting declarations. The linked development also has [instructions for fresh builds and export replay](https://github.com/yxchen-leo/record-lattice-triangles/blob/eb32235f2c5a20902144b18bc46c94df85a2ec28/docs/reproducibility.md).

The [source notice](NOTICE) and [upstream notice](lean/UPSTREAM-NOTICE.txt) credit the adapted problem, reductions and earlier proofs. The manuscript remains at its source. See the [Apache License](LICENSE) for the software terms.
