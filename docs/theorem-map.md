# Theorem map

[Paper](../output/pdf/RecordLatticeTriangles.pdf) · [Lean project](../lean/README.md) · [Structured metadata](../formalization.yaml) · [All 978 declarations](lean-declarations.csv)

The original grid statement is `record_conjectures` in [RecordTheorem](../lean/RecordTheorem.lean). Its indexed form is `indexed_records`. Both count zero as the first record. [Sequence](../lean/Sequence.lean) gives an independent proof of infinitude. The finite proof uses the three-polygon argument of Section 8.5. The C and Python runs independently test the arithmetic.

[Section 7](../paper/sections/07-divisibility.tex) begins with the [normalized area increment](../lean/CornerGain.lean). The [divisibility proof](../lean/GrowingDivisibility.lean) gives one threshold for all the divisors at each index. The [density proof](../lean/GrowingDensity.lean) counts records including zero and the right endpoint when it is a record. [Section 8.3](../paper/sections/07-verification.tex) connects the actual [Lean enumerator](../computations/Enumerate.lean) to the full grid by set equality. See the [proof guide](lean-bridge.md) for the dependencies and scope.

## Independent statements

[Challenge](../lean/Challenge.lean) imports only Mathlib. These [129 targets](../lean/comparator.json) are compared with declarations exported from [Solution](../lean/Solution.lean). The first 95 retain the v1.2.0 targets. The remaining 34 cover grid signatures, Section 7 and the executable enumeration. The [CSV](lean-declarations.csv) gives the exact lines in the challenge and the proof sources.

| Statement or proof step | Lean file | Declaration |
| --- | --- | --- |
| Lemma 2.1. Integer coordinate spans under the determinant and longest edge bounds | [Solution](../lean/Solution.lean#L13) | `RecordTriangleClaim.box` |
| Lemma 2.2. Restrict the first basis coefficient and its partner when t is at least twice the inner product | [Solution](../lean/Solution.lean#L21) | `RecordTriangleClaim.gram` |
| Proposition 6.2 and Theorem 1.1. Exact ray counts for all 106 indices from 0 through 105 | [Solution](../lean/Solution.lean#L27) | `RecordTriangleClaim.initialTable` |
| Theorem 1.1. Exact list of strict records for the ray counts through 105 | [Solution](../lean/Solution.lean#L31) | `RecordTriangleClaim.initialRecords` |
| Lemma 5.1 and Section 8.4. The arithmetic witness for all n at least 5,000,000 with six not dividing n | [Solution](../lean/Solution.lean#L35) | `RecordTriangleClaim.divisorReplacement` |
| Theorem 1.1. Catalogue form assuming the three hypotheses proved in Sections 8.4 and 8.5 | [Solution](../lean/Solution.lean#L38) | `RecordTriangleClaim.conditionalRecords` |
| Lemma 2.2. The projection on a longest edge lies strictly between its endpoints | [DirectionGram](../lean/DirectionGram.lean#L62) | `LatticeTriangles.projection_interval` |
| Lemma 2.3. The possible shortest squared lengths are 1, 2 and 4 when the reduced partner is too long | [DirectionGram](../lean/DirectionGram.lean#L68) | `LatticeTriangles.thin_lengths` |
| Proof of Theorem 1.1. At least n ordinary congruence classes for every n at least two | [Sequence](../lean/Sequence.lean#L44) | `LatticeTriangles.count_lower` |
| Theorem 1.1. Infinitely many strict records for the grid counts | [Sequence](../lean/Sequence.lean#L57) | `LatticeTriangles.records_infinite` |
| Section 1. The enumeration of the strict records is strictly increasing | [Sequence](../lean/Sequence.lean#L70) | `LatticeTriangles.nth_strictMono` |
| Section 1. Every term of the enumeration is a strict record | [Sequence](../lean/Sequence.lean#L73) | `LatticeTriangles.nth_record` |
| Sections 1 and 8.6. Exactly j earlier records precede the term of zero-based rank j | [Sequence](../lean/Sequence.lean#L79) | `LatticeTriangles.nth_rank` |
| Sections 1 and 8.4. The term at the number of previous records recovers the record | [Sequence](../lean/Sequence.lean#L82) | `LatticeTriangles.nth_inverse` |
| Theorem 1.1. Equivalence of the sequence formulation and the catalogue predicate, counting zero first | [Sequence](../lean/Sequence.lean#L93) | `LatticeTriangles.indexed_iff` |
| Proposition 6.2. Equality of grid and determinant-ray counts for every n including zero | [GridToRay](../lean/GridToRay.lean#L153) | `OMA.R_oeis_a372916_R1.grid_eq_ray` |
| Theorem 1.1. Exact record list through 105 for the original grid formulation | [AssembleRecords](../lean/AssembleRecords.lean#L19) | `OMA.R_oeis_a372916_R1.grid_records` |
| Theorem 1.1. Read the prior record count for any index through 106 from the finite list | [AssembleRecords](../lean/AssembleRecords.lean#L26) | `OMA.R_oeis_a372916_R1.grid_rank` |
| Theorem 1.1. The fifth record is 5 | [AssembleRecords](../lean/AssembleRecords.lean#L38) | `OMA.R_oeis_a372916_R1.fifth` |
| Section 1 and proof of Theorem 1.1. The thirty-second record is 105 | [AssembleRecords](../lean/AssembleRecords.lean#L41) | `OMA.R_oeis_a372916_R1.thirty_second` |
| Proof of Theorem 1.1. A record is in position at least 33 exactly when its index is at least 106 | [AssembleRecords](../lean/AssembleRecords.lean#L44) | `OMA.R_oeis_a372916_R1.past_prefix` |
| Theorem 1.1. After checking the initial list, both conjectures are equivalent to divisibility of all records from index 106 | [AssembleRecords](../lean/AssembleRecords.lean#L54) | `OMA.R_oeis_a372916_R1.tail_iff` |
| Reduction of Theorem 1.1 to the weak comparison of the first Left to Solve reduction | [AssembleRecords](../lean/AssembleRecords.lean#L78) | `OMA.R_oeis_a372916_R1.from_comparison` |
| Lemma 5.1. Convert the divisor inequality and the weight comparison into the main term factor 53/50 | [RangeBridge](../lean/RangeBridge.lean#L9) | `OMA.R_oeis_a372916_R1_H2_R1.scale_gain` |
| Section 8.4. Two errors bounded by one fortieth still allow strict comparison under the stated main term gain | [RangeBridge](../lean/RangeBridge.lean#L26) | `OMA.R_oeis_a372916_R1_H2_R1.compare_counts` |
| Proposition 6.2, alternative proof in Section 8.5. Strict comparison given the geometric bound and the three-polygon sieve | [RangeBridge](../lean/RangeBridge.lean#L44) | `OMA.R_oeis_a372916_R1_H2_R1.finite_strict` |
| Theorem 1.2 implies the weak comparison in the first reduction, including the change from grid counts to rays | [RecordResults](../lean/RecordResults.lean#L27) | `LatticeTriangles.strict_transfer` |
| Theorem 1.2 implies both record assertions in the catalogue form | [RecordResults](../lean/RecordResults.lean#L30) | `LatticeTriangles.original_of_strict` |
| Theorem 1.2 implies the two assertions about the sequence indexed as in OEIS | [RecordResults](../lean/RecordResults.lean#L35) | `LatticeTriangles.indexed_of_strict` |
| Theorem 1.2 with the three hypotheses proved in Sections 8.4 and 8.5. The earlier multiple is positive and its grid count is strictly larger | [RecordResults](../lean/RecordResults.lean#L41) | `LatticeTriangles.strict_conditional` |
| Theorem 1.1 in the sequence formulation, assuming the three hypotheses proved in Sections 8.4 and 8.5 | [RecordResults](../lean/RecordResults.lean#L53) | `LatticeTriangles.conditional_indexed` |
| Section 8.1, equation (8.1). Product formula for one plus the number of isosceles grid signatures for every positive index | [Solution](../lean/Solution.lean#L47) | `RecordTriangleClaim.isoscelesFormula` |
| Section 2. Heron's identity for squared grid lengths and prescribed area | [IsoArithmetic](../lean/IsoArithmetic.lean#L25) | `LatticeTriangles.side_identity` |
| Section 2. Factor the squared base as four times a divisor of the square of the index | [IsoArithmetic](../lean/IsoArithmetic.lean#L47) | `LatticeTriangles.iso_factors` |
| Section 2. Exclude a positive integral equilateral triangle | [IsoArithmetic](../lean/IsoArithmetic.lean#L102) | `LatticeTriangles.no_equilateral` |
| Section 8.1. Split a sum-of-two-squares divisor into its square and common norm factors | [IsoData](../lean/IsoData.lean#L48) | `LatticeTriangles.split_norm` |
| Section 8.1. Every proper norm divisor yields an isosceles triangle in the box | [IsoFit](../lean/IsoFit.lean#L87) | `LatticeTriangles.realize_norm` |
| Section 8.1. Every isosceles signature comes from a proper norm divisor | [IsoCount](../lean/IsoCount.lean#L51) | `LatticeTriangles.iso_param` |
| Section 8.1. Injectivity of the map from the half-base parameter to the sorted squared lengths | [IsoCount](../lean/IsoCount.lean#L81) | `LatticeTriangles.iso_injective` |
| Section 8.1. Equality of the grid set with the image of the proper norm divisors | [IsoCount](../lean/IsoCount.lean#L99) | `LatticeTriangles.iso_image` |
| Section 8.1. Removing the last square divisor changes the cardinality by one | [IsoCount](../lean/IsoCount.lean#L110) | `LatticeTriangles.iso_count` |
| Equation (2.2). Bound the isosceles count plus one by the number of divisors of the square | [IsoCount](../lean/IsoCount.lean#L116) | `LatticeTriangles.iso_bound` |
| Equation (8.1). Evaluate the norm-divisor count prime by prime | [IsoProduct](../lean/IsoProduct.lean#L86) | `LatticeTriangles.norm_product` |
| Section 8.1. Lower bound the correction by the ordinary divisor count | [IsoSharp](../lean/IsoSharp.lean#L18) | `LatticeTriangles.divisor_lower` |
| Section 8.1. Criterion for equality with the divisor count of the square | [IsoSharp](../lean/IsoSharp.lean#L30) | `LatticeTriangles.divisor_equality` |
| Sections 2 and 8.1. Recover twice the grid count from the oriented count and the prime product | [IsoSharp](../lean/IsoSharp.lean#L77) | `LatticeTriangles.count_with_product` |
| Section 8.5. From the oriented estimate to the corrected inequalities, including the equality case | [IsoBridge](../lean/IsoBridge.lean#L34) | `LatticeTriangles.corrected` |
| Section 8.5. Recover the geometric part H1 from the oriented estimate | [IsoBridge](../lean/IsoBridge.lean#L51) | `LatticeTriangles.original_geometry` |
| Section 8.5. Deduce the comparison with exact corrections from the divisor test H2 | [IsoBridge](../lean/IsoBridge.lean#L60) | `LatticeTriangles.precise_of_old` |
| Section 8.5. Finite strict comparison assuming the oriented estimate and corrected sieve | [IsoBridge](../lean/IsoBridge.lean#L66) | `LatticeTriangles.precise_finite` |
| Theorem 1.2. Reduction to the oriented estimate, corrected sieve and uniform estimate | [IsoBridge](../lean/IsoBridge.lean#L74) | `LatticeTriangles.precise_strict` |
| Theorem 1.1. Conditional version using the corrected comparison | [IsoBridge](../lean/IsoBridge.lean#L81) | `LatticeTriangles.precise_records` |
| Lemma 4.3. The marginal divisor-sum ratio decreases on multiplication and stays equal under coprimality | [WeightMass](../lean/WeightMass.lean#L95) | `LatticeTriangles.Weight.ratio_mul` |
| Section 4. Write the normalized mass as a reciprocal divisor sum | [WeightBounds](../lean/WeightBounds.lean#L32) | `LatticeTriangles.Weight.reciprocal_sum` |
| Definition 4. The totient-weighted average in divisor-product form | [WeightAverage](../lean/WeightAverage.lean#L48) | `LatticeTriangles.Weight.average_formula` |
| Lemma 4.3. Change in the unnormalized sum when one prime exponent increases | [WeightIncrement](../lean/WeightIncrement.lean#L63) | `LatticeTriangles.Weight.increment` |
| Lemma 4.3. Bounds for the weighted average of an admissible area function | [WeightMain](../lean/WeightMain.lean#L49) | `LatticeTriangles.Weight.average_range` |
| Lemma 4.3. Both weight ratios, including equality for a quotient with no split prime | [WeightGrowth](../lean/WeightGrowth.lean#L72) | `LatticeTriangles.Weight.growth` |
| Section 5. Weight exchange with a nonsplit replacement factor | [WeightTransfer](../lean/WeightTransfer.lean#L44) | `LatticeTriangles.Weight.exchange` |
| Section 8.4. The ratio test for a replacement from the specified list | [WeightTransfer](../lean/WeightTransfer.lean#L91) | `LatticeTriangles.Weight.replacement` |
| Section 8.4. Strict lower bound of nine tenths for the normalized main weight | [WeightMain](../lean/WeightMain.lean#L57) | `LatticeTriangles.Weight.lower` |
| Equation (3.1). Express the correction using the split part and the divisor sum on the remaining core | [LatticeCorrection](../lean/LatticeCorrection.lean#L57) | `LatticeTriangles.H_formula` |
| Section 3. Lower bound for the correction by twice the index | [MarkedConversion](../lean/MarkedConversion.lean#L28) | `LatticeTriangles.H_lower` |
| Section 3. Logarithmic upper bound for the correction | [MarkedConversion](../lean/MarkedConversion.lean#L34) | `LatticeTriangles.H_upper` |
| Sections 2 and 8.4. Exact conversion from the adjusted count to the grid count | [MarkedConversion](../lean/MarkedConversion.lean#L59) | `LatticeTriangles.adjusted_exact` |
| Section 4. Bound twice the grid count between the adjusted count and its logarithmic correction | [MarkedConversion](../lean/MarkedConversion.lean#L66) | `LatticeTriangles.conversion` |
| Proposition 5.2. Uniform bounds for the separate errors with cutoff 5,000,000 | [UniformCutoff](../lean/UniformCutoff.lean#L59) | `LatticeTriangles.uniform_errors` |
| Sections 5 and 8.4. Combined errors at the comparison scale | [UniformCutoff](../lean/UniformCutoff.lean#L82) | `LatticeTriangles.error_cutoff` |
| Section 8.4. Transfer a marked-count discrepancy to the actual grid count | [MarkedEstimate](../lean/MarkedEstimate.lean#L31) | `LatticeTriangles.grid_error` |
| Section 8.4. Recover H3 from the area assumptions and the marked estimate | [MarkedEstimate](../lean/MarkedEstimate.lean#L40) | `LatticeTriangles.uniform_of_marked` |
| Lemma 5.1. An earlier index with main term gain at least 53/50 for any admissible area function | [MarkedEstimate](../lean/MarkedEstimate.lean#L50) | `LatticeTriangles.main_gain` |
| Proposition 5.2. Strict comparison at large indices assuming the area and marked estimates | [MarkedEstimate](../lean/MarkedEstimate.lean#L55) | `LatticeTriangles.large_of_marked` |
| Theorem 1.2. Reduction to four specified inputs using the corrected sieve | [MarkedEstimate](../lean/MarkedEstimate.lean#L60) | `LatticeTriangles.comparison_of_marked` |
| Theorem 1.1. Deduction from the same four inputs | [MarkedEstimate](../lean/MarkedEstimate.lean#L64) | `LatticeTriangles.records_of_marked` |
| Lemma 4.1. The Möbius Dirichlet series at two | [ZetaInv](../lean/ZetaInv.lean#L23) | `LatticeTriangles.Primitive.inv_zeta_sum` |
| Lemma 4.1. Bound its absolute truncation error by the reciprocal cutoff | [ZetaInv](../lean/ZetaInv.lean#L59) | `LatticeTriangles.Primitive.zeta_tail` |
| Lemma 4.1. Recover the primitive count by Möbius inversion with a finite cutoff | [PrimitiveInversion](../lean/PrimitiveInversion.lean#L35) | `LatticeTriangles.Primitive.inversion` |
| Lemma 4.1. Quadratic scaling of area for a gauge region | [WindowArea](../lean/WindowArea.lean#L50) | `LatticeTriangles.Primitive.region_area` |
| Lemma 4.1. Inner and outer bounds from the unit-square tiling | [PrimitiveTiling](../lean/PrimitiveTiling.lean#L52) | `LatticeTriangles.Primitive.tiling` |
| Lemma 4.1. Uniform primitive-point error for gauges with the stated area bounds | [PrimitiveTiling](../lean/PrimitiveTiling.lean#L76) | `LatticeTriangles.Primitive.count_error` |
| Definition 3. The minimum of rotated square gauges has the required regularity | [SquareGauge](../lean/SquareGauge.lean#L89) | `LatticeTriangles.Squares.valid` |
| Section 3.2. Area comparison under rotated frame inclusion | [SquareArea](../lean/SquareArea.lean#L34) | `LatticeTriangles.Squares.frame_comparison` |
| Section 3.2. Normalized area is at least one | [SquareArea](../lean/SquareArea.lean#L49) | `LatticeTriangles.Squares.lower_area` |
| Section 3.2. Normalized area is at most half of pi | [SquareArea](../lean/SquareArea.lean#L67) | `LatticeTriangles.Squares.upper_area` |
| Lemma 4.1. Primitive discrepancy for each nonempty finite family of rotated squares | [SquareArea](../lean/SquareArea.lean#L84) | `LatticeTriangles.Squares.primitive_discrepancy` |
| Section 8.5. Oriented estimate for every n at least three, with the reverse bound when the selected prime exhausts the split part | [DirectionEstimate](../lean/DirectionEstimate.lean#L78) | `LatticeTriangles.Marks.direction_estimate` |
| Sections 3 and 4. A single area function is admissible and satisfies the marked-count estimate | [RecordTheorem](../lean/RecordTheorem.lean#L43) | `LatticeTriangles.area_estimate` |
| Section 8.5. Both geometric inequalities of H1 on the full stated domain | [RecordTheorem](../lean/RecordTheorem.lean#L46) | `LatticeTriangles.geometry` |
| Section 8.5, equation (8.2). H2 for all eligible indices from 106 through 5,000,000 | [RecordTheorem](../lean/RecordTheorem.lean#L49) | `LatticeTriangles.finite_sieve` |
| Section 8.5. The same finite test with the exact isosceles correction at both indices | [RecordTheorem](../lean/RecordTheorem.lean#L52) | `LatticeTriangles.precise_sieve` |
| Section 8.4. H3 with the lower bound, the uniform error and the replacement inequality | [RecordTheorem](../lean/RecordTheorem.lean#L55) | `LatticeTriangles.uniform_estimate` |
| Theorem 1.2. Strict comparison at every index at least 106 not divisible by six | [RecordTheorem](../lean/RecordTheorem.lean#L58) | `LatticeTriangles.strict_comparison` |
| Theorem 1.1. The two conjectures in the catalogue formulation, including the rank of five | [RecordTheorem](../lean/RecordTheorem.lean#L61) | `LatticeTriangles.record_conjectures` |
| Theorem 1.1. Every record index at least 106 is divisible by six | [RecordTheorem](../lean/RecordTheorem.lean#L64) | `LatticeTriangles.record_tail` |
| Theorem 1.1. Both conclusions for the indexed sequence with zero-based ranks four and 32 | [RecordTheorem](../lean/RecordTheorem.lean#L69) | `LatticeTriangles.indexed_records` |
| Section 8.3. The set of squared-side triples on the grid equals the determinant ray set at every index, including zero | [GridToRay](../lean/GridToRay.lean#L132) | `OMA.R_oeis_a372916_R1.classes_eq_ray` |
| Lemma 7.1. Each increase of a split prime exponent to a ≥ 1 adds at least 1/(1024 a √(p^a)) to the normalized area | [CornerGain](../lean/CornerGain.lean#L200) | `LatticeTriangles.Corner.splitArea_gain` |
| Theorem 7.2. Uniform lower bound for φ(t)/t when log t ≤ Y and 2 ≤ log Y ≤ L | [GrowingTotient](../lean/GrowingTotient.lean#L119) | `LatticeTriangles.Growing.totient_bound` |
| Theorem 7.2. Inserting a prime at an index missing a power up to the cutoff gains a factor at least 1 + 100L/Y | [GrowingGain](../lean/GrowingGain.lean#L184) | `LatticeTriangles.Growing.prime_gain` |
| Theorem 7.2. A missing small prime power yields a strictly earlier positive index with controlled size and larger weight | [GrowingRemoval](../lean/GrowingRemoval.lean#L199) | `LatticeTriangles.Growing.competitor` |
| Theorem 7.2. Under the explicit logarithmic bounds a missing prime power forces a larger triangle count at an earlier index | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L98) | `LatticeTriangles.Growing.beaten` |
| Theorem 7.2. All positive integers up to X(n) divide a record n ≥ 6 when 1 + log log n ≥ 10⁹ | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L138) | `LatticeTriangles.Growing.divides_of_large_log` |
| Theorem 7.2. Eventually every record n is divisible by the least common multiple through floor X(n) | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L151) | `LatticeTriangles.Growing.growing_lcm` |
| Theorem 7.2. The real cutoff X(n) tends to infinity | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L179) | `LatticeTriangles.Growing.X_atTop` |
| Theorem 7.2. One threshold suffices for every positive divisor candidate up to X(n) at that index | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L184) | `LatticeTriangles.Growing.growing_divisors` |
| Theorem 7.2. For each real θ < 2/3 every sufficiently large record n is divisible by every positive integer up to (log n)^θ | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L192) | `LatticeTriangles.Growing.log_power_divisors` |
| Theorem 7.2. Each fixed positive integer divides every sufficiently large record | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L198) | `LatticeTriangles.Growing.fixed_divisor` |
| Theorem 7.2. The same least common multiple divides the record at every sufficiently large zero-based rank | [GrowingDensity](../lean/GrowingDensity.lean#L25) | `LatticeTriangles.Growing.indexed_lcm` |
| Corollary 7.3. All records in [√N, N] share the least common multiple through floor(X(N)/2) for large N | [GrowingDensity](../lean/GrowingDensity.lean#L51) | `LatticeTriangles.Growing.common_divisor` |
| Corollary 7.3. The number of strict records in [0,N] is eventually at most 3N exp(−X(N)/16) | [GrowingDensity](../lean/GrowingDensity.lean#L124) | `LatticeTriangles.Growing.record_bound` |
| Corollary 7.3. The inclusive record count is O(N exp(−c X(N))) for some absolute c > 0 | [GrowingDensity](../lean/GrowingDensity.lean#L140) | `LatticeTriangles.Growing.record_bigO` |
| Corollary 7.3. The inclusive record count divided by N tends to zero | [GrowingDensity](../lean/GrowingDensity.lean#L149) | `LatticeTriangles.Growing.density_zero` |
| Section 8.3. Membership in the bounded walk is equivalent to the box constraints and a permitted step number | [RayWalk](../lean/RayWalk.lean#L28) | `LatticeTriangles.Enumeration.walk_iff` |
| Section 8.3. A positive horizontal step leaves the box after at most n + 1 steps | [RayWalk](../lean/RayWalk.lean#L47) | `LatticeTriangles.Enumeration.fuel_sufficient` |
| Section 8.3. A walk with positive horizontal step has no repeated point | [RayWalk](../lean/RayWalk.lean#L51) | `LatticeTriangles.Enumeration.walk_nodup` |
| Section 8.3. The extended gcd coefficient supplies a valid modular inverse | [RayWalk](../lean/RayWalk.lean#L74) | `LatticeTriangles.Enumeration.bezout_valid` |
| Section 8.3. All valid inverses give the same first abscissa, including modulus one | [RayWalk](../lean/RayWalk.lean#L84) | `LatticeTriangles.Enumeration.firstX_eq` |
| Section 8.3. The reduced and original formulas for the initial ordinate agree when the gcd divides twice the area | [RayWalk](../lean/RayWalk.lean#L99) | `LatticeTriangles.Enumeration.firstY_eq` |
| Section 8.3. For p > 0 the ray contains exactly the grid solutions of p y = q x + 2n for every valid inverse | [RayWalk](../lean/RayWalk.lean#L122) | `LatticeTriangles.Enumeration.ray_correct` |
| Section 8.3. No ray with p > 0 contains a point twice | [RayWalk](../lean/RayWalk.lean#L146) | `LatticeTriangles.Enumeration.ray_nodup` |
| Section 8.3. The list of sorted squared lengths has no repeated signature | [RayRows](../lean/RayRows.lean#L45) | `LatticeTriangles.Enumeration.signatures_nodup` |
| Section 8.3. The set of output signatures is the full grid class set for every n and every valid inverse | [RayRows](../lean/RayRows.lean#L53) | `LatticeTriangles.Enumeration.signatures_exact` |
| Section 8.3. The length of the output list is the grid count for every n | [RayRows](../lean/RayRows.lean#L67) | `LatticeTriangles.Enumeration.count_correct` |
| Section 8.3. On grid signatures the adjacent equality test detects a repeated length | [RayRows](../lean/RayRows.lean#L75) | `LatticeTriangles.Enumeration.tie_iff` |
| Section 8.3. Counting signatures with an adjacent tie yields the number of isosceles classes | [RayRows](../lean/RayRows.lean#L80) | `LatticeTriangles.Enumeration.iso_correct` |
| Section 8.3. The executable complementary divisor sum equals the clean-divisor definition of H(2n) for n > 0 | [RayRows](../lean/RayRows.lean#L91) | `LatticeTriangles.Enumeration.lattice_correct` |
| Section 8.3. Every positive row gives the index, adjusted marked count, lattice correction, isosceles count, oriented count and class count | [RayRows](../lean/RayRows.lean#L113) | `LatticeTriangles.Enumeration.row_correct` |
| Section 8.3. The two positive initial rows have the six displayed values | [RayRows](../lean/RayRows.lean#L125) | `LatticeTriangles.Enumeration.initial_rows` |
| Section 8.3. The reverse subtraction and the division by two recover the exact oriented and ordinary counts | [RayRows](../lean/RayRows.lean#L168) | `LatticeTriangles.Enumeration.recover` |

## Supporting results

The following links explain 270 steps used in the paper. [Audit.lean](../lean/Audit.lean) lists all 978 declarations. The 849 supplementary declarations enter the solution export, replay and axiom check. They do not receive a separate statement comparison.

| Statement or proof step | Lean file | Declaration |
| --- | --- | --- |
| Proof of Theorem 1.1. Identify a record by membership in the initial list and its rank | [AssembleRecords](../lean/AssembleRecords.lean#L32) | `OMA.R_oeis_a372916_R1.grid_nth` |
| First reduction in its original two-input form, using the locally proved finite table | [AssembleRecords](../lean/AssembleRecords.lean#L86) | `OMA.R_oeis_a372916_R1.assemble_records` |
| Lemma 2.2. Short-vector coefficients when t is at least twice the inner product | [DirectionGram](../lean/DirectionGram.lean#L16) | `LatticeTriangles.short_coefficients` |
| Lemma 5.1. A prime factor at least 37 supplies a replacement | [DivLarge](../lean/DivLarge.lean#L11) | `LatticeDivisors.prime_step` |
| Lemma 5.1. Combine the prime and finite tree cases | [DivResult](../lean/DivResult.lean#L30) | `LatticeDivisors.replacement` |
| Section 5. Recursive value of a finite geometric series | [DivSigma](../lean/DivSigma.lean#L37) | `LatticeDivisors.geometric_eq` |
| Section 5. Evaluation of the divisor sum from a verified factorization | [DivSigma](../lean/DivSigma.lean#L43) | `LatticeDivisors.sigma_value` |
| Section 5. Check the divisor sum of twice a positive integer from factorization data | [DivSigma](../lean/DivSigma.lean#L53) | `LatticeDivisors.S_value` |
| Section 5. Multiplication by a prime larger than twice the base | [DivSigma](../lean/DivSigma.lean#L59) | `LatticeDivisors.S_prime_mul` |
| Section 5. A successful integer test covers the corresponding multiples | [DivTree](../lean/DivTree.lean#L24) | `LatticeDivisors.pass` |
| Section 5. A terminal branch below the threshold cannot be an uncovered input | [DivTree](../lean/DivTree.lean#L36) | `LatticeDivisors.terminal` |
| Section 5. Combining the two branches of a divisibility test | [DivTree](../lean/DivTree.lean#L46) | `LatticeDivisors.branch` |
| Section 5. Soundness of the recursive test for a replacement tree | [DivTree](../lean/DivTree.lean#L72) | `LatticeDivisors.sound` |
| Section 5. Admissible factors smaller than 37 in the three cases | [DivTree](../lean/DivTree.lean#L95) | `LatticeDivisors.available_smooth` |
| Section 5. Checked tree for j equal to 2 | [DivTree2](../lean/DivTree2.lean#L436) | `LatticeDivisors.cover2` |
| Section 5. Checked tree for j equal to 3 | [DivTree3](../lean/DivTree3.lean#L349) | `LatticeDivisors.cover3` |
| Section 5. Checked tree for j equal to 6 | [DivTree6](../lean/DivTree6.lean#L68) | `LatticeDivisors.cover6` |
| Lemma 2.1. Coordinate form of containment in a translate of the prescribed box | [LongEdge](../lean/LongEdge.lean#L37) | `LatticeTriangles.box_of_longest` |
| Proposition 5.2. Strict comparison for the large range from the weight estimate and the arithmetic witness | [RangeBridge](../lean/RangeBridge.lean#L51) | `OMA.R_oeis_a372916_R1_H2_R1.asymptotic_strict` |
| Theorem 1.2. Join the finite and large ranges with four premises | [RangeBridge](../lean/RangeBridge.lean#L80) | `OMA.R_oeis_a372916_R1_H2_R1.strict` |
| Theorem 1.2. Discard strictness and write the earlier multiple in the form six times an integer | [RangeBridge](../lean/RangeBridge.lean#L86) | `OMA.R_oeis_a372916_R1_H2_R1.weaken` |
| Section 8.4. The second reduction to four premises in its original weak form | [RangeBridge](../lean/RangeBridge.lean#L91) | `OMA.R_oeis_a372916_R1_H2_R1.main` |
| Proposition 6.2, determinant enumeration. Tree size equals the cardinality of its keys | [RayCount](../lean/RayCount.lean#L80) | `A372916Box.mass_eq` |
| Proposition 6.2, determinant enumeration. Correctness of insertion in an ordered tree | [RayCount](../lean/RayCount.lean#L96) | `A372916Box.push_ok` |
| Proposition 6.2, determinant enumeration. Monotonicity of the encoding in the sum of its arguments | [RayCount](../lean/RayCount.lean#L145) | `A372916Box.cp_lt` |
| Proposition 6.2, determinant enumeration. Injectivity of the ordered pair encoding | [RayCount](../lean/RayCount.lean#L150) | `A372916Box.cp_inj` |
| Proposition 6.2, determinant enumeration. Injectivity of the change of keys | [RayCount](../lean/RayCount.lean#L158) | `A372916Box.scramble_inj` |
| Proposition 6.2, determinant enumeration. Equivalence between equal codes and three equal elementary symmetric polynomials | [RayCount](../lean/RayCount.lean#L169) | `A372916Box.tag_eq` |
| Proposition 6.2, determinant enumeration. Swapping the first two lengths | [RayCount](../lean/RayCount.lean#L183) | `A372916Box.tag_swap` |
| Proposition 6.2, determinant enumeration. Swapping the last two lengths | [RayCount](../lean/RayCount.lean#L189) | `A372916Box.tag_last` |
| Proposition 6.2, determinant enumeration. Equal codes and a fixed leading length imply a permutation | [RayCount](../lean/RayCount.lean#L195) | `A372916Box.tag_tail` |
| Proposition 6.2, determinant enumeration. Equality of the codes recovers a permutation | [RayCount](../lean/RayCount.lean#L217) | `A372916Box.tag_perm` |
| Proposition 6.2, determinant enumeration. Code of a sorted triple | [RayCount](../lean/RayCount.lean#L240) | `A372916Box.label_triple` |
| Proposition 6.2, determinant enumeration. Equality of the sorted triples with equal codes | [RayCount](../lean/RayCount.lean#L245) | `A372916Box.triple_eq` |
| Proposition 6.2, determinant enumeration. Characterization of the integer points on one line | [RayCount](../lean/RayCount.lean#L258) | `A372916Box.line_iff` |
| Proposition 6.2, determinant enumeration. Existence of a ray parameter under the determinant condition | [RayCount](../lean/RayCount.lean#L300) | `A372916Box.ray_iff` |
| Proposition 6.2, determinant enumeration. Membership in the raw list of signatures | [RayCount](../lean/RayCount.lean#L337) | `A372916Box.mem_raw` |
| Proposition 6.2, determinant enumeration. Preservation of a signature when changing the vertex | [RayCount](../lean/RayCount.lean#L360) | `A372916Box.pivot_sig` |
| Proposition 6.2, determinant enumeration. From a determinant solution with width at least height to the encoded set | [RayCount](../lean/RayCount.lean#L369) | `A372916Box.forward` |
| Proposition 6.2, determinant enumeration. A choice of orientation for the encoded count | [RayCount](../lean/RayCount.lean#L385) | `A372916Box.orient` |
| Proposition 6.2, determinant enumeration. Set of codes in the enumeration | [RayCount](../lean/RayCount.lean#L401) | `A372916Box.image_raw` |
| Proposition 6.2, determinant enumeration. Injectivity on the enumerated signatures | [RayCount](../lean/RayCount.lean#L414) | `A372916Box.label_inj` |
| Proposition 6.2, determinant enumeration. Change to an equivalent predicate | [RayCount](../lean/RayCount.lean#L425) | `A372916Box.spec_congr` |
| Proposition 6.2, determinant enumeration. Specification of a bounded loop | [RayCount](../lean/RayCount.lean#L431) | `A372916Box.spec_loop` |
| Proposition 6.2, determinant enumeration. Specification of a conditional update | [RayCount](../lean/RayCount.lean#L458) | `A372916Box.spec_test` |
| Proposition 6.2, determinant enumeration. Recording one signature | [RayCount](../lean/RayCount.lean#L471) | `A372916Box.spec_record` |
| Proposition 6.2, determinant enumeration. Visiting one point of a ray | [RayCount](../lean/RayCount.lean#L479) | `A372916Box.spec_visit` |
| Proposition 6.2, determinant enumeration. Equality between two codes when the third vertex has smaller first coordinate | [RayCount](../lean/RayCount.lean#L488) | `A372916Box.rtag_eq` |
| Proposition 6.2, determinant enumeration. Loop bounds for the block before simplifying the determinant test | [RayCount](../lean/RayCount.lean#L495) | `A372916Box.spec_block0` |
| Proposition 6.2, determinant enumeration. Block for a fixed pair of coordinates | [RayCount](../lean/RayCount.lean#L512) | `A372916Box.spec_block` |
| Proposition 6.2, determinant enumeration. Row for a fixed first coordinate | [RayCount](../lean/RayCount.lean#L557) | `A372916Box.spec_row` |
| Proposition 6.2, determinant enumeration. Correctness of the whole tree construction | [RayCount](../lean/RayCount.lean#L566) | `A372916Box.tree_semantics` |
| Proposition 6.2, determinant enumeration. Exact ray count via the ordered tree for every positive input | [RayCount](../lean/RayCount.lean#L581) | `A372916Box.all_sizes` |
| Section 6. Determinant counts before index six | [RayTable](../lean/RayTable.lean#L9) | `A372916Box.countSmall` |
| Section 6. Verified equality for the table entry at index 6 | [RayTable](../lean/RayTable.lean#L14) | `A372916Box.count6` |
| Section 6. Verified equality for the table entry at index 7 | [RayTable](../lean/RayTable.lean#L18) | `A372916Box.count7` |
| Section 6. Verified equality for the table entry at index 8 | [RayTable](../lean/RayTable.lean#L22) | `A372916Box.count8` |
| Section 6. Verified equality for the table entry at index 9 | [RayTable](../lean/RayTable.lean#L26) | `A372916Box.count9` |
| Section 6. Verified equality for the table entry at index 10 | [RayTable](../lean/RayTable.lean#L30) | `A372916Box.count10` |
| Section 6. Verified equality for the table entry at index 11 | [RayTable](../lean/RayTable.lean#L34) | `A372916Box.count11` |
| Section 6. Verified equality for the table entry at index 12 | [RayTable](../lean/RayTable.lean#L38) | `A372916Box.count12` |
| Section 6. Verified equality for the table entry at index 13 | [RayTable](../lean/RayTable.lean#L42) | `A372916Box.count13` |
| Section 6. Verified equality for the table entry at index 14 | [RayTable](../lean/RayTable.lean#L46) | `A372916Box.count14` |
| Section 6. Verified equality for the table entry at index 15 | [RayTable](../lean/RayTable.lean#L50) | `A372916Box.count15` |
| Section 6. Verified equality for the table entry at index 16 | [RayTable](../lean/RayTable.lean#L54) | `A372916Box.count16` |
| Section 6. Verified equality for the table entry at index 17 | [RayTable](../lean/RayTable.lean#L58) | `A372916Box.count17` |
| Section 6. Verified equality for the table entry at index 18 | [RayTable](../lean/RayTable.lean#L62) | `A372916Box.count18` |
| Section 6. Verified equality for the table entry at index 19 | [RayTable](../lean/RayTable.lean#L66) | `A372916Box.count19` |
| Section 6. Verified equality for the table entry at index 20 | [RayTable](../lean/RayTable.lean#L70) | `A372916Box.count20` |
| Section 6. Verified equality for the table entry at index 21 | [RayTable](../lean/RayTable.lean#L74) | `A372916Box.count21` |
| Section 6. Verified equality for the table entry at index 22 | [RayTable](../lean/RayTable.lean#L78) | `A372916Box.count22` |
| Section 6. Verified equality for the table entry at index 23 | [RayTable](../lean/RayTable.lean#L82) | `A372916Box.count23` |
| Section 6. Verified equality for the table entry at index 24 | [RayTable](../lean/RayTable.lean#L86) | `A372916Box.count24` |
| Section 6. Verified equality for the table entry at index 25 | [RayTable](../lean/RayTable.lean#L90) | `A372916Box.count25` |
| Section 6. Verified equality for the table entry at index 26 | [RayTable](../lean/RayTable.lean#L94) | `A372916Box.count26` |
| Section 6. Verified equality for the table entry at index 27 | [RayTable](../lean/RayTable.lean#L98) | `A372916Box.count27` |
| Section 6. Verified equality for the table entry at index 28 | [RayTable](../lean/RayTable.lean#L102) | `A372916Box.count28` |
| Section 6. Verified equality for the table entry at index 29 | [RayTable](../lean/RayTable.lean#L106) | `A372916Box.count29` |
| Section 6. Verified equality for the table entry at index 30 | [RayTable](../lean/RayTable.lean#L110) | `A372916Box.count30` |
| Section 6. Verified equality for the table entry at index 31 | [RayTable](../lean/RayTable.lean#L114) | `A372916Box.count31` |
| Section 6. Verified equality for the table entry at index 32 | [RayTable](../lean/RayTable.lean#L118) | `A372916Box.count32` |
| Section 6. Verified equality for the table entry at index 33 | [RayTable](../lean/RayTable.lean#L122) | `A372916Box.count33` |
| Section 6. Verified equality for the table entry at index 34 | [RayTable](../lean/RayTable.lean#L126) | `A372916Box.count34` |
| Section 6. Verified equality for the table entry at index 35 | [RayTable](../lean/RayTable.lean#L130) | `A372916Box.count35` |
| Section 6. Verified equality for the table entry at index 36 | [RayTable](../lean/RayTable.lean#L134) | `A372916Box.count36` |
| Section 6. Verified equality for the table entry at index 37 | [RayTable](../lean/RayTable.lean#L138) | `A372916Box.count37` |
| Section 6. Verified equality for the table entry at index 38 | [RayTable](../lean/RayTable.lean#L142) | `A372916Box.count38` |
| Section 6. Verified equality for the table entry at index 39 | [RayTable](../lean/RayTable.lean#L146) | `A372916Box.count39` |
| Section 6. Verified equality for the table entry at index 40 | [RayTable](../lean/RayTable.lean#L150) | `A372916Box.count40` |
| Section 6. Verified equality for the table entry at index 41 | [RayTable](../lean/RayTable.lean#L154) | `A372916Box.count41` |
| Section 6. Verified equality for the table entry at index 42 | [RayTable](../lean/RayTable.lean#L158) | `A372916Box.count42` |
| Section 6. Verified equality for the table entry at index 43 | [RayTable](../lean/RayTable.lean#L162) | `A372916Box.count43` |
| Section 6. Verified equality for the table entry at index 44 | [RayTable](../lean/RayTable.lean#L166) | `A372916Box.count44` |
| Section 6. Verified equality for the table entry at index 45 | [RayTable](../lean/RayTable.lean#L170) | `A372916Box.count45` |
| Section 6. Verified equality for the table entry at index 46 | [RayTable](../lean/RayTable.lean#L174) | `A372916Box.count46` |
| Section 6. Verified equality for the table entry at index 47 | [RayTable](../lean/RayTable.lean#L178) | `A372916Box.count47` |
| Section 6. Verified equality for the table entry at index 48 | [RayTable](../lean/RayTable.lean#L182) | `A372916Box.count48` |
| Section 6. Verified equality for the table entry at index 49 | [RayTable](../lean/RayTable.lean#L186) | `A372916Box.count49` |
| Section 6. Verified equality for the table entry at index 50 | [RayTable](../lean/RayTable.lean#L190) | `A372916Box.count50` |
| Section 6. Verified equality for the table entry at index 51 | [RayTable](../lean/RayTable.lean#L194) | `A372916Box.count51` |
| Section 6. Verified equality for the table entry at index 52 | [RayTable](../lean/RayTable.lean#L198) | `A372916Box.count52` |
| Section 6. Verified equality for the table entry at index 53 | [RayTable](../lean/RayTable.lean#L202) | `A372916Box.count53` |
| Section 6. Verified equality for the table entry at index 54 | [RayTable](../lean/RayTable.lean#L206) | `A372916Box.count54` |
| Section 6. Verified equality for the table entry at index 55 | [RayTable](../lean/RayTable.lean#L210) | `A372916Box.count55` |
| Section 6. Verified equality for the table entry at index 56 | [RayTable](../lean/RayTable.lean#L214) | `A372916Box.count56` |
| Section 6. Verified equality for the table entry at index 57 | [RayTable](../lean/RayTable.lean#L218) | `A372916Box.count57` |
| Section 6. Verified equality for the table entry at index 58 | [RayTable](../lean/RayTable.lean#L222) | `A372916Box.count58` |
| Section 6. Verified equality for the table entry at index 59 | [RayTable](../lean/RayTable.lean#L226) | `A372916Box.count59` |
| Section 6. Verified equality for the table entry at index 60 | [RayTable](../lean/RayTable.lean#L230) | `A372916Box.count60` |
| Section 6. Verified equality for the table entry at index 61 | [RayTable](../lean/RayTable.lean#L234) | `A372916Box.count61` |
| Section 6. Verified equality for the table entry at index 62 | [RayTable](../lean/RayTable.lean#L238) | `A372916Box.count62` |
| Section 6. Verified equality for the table entry at index 63 | [RayTable](../lean/RayTable.lean#L242) | `A372916Box.count63` |
| Section 6. Verified equality for the table entry at index 64 | [RayTable](../lean/RayTable.lean#L246) | `A372916Box.count64` |
| Section 6. Verified equality for the table entry at index 65 | [RayTable](../lean/RayTable.lean#L250) | `A372916Box.count65` |
| Section 6. Verified equality for the table entry at index 66 | [RayTable](../lean/RayTable.lean#L254) | `A372916Box.count66` |
| Section 6. Verified equality for the table entry at index 67 | [RayTable](../lean/RayTable.lean#L258) | `A372916Box.count67` |
| Section 6. Verified equality for the table entry at index 68 | [RayTable](../lean/RayTable.lean#L262) | `A372916Box.count68` |
| Section 6. Verified equality for the table entry at index 69 | [RayTable](../lean/RayTable.lean#L266) | `A372916Box.count69` |
| Section 6. Verified equality for the table entry at index 70 | [RayTable](../lean/RayTable.lean#L270) | `A372916Box.count70` |
| Section 6. Verified equality for the table entry at index 71 | [RayTable](../lean/RayTable.lean#L274) | `A372916Box.count71` |
| Section 6. Verified equality for the table entry at index 72 | [RayTable](../lean/RayTable.lean#L278) | `A372916Box.count72` |
| Section 6. Verified equality for the table entry at index 73 | [RayTable](../lean/RayTable.lean#L282) | `A372916Box.count73` |
| Section 6. Verified equality for the table entry at index 74 | [RayTable](../lean/RayTable.lean#L286) | `A372916Box.count74` |
| Section 6. Verified equality for the table entry at index 75 | [RayTable](../lean/RayTable.lean#L290) | `A372916Box.count75` |
| Section 6. Verified equality for the table entry at index 76 | [RayTable](../lean/RayTable.lean#L294) | `A372916Box.count76` |
| Section 6. Verified equality for the table entry at index 77 | [RayTable](../lean/RayTable.lean#L298) | `A372916Box.count77` |
| Section 6. Verified equality for the table entry at index 78 | [RayTable](../lean/RayTable.lean#L302) | `A372916Box.count78` |
| Section 6. Verified equality for the table entry at index 79 | [RayTable](../lean/RayTable.lean#L306) | `A372916Box.count79` |
| Section 6. Verified equality for the table entry at index 80 | [RayTable](../lean/RayTable.lean#L310) | `A372916Box.count80` |
| Section 6. Verified equality for the table entry at index 81 | [RayTable](../lean/RayTable.lean#L314) | `A372916Box.count81` |
| Section 6. Verified equality for the table entry at index 82 | [RayTable](../lean/RayTable.lean#L318) | `A372916Box.count82` |
| Section 6. Verified equality for the table entry at index 83 | [RayTable](../lean/RayTable.lean#L322) | `A372916Box.count83` |
| Section 6. Verified equality for the table entry at index 84 | [RayTable](../lean/RayTable.lean#L326) | `A372916Box.count84` |
| Section 6. Verified equality for the table entry at index 85 | [RayTable](../lean/RayTable.lean#L330) | `A372916Box.count85` |
| Section 6. Verified equality for the table entry at index 86 | [RayTable](../lean/RayTable.lean#L334) | `A372916Box.count86` |
| Section 6. Verified equality for the table entry at index 87 | [RayTable](../lean/RayTable.lean#L338) | `A372916Box.count87` |
| Section 6. Verified equality for the table entry at index 88 | [RayTable](../lean/RayTable.lean#L342) | `A372916Box.count88` |
| Section 6. Verified equality for the table entry at index 89 | [RayTable](../lean/RayTable.lean#L346) | `A372916Box.count89` |
| Section 6. Verified equality for the table entry at index 90 | [RayTable](../lean/RayTable.lean#L350) | `A372916Box.count90` |
| Section 6. Verified equality for the table entry at index 91 | [RayTable](../lean/RayTable.lean#L354) | `A372916Box.count91` |
| Section 6. Verified equality for the table entry at index 92 | [RayTable](../lean/RayTable.lean#L358) | `A372916Box.count92` |
| Section 6. Verified equality for the table entry at index 93 | [RayTable](../lean/RayTable.lean#L362) | `A372916Box.count93` |
| Section 6. Verified equality for the table entry at index 94 | [RayTable](../lean/RayTable.lean#L366) | `A372916Box.count94` |
| Section 6. Verified equality for the table entry at index 95 | [RayTable](../lean/RayTable.lean#L370) | `A372916Box.count95` |
| Section 6. Verified equality for the table entry at index 96 | [RayTable](../lean/RayTable.lean#L374) | `A372916Box.count96` |
| Section 6. Verified equality for the table entry at index 97 | [RayTable](../lean/RayTable.lean#L378) | `A372916Box.count97` |
| Section 6. Verified equality for the table entry at index 98 | [RayTable](../lean/RayTable.lean#L382) | `A372916Box.count98` |
| Section 6. Verified equality for the table entry at index 99 | [RayTable](../lean/RayTable.lean#L386) | `A372916Box.count99` |
| Section 6. Verified equality for the table entry at index 100 | [RayTable](../lean/RayTable.lean#L390) | `A372916Box.count100` |
| Section 6. Verified equality for the table entry at index 101 | [RayTable](../lean/RayTable.lean#L394) | `A372916Box.count101` |
| Section 6. Verified equality for the table entry at index 102 | [RayTable](../lean/RayTable.lean#L398) | `A372916Box.count102` |
| Section 6. Verified equality for the table entry at index 103 | [RayTable](../lean/RayTable.lean#L402) | `A372916Box.count103` |
| Section 6. Verified equality for the table entry at index 104 | [RayTable](../lean/RayTable.lean#L406) | `A372916Box.count104` |
| Section 6. Verified equality for the table entry at index 105 | [RayTable](../lean/RayTable.lean#L410) | `A372916Box.count105` |
| Section 6. Assemble the 106 individual counts | [RayTable](../lean/RayTable.lean#L414) | `A372916Box.initial_table` |
| Section 6. Extract the strict record indices from the verified table | [RayTable](../lean/RayTable.lean#L531) | `A372916Box.initial_records` |
| First reduction, step H1. Equality to the table at indices 6 through 105 | [RecordResults](../lean/RecordResults.lean#L16) | `LatticeTriangles.finite_table` |
| Section 8.4. Complete the fourth input of the second reduction | [RecordResults](../lean/RecordResults.lean#L21) | `LatticeTriangles.arithmetic` |
| Section 6. Equivalence of strict comparison on rays and on grid points | [RecordResults](../lean/RecordResults.lean#L23) | `LatticeTriangles.earlier_grid` |
| First reduction, step H2 under the three premises discharged in Sections 8.4 and 8.5 | [RecordResults](../lean/RecordResults.lean#L45) | `LatticeTriangles.comparison` |
| Theorem 1.1. Both divisibility clauses in catalogue form from the three premises proved in Sections 8.4 and 8.5 | [RecordResults](../lean/RecordResults.lean#L49) | `LatticeTriangles.conditional` |
| Proof of Theorem 1.1. Determinant of the triangles with a common base of length two | [Sequence](../lean/Sequence.lean#L31) | `LatticeTriangles.determinant` |
| Proof of Theorem 1.1. Sum of squared lengths in the explicit family | [Sequence](../lean/Sequence.lean#L35) | `LatticeTriangles.family_sum` |
| Section 8.6. Identify the number of earlier records with the count function on naturals | [Sequence](../lean/Sequence.lean#L76) | `LatticeTriangles.prior_eq_count` |
| Section 1. The coprimality predicate is equivalent to both divisibility exclusions | [Sequence](../lean/Sequence.lean#L86) | `LatticeTriangles.coprime_six` |
| Definition 3. Area bounds and monotonicity for the concrete function used in the proof | [NormFrames](../lean/NormFrames.lean#L116) | `LatticeTriangles.Squares.splitArea_admissible` |
| Section 8.4. The exact count of labels including the unique missing label | [MissingLabel](../lean/MissingLabel.lean#L105) | `LatticeTriangles.Marks.exact_label_count` |
| Proposition 4.2. Discrepancy uniform in the rotations of all summands | [WindowExpansion](../lean/WindowExpansion.lean#L65) | `LatticeTriangles.Inversion.expansion_error` |
| Section 8.4. Count the uncharged frames before identifying rotations | [FreeCount](../lean/FreeCount.lean#L54) | `LatticeTriangles.Marks.free_count` |
| Section 3.1. Uniqueness of the reduced representative up to a unit | [UniqueReduction](../lean/UniqueReduction.lean#L75) | `LatticeTriangles.Marks.unique_regular` |
| Section 3.1. Count classes by fibers of the reduction map | [RotationCount](../lean/RotationCount.lean#L118) | `LatticeTriangles.Marks.count_reduced` |
| Section 3.1. Inclusion-exclusion over Gaussian split factors | [FreeCorrection](../lean/FreeCorrection.lean#L71) | `LatticeTriangles.Marks.weighted_reduced` |
| Equation (3.1). Evaluate the uncharged orbit count | [FreeCorrection](../lean/FreeCorrection.lean#L91) | `LatticeTriangles.Marks.free_formula` |
| Section 8.4. Identify the correction with the split-free divisor sum | [FreeCorrection](../lean/FreeCorrection.lean#L101) | `LatticeTriangles.Marks.free_correction` |
| Section 3.2. Identify exactly the preimage of the rotated region | [WindowPreimage](../lean/WindowPreimage.lean#L53) | `LatticeTriangles.Marks.window_preimage` |
| Proposition 3.1. Exact marked count for the concrete rotations | [GridIdentity](../lean/GridIdentity.lean#L48) | `LatticeTriangles.Marks.marked_expansion` |
| Section 8.4. Realize the expansion at each grid index at least three | [GridIdentity](../lean/GridIdentity.lean#L55) | `LatticeTriangles.Marks.grid_identity` |
| Proposition 4.2. Uniform discrepancy for the actual marked count | [GridIdentity](../lean/GridIdentity.lean#L59) | `LatticeTriangles.Marks.marked_estimate` |
| Section 8.5. Three polygon counts including unit multiples | [DirectionCount](../lean/DirectionCount.lean#L65) | `LatticeTriangles.Marks.directed_card` |
| Section 8.5. Translate the interior after removing one row and one column | [PolygonStep](../lean/PolygonStep.lean#L99) | `LatticeTriangles.Sieve.total_step` |
| Section 8.5. Quadratic formula with a bounded periodic correction | [PolygonPeriod](../lean/PolygonPeriod.lean#L69) | `LatticeTriangles.Sieve.total_scaled` |
| Section 8.5. Möbius inversion of the content decomposition | [PolygonContents](../lean/PolygonContents.lean#L94) | `LatticeTriangles.Sieve.primitive_sum` |
| Section 8.5. Upper bound for marked labels and equality when the split part is exhausted | [DirectionEstimate](../lean/DirectionEstimate.lean#L56) | `LatticeTriangles.Marks.bound_by_polygon` |
| Section 8.5. Uniform error up to five million for each polygon | [PolygonError](../lean/PolygonError.lean#L59) | `LatticeTriangles.Sieve.polygon_error` |
| Section 8.5. Soundness of each packed count in a verified table | [TableSound](../lean/TableSound.lean#L61) | `LatticeTriangles.Sieve.slot_correct` |
| Section 8.5. Bounds using the table and the analytic enclosure respectively | [DirectionBounds](../lean/DirectionBounds.lean#L43) | `LatticeTriangles.Sieve.boundsJ` |
| Section 8.5. Control of the square sum by the divisor count and divisor sum | [SieveDivisors](../lean/SieveDivisors.lean#L85) | `LatticeTriangles.Sieve.square_bound` |
| Section 8.5. Reconstruct a divisor sum from a checked factorization | [FactorLists](../lean/FactorLists.lean#L85) | `LatticeTriangles.Sieve.certified_sum` |
| Section 8.5. Validate the earlier multiple and its lower bound | [SieveScores](../lean/SieveScores.lean#L73) | `LatticeTriangles.Sieve.earlier_sound` |
| Section 8.5. Exclude all remaining multiples at once | [SievePrune](../lean/SievePrune.lean#L101) | `LatticeTriangles.Sieve.prune_sound` |
| Section 8.5. A successful check bounds every eligible integer in a node | [SieveTree](../lean/SieveTree.lean#L52) | `LatticeTriangles.Sieve.tree_sound` |
| Section 8.5. Strict comparison on one interval | [SieveTree](../lean/SieveTree.lean#L97) | `LatticeTriangles.Sieve.row_sound` |
| Section 8.5. Join verified adjacent intervals | [SieveChain](../lean/SieveChain.lean#L40) | `LatticeTriangles.Sieve.chain_sound` |
| Section 8.5. Check the comparison at 189 using 180 | [ShortComparisons](../lean/ShortComparisons.lean#L56) | `LatticeTriangles.Sieve.at189` |
| Section 8.5. Check the comparison at 315 using 312 | [ShortComparisons](../lean/ShortComparisons.lean#L60) | `LatticeTriangles.Sieve.at315` |
| Section 8.5. Combine ten blocks into the full range of the division tree | [RecordTheorem](../lean/RecordTheorem.lean#L30) | `LatticeTriangles.Sieve.all_intervals` |
| Lemma 7.1. Bound the chord in the right half of the unit circle by twice the absolute imaginary part | [CornerSigns](../lean/CornerSigns.lean#L25) | `LatticeTriangles.Corner.chord` |
| Lemma 7.1. Bound the distance of a power from one by the sum of the individual steps | [CornerSigns](../lean/CornerSigns.lean#L33) | `LatticeTriangles.Corner.near_one` |
| Lemma 7.1. Small powers remain near one and retain the sign of the imaginary part | [CornerSigns](../lean/CornerSigns.lean#L43) | `LatticeTriangles.Corner.small_powers` |
| Lemma 7.1. Opposite signs and the separation of the crossed powers force one large imaginary part | [CornerSigns](../lean/CornerSigns.lean#L66) | `LatticeTriangles.Corner.separated` |
| Lemma 7.1. An edge inequality puts the patch strictly beyond a side | [CornerSigns](../lean/CornerSigns.lean#L81) | `LatticeTriangles.Corner.past_edge` |
| Lemma 7.1. Choose two positive lower bounds with the prescribed product, allowing an empty sign class | [CornerSigns](../lean/CornerSigns.lean#L94) | `LatticeTriangles.Corner.widths` |
| Lemma 7.1. Compute the Lebesgue measure of the corner rectangle | [CornerPatch](../lean/CornerPatch.lean#L23) | `LatticeTriangles.Corner.patch_volume` |
| Lemma 7.1. Either sign forces a rotated coordinate outside the closed square | [CornerPatch](../lean/CornerPatch.lean#L31) | `LatticeTriangles.Corner.outside` |
| Lemma 7.1. Express a rotated square union by the corresponding transformed box tests | [CornerPatch](../lean/CornerPatch.lean#L50) | `LatticeTriangles.Corner.turned_iff` |
| Lemma 7.1. The newly introduced orientation contains the whole patch | [CornerPatch](../lean/CornerPatch.lean#L63) | `LatticeTriangles.Corner.contain_patch` |
| Lemma 7.1. Every old orientation misses the entire patch | [CornerPatch](../lean/CornerPatch.lean#L72) | `LatticeTriangles.Corner.disjoint_patch` |
| Lemma 7.1. A change of frame preserves the area of the union | [CornerPatch](../lean/CornerPatch.lean#L84) | `LatticeTriangles.Corner.turned_volume` |
| Lemma 7.1. Convert disjointness and containment into a normalized area increment | [CornerPatch](../lean/CornerPatch.lean#L91) | `LatticeTriangles.Corner.area_gain` |
| Lemma 7.1. The absolute value of a Gaussian integer is the square root of its norm | [CornerGain](../lean/CornerGain.lean#L24) | `LatticeTriangles.Corner.abs_gaussian` |
| Lemma 7.1. Distinct Gaussian integers have distance at least one | [CornerGain](../lean/CornerGain.lean#L28) | `LatticeTriangles.Corner.gap` |
| Lemma 7.1. Express the phase of a nonzero Gaussian integer in complex coordinates | [CornerGain](../lean/CornerGain.lean#L33) | `LatticeTriangles.Corner.phase_eq` |
| Lemma 7.1. Cancel equal norms in the quotient of two phases | [CornerGain](../lean/CornerGain.lean#L39) | `LatticeTriangles.Corner.phase_quotient` |
| Lemma 7.1. Factor a Gaussian integer of split prime power norm into conjugate prime factors and a unit | [CornerGain](../lean/CornerGain.lean#L45) | `LatticeTriangles.Corner.shell_factorization` |
| Lemma 7.1. The ratio of conjugate primes has absolute value one | [CornerGain](../lean/CornerGain.lean#L69) | `LatticeTriangles.Corner.rho_norm` |
| Lemma 7.1. Every chosen representative lies on the unit circle | [CornerGain](../lean/CornerGain.lean#L73) | `LatticeTriangles.Corner.rep_norm` |
| Lemma 7.1. Separate each nontrivial power from the identity using the norm denominator | [CornerGain](../lean/CornerGain.lean#L78) | `LatticeTriangles.Corner.orbit_gap` |
| Lemma 7.1. Bound the absolute imaginary part of every old representative below | [CornerGain](../lean/CornerGain.lean#L94) | `LatticeTriangles.Corner.sine_gap` |
| Lemma 7.1. Use Gaussian integrality to separate distinct crossed powers | [CornerGain](../lean/CornerGain.lean#L107) | `LatticeTriangles.Corner.cross_gap` |
| Lemma 7.1. Apply the two-sign bound to the normalized powers | [CornerGain](../lean/CornerGain.lean#L116) | `LatticeTriangles.Corner.signed_gap` |
| Lemma 7.1. Choose a unit rotation into the sector about the positive real axis | [CornerGain](../lean/CornerGain.lean#L124) | `LatticeTriangles.Corner.sector` |
| Lemma 7.1. Identify each old phase after the change of frame | [CornerGain](../lean/CornerGain.lean#L138) | `LatticeTriangles.Corner.old_phase` |
| Lemma 7.1. Choose representatives preserving the old square membership tests | [CornerGain](../lean/CornerGain.lean#L158) | `LatticeTriangles.Corner.old_rep` |
| Lemma 7.1. Obtain the normalized gain when the exponent increases from k to k + 1 | [CornerGain](../lean/CornerGain.lean#L171) | `LatticeTriangles.Corner.gain_succ` |
| Theorem 7.2. Bound the finite power sum by the integral test | [GrowingTotient](../lean/GrowingTotient.lean#L29) | `LatticeTriangles.Growing.series_bound` |
| Theorem 7.2. Expand a finite product over the prime divisors into distinct squarefree terms | [GrowingTotient](../lean/GrowingTotient.lean#L45) | `LatticeTriangles.Growing.euler_bound` |
| Theorem 7.2. Control a local factor at primes at most Y | [GrowingTotient](../lean/GrowingTotient.lean#L65) | `LatticeTriangles.Growing.small_factor` |
| Theorem 7.2. Combine the estimates for primes below and above Y | [GrowingTotient](../lean/GrowingTotient.lean#L85) | `LatticeTriangles.Growing.local_factor` |
| Theorem 7.2. Write t/φ(t) as a product over its prime divisors | [GrowingTotient](../lean/GrowingTotient.lean#L103) | `LatticeTriangles.Growing.totient_ratio` |
| Theorem 7.2. Raise the cutoff condition to give B√B L⁶ ≤ Y | [GrowingGain](../lean/GrowingGain.lean#L25) | `LatticeTriangles.Growing.cutoff_budget` |
| Theorem 7.2. Deduce B ≤ Y/(5L) from the cutoff | [GrowingGain](../lean/GrowingGain.lean#L35) | `LatticeTriangles.Growing.small_budget` |
| Theorem 7.2. Bound the exponent of a prime power below the cutoff by 2L | [GrowingGain](../lean/GrowingGain.lean#L45) | `LatticeTriangles.Growing.exponent_bound` |
| Theorem 7.2. Fit the required gain inside the normalized area estimate | [GrowingGain](../lean/GrowingGain.lean#L58) | `LatticeTriangles.Growing.split_budget` |
| Theorem 7.2. Keep only the summand indexed by one in the nonnegative area increment | [GrowingGain](../lean/GrowingGain.lean#L70) | `LatticeTriangles.Growing.first_summand` |
| Theorem 7.2. Pass from a single area contribution to the relative gain in the weighted average | [GrowingGain](../lean/GrowingGain.lean#L91) | `LatticeTriangles.Growing.average_gain` |
| Theorem 7.2. Deduce the weight gain for a split prime | [GrowingGain](../lean/GrowingGain.lean#L111) | `LatticeTriangles.Growing.split_gain` |
| Theorem 7.2. Control the extra power of two when passing from b to twice b | [GrowingGain](../lean/GrowingGain.lean#L133) | `LatticeTriangles.Growing.doubled_exponent` |
| Theorem 7.2. Check the numerical inequality for a nonsplit prime | [GrowingGain](../lean/GrowingGain.lean#L148) | `LatticeTriangles.Growing.nonsplit_budget` |
| Theorem 7.2. Compute the successive ratio of reciprocal divisor sums | [GrowingGain](../lean/GrowingGain.lean#L169) | `LatticeTriangles.Growing.reciprocal_step` |
| Theorem 7.2. Control weight ratios by divisor sums at a chosen divisor of the base | [GrowingRemoval](../lean/GrowingRemoval.lean#L22) | `LatticeTriangles.Growing.weight_ratio` |
| Theorem 7.2. Bound the change of the divisor sum when a sufficiently large power is removed | [GrowingRemoval](../lean/GrowingRemoval.lean#L35) | `LatticeTriangles.Growing.prime_mass_loss` |
| Theorem 7.2. Transfer the estimate for removing a prime power to the weight | [GrowingRemoval](../lean/GrowingRemoval.lean#L48) | `LatticeTriangles.Growing.power_loss` |
| Theorem 7.2. Bound the cost of removing one prime at least R | [GrowingRemoval](../lean/GrowingRemoval.lean#L63) | `LatticeTriangles.Growing.single_loss` |
| Theorem 7.2. Remove two distinct primes larger than R | [GrowingRemoval](../lean/GrowingRemoval.lean#L72) | `LatticeTriangles.Growing.pair_removal` |
| Theorem 7.2. Remove the upper half of the exponent of a large prime power | [GrowingRemoval](../lean/GrowingRemoval.lean#L99) | `LatticeTriangles.Growing.power_removal` |
| Theorem 7.2. At most one large prime implies at most R + 1 distinct primes | [GrowingRemoval](../lean/GrowingRemoval.lean#L131) | `LatticeTriangles.Growing.few_large` |
| Theorem 7.2. Few distinct primes force an exact prime power above R⁴ | [GrowingRemoval](../lean/GrowingRemoval.lean#L145) | `LatticeTriangles.Growing.large_power` |
| Theorem 7.2. Select a removable divisor coprime to the missing prime | [GrowingRemoval](../lean/GrowingRemoval.lean#L159) | `LatticeTriangles.Growing.find_removal` |
| Theorem 7.2. Rounding the removed factor down to a multiple of p costs little and gives strict decrease | [GrowingRemoval](../lean/GrowingRemoval.lean#L172) | `LatticeTriangles.Growing.round_down` |
| Theorem 7.2. Verify the logarithmic inequality needed to find a large prime power | [GrowingRemoval](../lean/GrowingRemoval.lean#L188) | `LatticeTriangles.Growing.record_room` |
| Theorem 7.2. Control the error throughout the smaller grids at the larger scale | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L27) | `LatticeTriangles.Growing.error_envelope` |
| Theorem 7.2. Absorb the error into the permitted fraction of the main scale | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L49) | `LatticeTriangles.Growing.error_budget` |
| Theorem 7.2. Apply the uniform error estimate at both comparable indices | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L69) | `LatticeTriangles.Growing.uniform_error` |
| Theorem 7.2. Bound the product of three losses and the weight gain | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L78) | `LatticeTriangles.Growing.net_factor` |
| Theorem 7.2. The net gain exceeds two error bounds | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L85) | `LatticeTriangles.Growing.main_comparison` |
| Theorem 7.2. The explicit threshold ensures R ≥ 20 | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L122) | `LatticeTriangles.Growing.log_room` |
| Theorem 7.2. The logarithm of the index tends to infinity | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L133) | `LatticeTriangles.Growing.log_index` |
| Theorem 7.2. The cutoff dominates every fixed logarithmic power of exponent less than 2/3 | [GrowingDivisibility](../lean/GrowingDivisibility.lean#L164) | `LatticeTriangles.Growing.cutoff_dominates` |
| Corollary 7.3. Compare the cutoffs uniformly for √N ≤ m ≤ N | [GrowingDensity](../lean/GrowingDensity.lean#L30) | `LatticeTriangles.Growing.compare_cutoffs` |
| Corollary 7.3. Count the lower segment and the multiples in the upper segment including both endpoints | [GrowingDensity](../lean/GrowingDensity.lean#L67) | `LatticeTriangles.Growing.count_by_multiples` |
| Corollary 7.3. Give an exponential lower bound for the common divisor using the Chebyshev function | [GrowingDensity](../lean/GrowingDensity.lean#L90) | `LatticeTriangles.Growing.lcm_size` |
| Corollary 7.3. Compare X(N) with log N | [GrowingDensity](../lean/GrowingDensity.lean#L106) | `LatticeTriangles.Growing.X_le` |
| Corollary 7.3. Absorb the square root term into the final exponential bound | [GrowingDensity](../lean/GrowingDensity.lean#L113) | `LatticeTriangles.Growing.sqrt_error` |
| Section 8.3. The horizontal step after division by the gcd is positive | [RayWalk](../lean/RayWalk.lean#L119) | `LatticeTriangles.Enumeration.positive_step` |
| Section 8.3. Membership in the accumulated hash set is membership in some band | [RayRows](../lean/RayRows.lean#L36) | `LatticeTriangles.Enumeration.fold_mem` |
| Section 8.3. Compute the two marked labels at index one by kernel reduction | [RayRows](../lean/RayRows.lean#L119) | `LatticeTriangles.Enumeration.marked_one` |
| Section 8.3. Compute the eight marked labels at index two by kernel reduction | [RayRows](../lean/RayRows.lean#L122) | `LatticeTriangles.Enumeration.marked_two` |
| Section 8.3. The adjusted count equals the marked label count even for the two initial rows | [RayRows](../lean/RayRows.lean#L142) | `LatticeTriangles.Enumeration.adjusted_all` |
| Section 8.3. Identify the six fields with their geometric cardinalities for every positive index | [RayRows](../lean/RayRows.lean#L153) | `LatticeTriangles.Enumeration.row_labels` |
| Section 8.3. Identify the marked field with the expansion over the actual Gaussian directions | [RayRows](../lean/RayRows.lean#L161) | `LatticeTriangles.Enumeration.row_expansion` |

## Implementation checks and illustration

| Paper location | Scope |
| --- | --- |
| Section 6, two-polygon computation | The external implementation and the four direct counts are cross-checks. Proposition 6.2 is proved using the three-polygon argument in Section 8.5. |
| Figure 1 | The illustration is drawn in TikZ. Lemma 7.1 proves the general area bound in Lean without reading the diagram. |
| Sections 8.2 and 8.3, external executions | The algorithm and six-field identity are proved in Lean. Agreement of all 666 rows, signature sets through 666 and unreduced grids through 8 is tested separately. The standalone Python and C code, compiler and text I/O are outside the formal proof. |

[Proof guide](lean-bridge.md) · [Verification record](../verification/README.md) · [Reproduction guide](reproducibility.md)
