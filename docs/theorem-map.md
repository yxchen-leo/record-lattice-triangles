# Theorem map

[Manuscript](../output/pdf/RecordLatticeTriangles.pdf) · [Lean project](../lean/README.md) · [Machine-readable map](../formalization.yaml)

Lean proves that the record sequence is infinite, determines its first 32 terms and proves the equivalence between the two OEIS assertions and the catalogue formulation. It proves that the strict comparison in Theorem 1.2 implies both conjectures, and derives the strict comparison under three explicit hypotheses. The integer replacement, several geometric estimates and the equivalence between determinant rays and grid counts hold without these hypotheses.

Theorem 1.2 and the divisibility clauses of Theorem 1.1 remain conditional in Lean. The three missing proofs concern a geometric bound, the finite sieve using the extra polygon at 13, and a uniform approximation with a weight comparison. The paper uses one fewer polygon and four direct comparisons. Theorem 7.2 and Corollary 7.3 are on paper. The C and Python checks are external to Lean.

## Independently stated results

[Challenge.lean](../lean/Challenge.lean) imports Mathlib only. [Solution.lean](../lean/Solution.lean) gives the proofs in a separate environment. The [configuration](../lean/comparator.json) compares the types and referenced definitions of these 31 results.

| Statement or proof step | Lean module | Declaration |
| --- | --- | --- |
| Lemma 2.1. Integer coordinate spans under the determinant and longest edge bounds | [Solution](../lean/Solution.lean) | `RecordTriangleClaim.box` |
| Lemma 2.2. Restrict the first basis coefficient and its partner when t is at least twice the inner product | [Solution](../lean/Solution.lean) | `RecordTriangleClaim.gram` |
| Proposition 6.2 and Theorem 1.1. Exact ray counts for all 106 indices from 0 through 105 | [Solution](../lean/Solution.lean) | `RecordTriangleClaim.initialTable` |
| Theorem 1.1. Exact list of strict records for the ray counts through 105 | [Solution](../lean/Solution.lean) | `RecordTriangleClaim.initialRecords` |
| Lemma 5.1 and Section 8.2. The arithmetic witness for all n at least 5,000,000 with six not dividing n | [Solution](../lean/Solution.lean) | `RecordTriangleClaim.divisorReplacement` |
| Theorem 1.1. Catalogue form assuming the three hypotheses of Section 8.2 | [Solution](../lean/Solution.lean) | `RecordTriangleClaim.conditionalRecords` |
| Lemma 2.2. The projection on a longest edge lies strictly between its endpoints | [DirectionGram](../lean/DirectionGram.lean) | `LatticeTriangles.projection_interval` |
| Lemma 2.3. The possible shortest squared lengths are 1, 2 and 4 when the reduced partner is too long | [DirectionGram](../lean/DirectionGram.lean) | `LatticeTriangles.thin_lengths` |
| Proof of Theorem 1.1. At least n ordinary congruence classes for every n at least two | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.count_lower` |
| Theorem 1.1. Infinitely many strict records for the grid counts | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.records_infinite` |
| Section 1. The enumeration of the strict records is strictly increasing | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.nth_strictMono` |
| Section 1. Every term of the enumeration is a strict record | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.nth_record` |
| Sections 1 and 8.2. Exactly j earlier records precede the term of zero-based rank j | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.nth_rank` |
| Sections 1 and 8.2. The term at the number of previous records recovers the record | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.nth_inverse` |
| Theorem 1.1. Equivalence of the sequence formulation and the catalogue predicate, counting zero first | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.indexed_iff` |
| Proposition 6.2. Equality of grid and determinant-ray counts for every n including zero | [GridToRay](../lean/GridToRay.lean) | `OMA.R_oeis_a372916_R1.grid_eq_ray` |
| Theorem 1.1. Exact record list through 105 for the original grid formulation | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.grid_records` |
| Theorem 1.1. Read the prior record count for any index through 106 from the finite list | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.grid_rank` |
| Theorem 1.1. The fifth record is 5 | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.fifth` |
| Section 1 and proof of Theorem 1.1. The thirty-second record is 105 | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.thirty_second` |
| Proof of Theorem 1.1. A record is in position at least 33 exactly when its index is at least 106 | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.past_prefix` |
| Theorem 1.1. After checking the initial list, both conjectures are equivalent to divisibility of all records from index 106 | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.tail_iff` |
| Reduction of Theorem 1.1 to the weak comparison of the first Left to Solve reduction | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.from_comparison` |
| Lemma 5.1. Convert the divisor inequality and the weight comparison into the main term factor 53/50 | [RangeBridge](../lean/RangeBridge.lean) | `OMA.R_oeis_a372916_R1_H2_R1.scale_gain` |
| Section 8.2. Two errors bounded by one fortieth still allow strict comparison under the stated main term gain | [RangeBridge](../lean/RangeBridge.lean) | `OMA.R_oeis_a372916_R1_H2_R1.compare_counts` |
| Proposition 6.2, alternative proof in Section 8.2. Strict comparison given the geometric bound and the three-polygon sieve | [RangeBridge](../lean/RangeBridge.lean) | `OMA.R_oeis_a372916_R1_H2_R1.finite_strict` |
| Theorem 1.2 implies the weak comparison in the first reduction, including the change from grid counts to rays | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.strict_transfer` |
| Theorem 1.2 implies both record assertions in the catalogue form | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.original_of_strict` |
| Theorem 1.2 implies the two assertions about the sequence indexed as in OEIS | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.indexed_of_strict` |
| Theorem 1.2 with the three hypotheses of Section 8.2. The earlier multiple is positive and its grid count is strictly larger | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.strict_conditional` |
| Theorem 1.1 in the sequence formulation, assuming the three hypotheses of Section 8.2 | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.conditional_indexed` |

## Further declarations

The [audit](../lean/audit.json) also checks the axioms and replays the dependencies of the following 165 results. They have no separate specification in the comparison file.

| Statement or proof step | Lean module | Declaration |
| --- | --- | --- |
| Proof of Theorem 1.1. Identify a record by membership in the initial list and its rank | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.grid_nth` |
| First reduction in its original two-input form, using the locally proved finite table | [AssembleRecords](../lean/AssembleRecords.lean) | `OMA.R_oeis_a372916_R1.assemble_records` |
| Lemma 2.2. Short-vector coefficients when t is at least twice the inner product | [DirectionGram](../lean/DirectionGram.lean) | `LatticeTriangles.short_coefficients` |
| Lemma 5.1. A prime factor at least 37 supplies a replacement | [DivLarge](../lean/DivLarge.lean) | `LatticeDivisors.prime_step` |
| Lemma 5.1. Combine the prime and finite tree cases | [DivResult](../lean/DivResult.lean) | `LatticeDivisors.replacement` |
| Section 5. Recursive value of a finite geometric series | [DivSigma](../lean/DivSigma.lean) | `LatticeDivisors.geometric_eq` |
| Section 5. Evaluation of the divisor sum from a verified factorization | [DivSigma](../lean/DivSigma.lean) | `LatticeDivisors.sigma_value` |
| Section 5. Check the divisor sum of twice a positive integer from factorization data | [DivSigma](../lean/DivSigma.lean) | `LatticeDivisors.S_value` |
| Section 5. Multiplication by a prime larger than twice the base | [DivSigma](../lean/DivSigma.lean) | `LatticeDivisors.S_prime_mul` |
| Section 5. A successful integer test covers the corresponding multiples | [DivTree](../lean/DivTree.lean) | `LatticeDivisors.pass` |
| Section 5. A terminal branch below the threshold cannot be an uncovered input | [DivTree](../lean/DivTree.lean) | `LatticeDivisors.terminal` |
| Section 5. Combining the two branches of a divisibility test | [DivTree](../lean/DivTree.lean) | `LatticeDivisors.branch` |
| Section 5. Soundness of the recursive test for a replacement tree | [DivTree](../lean/DivTree.lean) | `LatticeDivisors.sound` |
| Section 5. Admissible factors smaller than 37 in the three cases | [DivTree](../lean/DivTree.lean) | `LatticeDivisors.available_smooth` |
| Section 5. Checked tree for j equal to 2 | [DivTree2](../lean/DivTree2.lean) | `LatticeDivisors.cover2` |
| Section 5. Checked tree for j equal to 3 | [DivTree3](../lean/DivTree3.lean) | `LatticeDivisors.cover3` |
| Section 5. Checked tree for j equal to 6 | [DivTree6](../lean/DivTree6.lean) | `LatticeDivisors.cover6` |
| Lemma 2.1. Coordinate form of containment in a translate of the prescribed box | [LongEdge](../lean/LongEdge.lean) | `LatticeTriangles.box_of_longest` |
| Proposition 5.2. Strict comparison for the large range from the weight estimate and the arithmetic witness | [RangeBridge](../lean/RangeBridge.lean) | `OMA.R_oeis_a372916_R1_H2_R1.asymptotic_strict` |
| Theorem 1.2. Join the finite and large ranges with four premises | [RangeBridge](../lean/RangeBridge.lean) | `OMA.R_oeis_a372916_R1_H2_R1.strict` |
| Theorem 1.2. Discard strictness and write the earlier multiple in the form six times an integer | [RangeBridge](../lean/RangeBridge.lean) | `OMA.R_oeis_a372916_R1_H2_R1.weaken` |
| Section 8.2. The second reduction to four premises in its original weak form | [RangeBridge](../lean/RangeBridge.lean) | `OMA.R_oeis_a372916_R1_H2_R1.main` |
| Proposition 6.2, determinant enumeration. Tree size equals the cardinality of its keys | [RayCount](../lean/RayCount.lean) | `A372916Box.mass_eq` |
| Proposition 6.2, determinant enumeration. Correctness of insertion in an ordered tree | [RayCount](../lean/RayCount.lean) | `A372916Box.push_ok` |
| Proposition 6.2, determinant enumeration. Monotonicity of the encoding in the sum of its arguments | [RayCount](../lean/RayCount.lean) | `A372916Box.cp_lt` |
| Proposition 6.2, determinant enumeration. Injectivity of the ordered pair encoding | [RayCount](../lean/RayCount.lean) | `A372916Box.cp_inj` |
| Proposition 6.2, determinant enumeration. Injectivity of the change of keys | [RayCount](../lean/RayCount.lean) | `A372916Box.scramble_inj` |
| Proposition 6.2, determinant enumeration. Equivalence between equal codes and three equal elementary symmetric polynomials | [RayCount](../lean/RayCount.lean) | `A372916Box.tag_eq` |
| Proposition 6.2, determinant enumeration. Swapping the first two lengths | [RayCount](../lean/RayCount.lean) | `A372916Box.tag_swap` |
| Proposition 6.2, determinant enumeration. Swapping the last two lengths | [RayCount](../lean/RayCount.lean) | `A372916Box.tag_last` |
| Proposition 6.2, determinant enumeration. Equal codes and a fixed leading length imply a permutation | [RayCount](../lean/RayCount.lean) | `A372916Box.tag_tail` |
| Proposition 6.2, determinant enumeration. Equality of the codes recovers a permutation | [RayCount](../lean/RayCount.lean) | `A372916Box.tag_perm` |
| Proposition 6.2, determinant enumeration. Code of a sorted triple | [RayCount](../lean/RayCount.lean) | `A372916Box.label_triple` |
| Proposition 6.2, determinant enumeration. Equality of the sorted triples with equal codes | [RayCount](../lean/RayCount.lean) | `A372916Box.triple_eq` |
| Proposition 6.2, determinant enumeration. Characterization of the integer points on one line | [RayCount](../lean/RayCount.lean) | `A372916Box.line_iff` |
| Proposition 6.2, determinant enumeration. Existence of a ray parameter under the determinant condition | [RayCount](../lean/RayCount.lean) | `A372916Box.ray_iff` |
| Proposition 6.2, determinant enumeration. Membership in the raw list of signatures | [RayCount](../lean/RayCount.lean) | `A372916Box.mem_raw` |
| Proposition 6.2, determinant enumeration. Preservation of a signature when changing the vertex | [RayCount](../lean/RayCount.lean) | `A372916Box.pivot_sig` |
| Proposition 6.2, determinant enumeration. From a determinant solution with width at least height to the encoded set | [RayCount](../lean/RayCount.lean) | `A372916Box.forward` |
| Proposition 6.2, determinant enumeration. A choice of orientation for the encoded count | [RayCount](../lean/RayCount.lean) | `A372916Box.orient` |
| Proposition 6.2, determinant enumeration. Set of codes in the enumeration | [RayCount](../lean/RayCount.lean) | `A372916Box.image_raw` |
| Proposition 6.2, determinant enumeration. Injectivity on the enumerated signatures | [RayCount](../lean/RayCount.lean) | `A372916Box.label_inj` |
| Proposition 6.2, determinant enumeration. Change to an equivalent predicate | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_congr` |
| Proposition 6.2, determinant enumeration. Specification of a bounded loop | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_loop` |
| Proposition 6.2, determinant enumeration. Specification of a conditional update | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_test` |
| Proposition 6.2, determinant enumeration. Recording one signature | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_record` |
| Proposition 6.2, determinant enumeration. Visiting one point of a ray | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_visit` |
| Proposition 6.2, determinant enumeration. Equality between two codes when the third vertex has smaller first coordinate | [RayCount](../lean/RayCount.lean) | `A372916Box.rtag_eq` |
| Proposition 6.2, determinant enumeration. Loop bounds for the block before simplifying the determinant test | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_block0` |
| Proposition 6.2, determinant enumeration. Block for a fixed pair of coordinates | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_block` |
| Proposition 6.2, determinant enumeration. Row for a fixed first coordinate | [RayCount](../lean/RayCount.lean) | `A372916Box.spec_row` |
| Proposition 6.2, determinant enumeration. Correctness of the whole tree construction | [RayCount](../lean/RayCount.lean) | `A372916Box.tree_semantics` |
| Proposition 6.2, determinant enumeration. Exact ray count via the ordered tree for every positive input | [RayCount](../lean/RayCount.lean) | `A372916Box.all_sizes` |
| Section 6. Determinant counts before index six | [RayTable](../lean/RayTable.lean) | `A372916Box.countSmall` |
| Section 6. Verified equality for the table entry at index 6 | [RayTable](../lean/RayTable.lean) | `A372916Box.count6` |
| Section 6. Verified equality for the table entry at index 7 | [RayTable](../lean/RayTable.lean) | `A372916Box.count7` |
| Section 6. Verified equality for the table entry at index 8 | [RayTable](../lean/RayTable.lean) | `A372916Box.count8` |
| Section 6. Verified equality for the table entry at index 9 | [RayTable](../lean/RayTable.lean) | `A372916Box.count9` |
| Section 6. Verified equality for the table entry at index 10 | [RayTable](../lean/RayTable.lean) | `A372916Box.count10` |
| Section 6. Verified equality for the table entry at index 11 | [RayTable](../lean/RayTable.lean) | `A372916Box.count11` |
| Section 6. Verified equality for the table entry at index 12 | [RayTable](../lean/RayTable.lean) | `A372916Box.count12` |
| Section 6. Verified equality for the table entry at index 13 | [RayTable](../lean/RayTable.lean) | `A372916Box.count13` |
| Section 6. Verified equality for the table entry at index 14 | [RayTable](../lean/RayTable.lean) | `A372916Box.count14` |
| Section 6. Verified equality for the table entry at index 15 | [RayTable](../lean/RayTable.lean) | `A372916Box.count15` |
| Section 6. Verified equality for the table entry at index 16 | [RayTable](../lean/RayTable.lean) | `A372916Box.count16` |
| Section 6. Verified equality for the table entry at index 17 | [RayTable](../lean/RayTable.lean) | `A372916Box.count17` |
| Section 6. Verified equality for the table entry at index 18 | [RayTable](../lean/RayTable.lean) | `A372916Box.count18` |
| Section 6. Verified equality for the table entry at index 19 | [RayTable](../lean/RayTable.lean) | `A372916Box.count19` |
| Section 6. Verified equality for the table entry at index 20 | [RayTable](../lean/RayTable.lean) | `A372916Box.count20` |
| Section 6. Verified equality for the table entry at index 21 | [RayTable](../lean/RayTable.lean) | `A372916Box.count21` |
| Section 6. Verified equality for the table entry at index 22 | [RayTable](../lean/RayTable.lean) | `A372916Box.count22` |
| Section 6. Verified equality for the table entry at index 23 | [RayTable](../lean/RayTable.lean) | `A372916Box.count23` |
| Section 6. Verified equality for the table entry at index 24 | [RayTable](../lean/RayTable.lean) | `A372916Box.count24` |
| Section 6. Verified equality for the table entry at index 25 | [RayTable](../lean/RayTable.lean) | `A372916Box.count25` |
| Section 6. Verified equality for the table entry at index 26 | [RayTable](../lean/RayTable.lean) | `A372916Box.count26` |
| Section 6. Verified equality for the table entry at index 27 | [RayTable](../lean/RayTable.lean) | `A372916Box.count27` |
| Section 6. Verified equality for the table entry at index 28 | [RayTable](../lean/RayTable.lean) | `A372916Box.count28` |
| Section 6. Verified equality for the table entry at index 29 | [RayTable](../lean/RayTable.lean) | `A372916Box.count29` |
| Section 6. Verified equality for the table entry at index 30 | [RayTable](../lean/RayTable.lean) | `A372916Box.count30` |
| Section 6. Verified equality for the table entry at index 31 | [RayTable](../lean/RayTable.lean) | `A372916Box.count31` |
| Section 6. Verified equality for the table entry at index 32 | [RayTable](../lean/RayTable.lean) | `A372916Box.count32` |
| Section 6. Verified equality for the table entry at index 33 | [RayTable](../lean/RayTable.lean) | `A372916Box.count33` |
| Section 6. Verified equality for the table entry at index 34 | [RayTable](../lean/RayTable.lean) | `A372916Box.count34` |
| Section 6. Verified equality for the table entry at index 35 | [RayTable](../lean/RayTable.lean) | `A372916Box.count35` |
| Section 6. Verified equality for the table entry at index 36 | [RayTable](../lean/RayTable.lean) | `A372916Box.count36` |
| Section 6. Verified equality for the table entry at index 37 | [RayTable](../lean/RayTable.lean) | `A372916Box.count37` |
| Section 6. Verified equality for the table entry at index 38 | [RayTable](../lean/RayTable.lean) | `A372916Box.count38` |
| Section 6. Verified equality for the table entry at index 39 | [RayTable](../lean/RayTable.lean) | `A372916Box.count39` |
| Section 6. Verified equality for the table entry at index 40 | [RayTable](../lean/RayTable.lean) | `A372916Box.count40` |
| Section 6. Verified equality for the table entry at index 41 | [RayTable](../lean/RayTable.lean) | `A372916Box.count41` |
| Section 6. Verified equality for the table entry at index 42 | [RayTable](../lean/RayTable.lean) | `A372916Box.count42` |
| Section 6. Verified equality for the table entry at index 43 | [RayTable](../lean/RayTable.lean) | `A372916Box.count43` |
| Section 6. Verified equality for the table entry at index 44 | [RayTable](../lean/RayTable.lean) | `A372916Box.count44` |
| Section 6. Verified equality for the table entry at index 45 | [RayTable](../lean/RayTable.lean) | `A372916Box.count45` |
| Section 6. Verified equality for the table entry at index 46 | [RayTable](../lean/RayTable.lean) | `A372916Box.count46` |
| Section 6. Verified equality for the table entry at index 47 | [RayTable](../lean/RayTable.lean) | `A372916Box.count47` |
| Section 6. Verified equality for the table entry at index 48 | [RayTable](../lean/RayTable.lean) | `A372916Box.count48` |
| Section 6. Verified equality for the table entry at index 49 | [RayTable](../lean/RayTable.lean) | `A372916Box.count49` |
| Section 6. Verified equality for the table entry at index 50 | [RayTable](../lean/RayTable.lean) | `A372916Box.count50` |
| Section 6. Verified equality for the table entry at index 51 | [RayTable](../lean/RayTable.lean) | `A372916Box.count51` |
| Section 6. Verified equality for the table entry at index 52 | [RayTable](../lean/RayTable.lean) | `A372916Box.count52` |
| Section 6. Verified equality for the table entry at index 53 | [RayTable](../lean/RayTable.lean) | `A372916Box.count53` |
| Section 6. Verified equality for the table entry at index 54 | [RayTable](../lean/RayTable.lean) | `A372916Box.count54` |
| Section 6. Verified equality for the table entry at index 55 | [RayTable](../lean/RayTable.lean) | `A372916Box.count55` |
| Section 6. Verified equality for the table entry at index 56 | [RayTable](../lean/RayTable.lean) | `A372916Box.count56` |
| Section 6. Verified equality for the table entry at index 57 | [RayTable](../lean/RayTable.lean) | `A372916Box.count57` |
| Section 6. Verified equality for the table entry at index 58 | [RayTable](../lean/RayTable.lean) | `A372916Box.count58` |
| Section 6. Verified equality for the table entry at index 59 | [RayTable](../lean/RayTable.lean) | `A372916Box.count59` |
| Section 6. Verified equality for the table entry at index 60 | [RayTable](../lean/RayTable.lean) | `A372916Box.count60` |
| Section 6. Verified equality for the table entry at index 61 | [RayTable](../lean/RayTable.lean) | `A372916Box.count61` |
| Section 6. Verified equality for the table entry at index 62 | [RayTable](../lean/RayTable.lean) | `A372916Box.count62` |
| Section 6. Verified equality for the table entry at index 63 | [RayTable](../lean/RayTable.lean) | `A372916Box.count63` |
| Section 6. Verified equality for the table entry at index 64 | [RayTable](../lean/RayTable.lean) | `A372916Box.count64` |
| Section 6. Verified equality for the table entry at index 65 | [RayTable](../lean/RayTable.lean) | `A372916Box.count65` |
| Section 6. Verified equality for the table entry at index 66 | [RayTable](../lean/RayTable.lean) | `A372916Box.count66` |
| Section 6. Verified equality for the table entry at index 67 | [RayTable](../lean/RayTable.lean) | `A372916Box.count67` |
| Section 6. Verified equality for the table entry at index 68 | [RayTable](../lean/RayTable.lean) | `A372916Box.count68` |
| Section 6. Verified equality for the table entry at index 69 | [RayTable](../lean/RayTable.lean) | `A372916Box.count69` |
| Section 6. Verified equality for the table entry at index 70 | [RayTable](../lean/RayTable.lean) | `A372916Box.count70` |
| Section 6. Verified equality for the table entry at index 71 | [RayTable](../lean/RayTable.lean) | `A372916Box.count71` |
| Section 6. Verified equality for the table entry at index 72 | [RayTable](../lean/RayTable.lean) | `A372916Box.count72` |
| Section 6. Verified equality for the table entry at index 73 | [RayTable](../lean/RayTable.lean) | `A372916Box.count73` |
| Section 6. Verified equality for the table entry at index 74 | [RayTable](../lean/RayTable.lean) | `A372916Box.count74` |
| Section 6. Verified equality for the table entry at index 75 | [RayTable](../lean/RayTable.lean) | `A372916Box.count75` |
| Section 6. Verified equality for the table entry at index 76 | [RayTable](../lean/RayTable.lean) | `A372916Box.count76` |
| Section 6. Verified equality for the table entry at index 77 | [RayTable](../lean/RayTable.lean) | `A372916Box.count77` |
| Section 6. Verified equality for the table entry at index 78 | [RayTable](../lean/RayTable.lean) | `A372916Box.count78` |
| Section 6. Verified equality for the table entry at index 79 | [RayTable](../lean/RayTable.lean) | `A372916Box.count79` |
| Section 6. Verified equality for the table entry at index 80 | [RayTable](../lean/RayTable.lean) | `A372916Box.count80` |
| Section 6. Verified equality for the table entry at index 81 | [RayTable](../lean/RayTable.lean) | `A372916Box.count81` |
| Section 6. Verified equality for the table entry at index 82 | [RayTable](../lean/RayTable.lean) | `A372916Box.count82` |
| Section 6. Verified equality for the table entry at index 83 | [RayTable](../lean/RayTable.lean) | `A372916Box.count83` |
| Section 6. Verified equality for the table entry at index 84 | [RayTable](../lean/RayTable.lean) | `A372916Box.count84` |
| Section 6. Verified equality for the table entry at index 85 | [RayTable](../lean/RayTable.lean) | `A372916Box.count85` |
| Section 6. Verified equality for the table entry at index 86 | [RayTable](../lean/RayTable.lean) | `A372916Box.count86` |
| Section 6. Verified equality for the table entry at index 87 | [RayTable](../lean/RayTable.lean) | `A372916Box.count87` |
| Section 6. Verified equality for the table entry at index 88 | [RayTable](../lean/RayTable.lean) | `A372916Box.count88` |
| Section 6. Verified equality for the table entry at index 89 | [RayTable](../lean/RayTable.lean) | `A372916Box.count89` |
| Section 6. Verified equality for the table entry at index 90 | [RayTable](../lean/RayTable.lean) | `A372916Box.count90` |
| Section 6. Verified equality for the table entry at index 91 | [RayTable](../lean/RayTable.lean) | `A372916Box.count91` |
| Section 6. Verified equality for the table entry at index 92 | [RayTable](../lean/RayTable.lean) | `A372916Box.count92` |
| Section 6. Verified equality for the table entry at index 93 | [RayTable](../lean/RayTable.lean) | `A372916Box.count93` |
| Section 6. Verified equality for the table entry at index 94 | [RayTable](../lean/RayTable.lean) | `A372916Box.count94` |
| Section 6. Verified equality for the table entry at index 95 | [RayTable](../lean/RayTable.lean) | `A372916Box.count95` |
| Section 6. Verified equality for the table entry at index 96 | [RayTable](../lean/RayTable.lean) | `A372916Box.count96` |
| Section 6. Verified equality for the table entry at index 97 | [RayTable](../lean/RayTable.lean) | `A372916Box.count97` |
| Section 6. Verified equality for the table entry at index 98 | [RayTable](../lean/RayTable.lean) | `A372916Box.count98` |
| Section 6. Verified equality for the table entry at index 99 | [RayTable](../lean/RayTable.lean) | `A372916Box.count99` |
| Section 6. Verified equality for the table entry at index 100 | [RayTable](../lean/RayTable.lean) | `A372916Box.count100` |
| Section 6. Verified equality for the table entry at index 101 | [RayTable](../lean/RayTable.lean) | `A372916Box.count101` |
| Section 6. Verified equality for the table entry at index 102 | [RayTable](../lean/RayTable.lean) | `A372916Box.count102` |
| Section 6. Verified equality for the table entry at index 103 | [RayTable](../lean/RayTable.lean) | `A372916Box.count103` |
| Section 6. Verified equality for the table entry at index 104 | [RayTable](../lean/RayTable.lean) | `A372916Box.count104` |
| Section 6. Verified equality for the table entry at index 105 | [RayTable](../lean/RayTable.lean) | `A372916Box.count105` |
| Section 6. Assemble the 106 individual counts | [RayTable](../lean/RayTable.lean) | `A372916Box.initial_table` |
| Section 6. Extract the strict record indices from the verified table | [RayTable](../lean/RayTable.lean) | `A372916Box.initial_records` |
| First reduction, step H1. Equality to the table at indices 6 through 105 | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.finite_table` |
| Section 8.2. Complete the fourth input of the second reduction | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.arithmetic` |
| Section 6. Equivalence of strict comparison on rays and on grid points | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.earlier_grid` |
| First reduction, step H2 under the three remaining premises of Section 8.2 | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.comparison` |
| Theorem 1.1. Both divisibility clauses in catalogue form from the three premises of Section 8.2 | [RecordResults](../lean/RecordResults.lean) | `LatticeTriangles.conditional` |
| Proof of Theorem 1.1. Determinant of the triangles with a common base of length two | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.determinant` |
| Proof of Theorem 1.1. Sum of squared lengths in the explicit family | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.family_sum` |
| Section 8.2. Identify the number of earlier records with the count function on naturals | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.prior_eq_count` |
| Section 1. The coprimality predicate is equivalent to both divisibility exclusions | [Sequence](../lean/Sequence.lean) | `LatticeTriangles.coprime_six` |

## Paper arguments and computation outside the checked statements

| Passage | Evidence and limits |
| --- | --- |
| Theorem 1.1, divisibility claims | Infinitude is unconditional. The implication from the strict comparison to both conjectures is unconditional. The proof of the strict comparison in Lean takes the three premises in Section 8.2. |
| Theorem 1.2 and Proposition 5.2 | The combined argument gives a positive, strictly earlier multiple with larger count after the three premises. The large range uses the estimate and weight comparison, together with the verified arithmetic witness. |
| Lemma 2.1 and Lemma 2.2 | Coordinate inequalities, the projection bounds and the short coefficient calculation are in Lean. The geometry of the classification and the count by ordering directions are on paper. |
| Lemma 2.3 and equations (2.1) and (2.2) | The restriction to three possible squared lengths is in Lean. The classification of the thin lattice, orbit corrections and the isosceles formula are on paper. |
| Definitions 2 and 3, equation (3.1) and Proposition 3.1 | Unit orbits, Gaussian inclusion-exclusion and the exact formula for marked vectors are on paper. Two computations compare the resulting counts with determinant enumeration through 666. |
| Lemma 4.1, Proposition 4.2 and equations (4.1) and (4.2) | The lattice discrepancy bound, Möbius inversion and estimates on the sum of errors are on paper, with rational checks of individual constants in constants.py. |
| Definition 4 and Lemma 4.3 | The average area, the probability distribution and both weight ratios are on paper. |
| Lemma 5.1 | Lean checks the arithmetic replacement for every input in the large range. Its application to the weight W uses the comparison from Lemma 4.3 on paper. |
| Lemma 6.1 and first premise of Section 8.2 | The identification of embeddings, forest argument and its variant for the prime 13 are on paper and in the mathematical notes. |
| Proposition 6.2 and second premise of Section 8.2 | The sieve through 5,000,000 and the four direct pairs are checked by external programs. Lean proves the implication from the alternative geometric bound and sieve and also the determinant parametrization. |
| Lemma 7.1 and Figure 1 | The lower bound on the increase in area is a paper proof. The finite checks of corner rectangles illustrate individual instances. |
| Theorem 7.2 and Corollary 7.3 | Growing divisibility, the prime-power argument and the bound on the number of records are paper results. |
| Section 8.1 and third premise of Section 8.2 | The independent 666-row check is external to Lean. Existence of the uniform approximation and comparison of its weights is a hypothesis in Lean. |

[The two reductions](lean-bridge.md) explain the hypotheses and the correspondence with the original question.

[Verification record](../verification/README.md) · [Reproduction guide](reproducibility.md)
