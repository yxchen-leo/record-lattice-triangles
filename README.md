# Record indices for congruence classes of lattice triangles

**Chen Yanxi** · Lean 4.35.0 · [Release v1.1.0](https://github.com/yxchen-leo/record-lattice-triangles/releases/tag/v1.1.0) · [Manuscript](https://github.com/yxchen-leo/record-lattice-triangles/blob/462f4b175e0bc95f156b643bc086ae3ee3e48388/output/pdf/RecordLatticeTriangles.pdf) · [Complete development](https://github.com/yxchen-leo/record-lattice-triangles/tree/462f4b175e0bc95f156b643bc086ae3ee3e48388)

[Statement file](lean/Challenge.lean) · [Solutions](lean/Solution.lean) · [Comparator](lean/comparator.json) · [Metadata](formalization.yaml) · [Paper correspondence](https://github.com/yxchen-leo/record-lattice-triangles/blob/462f4b175e0bc95f156b643bc086ae3ee3e48388/docs/theorem-map.md)

For the strict records in the lattice triangle counts of OEIS A372915, Lean proves infinitude, the equivalence of two formulations of A372916, the exact record prefix through 105 and a divisor construction beyond the sieve cutoff. A strict comparison implies the two conjectures. Its formal proof depends on three explicit hypotheses.

Zero is the first record. The fifth record is 5 and the 32nd is 105. The [Left to Solve comparison step](https://lefttosolve.com/p/oeis-a372916.R1.H2) follows from the strict improvement after this prefix. The geometric bound, the finite sieve and the uniform estimate with weight comparison are still hypotheses in the Lean reduction. The complete computer-assisted proof and the separate theorem on growing divisibility are in the manuscript. For the precise boundary and credits for the earlier reductions see [the two reductions](https://github.com/yxchen-leo/record-lattice-triangles/blob/462f4b175e0bc95f156b643bc086ae3ee3e48388/docs/lean-bridge.md).

## Compared statements

- `RecordTriangleClaim.box`. Lemma 2.1. Integer coordinate spans under the determinant and longest edge bounds.
- `RecordTriangleClaim.gram`. Lemma 2.2. Restrict the first basis coefficient and its partner when t is at least twice the inner product.
- `RecordTriangleClaim.initialTable`. Proposition 6.2 and Theorem 1.1. Exact ray counts for all 106 indices from 0 through 105.
- `RecordTriangleClaim.initialRecords`. Theorem 1.1. Exact list of strict records for the ray counts through 105.
- `RecordTriangleClaim.divisorReplacement`. Lemma 5.1 and Section 8.2. The arithmetic witness for all n at least 5,000,000 with six not dividing n.
- `RecordTriangleClaim.conditionalRecords`. Theorem 1.1. Catalogue form assuming the three hypotheses of Section 8.2.
- `LatticeTriangles.projection_interval`. Lemma 2.2. The projection on a longest edge lies strictly between its endpoints.
- `LatticeTriangles.thin_lengths`. Lemma 2.3. The possible shortest squared lengths are 1, 2 and 4 when the reduced partner is too long.
- `LatticeTriangles.count_lower`. Proof of Theorem 1.1. At least n ordinary congruence classes for every n at least two.
- `LatticeTriangles.records_infinite`. Theorem 1.1. Infinitely many strict records for the grid counts.
- `LatticeTriangles.nth_strictMono`. Section 1. The enumeration of the strict records is strictly increasing.
- `LatticeTriangles.nth_record`. Section 1. Every term of the enumeration is a strict record.
- `LatticeTriangles.nth_rank`. Sections 1 and 8.2. Exactly j earlier records precede the term of zero-based rank j.
- `LatticeTriangles.nth_inverse`. Sections 1 and 8.2. The term at the number of previous records recovers the record.
- `LatticeTriangles.indexed_iff`. Theorem 1.1. Equivalence of the sequence formulation and the catalogue predicate, counting zero first.
- `OMA.R_oeis_a372916_R1.grid_eq_ray`. Proposition 6.2. Equality of grid and determinant-ray counts for every n including zero.
- `OMA.R_oeis_a372916_R1.grid_records`. Theorem 1.1. Exact record list through 105 for the original grid formulation.
- `OMA.R_oeis_a372916_R1.grid_rank`. Theorem 1.1. Read the prior record count for any index through 106 from the finite list.
- `OMA.R_oeis_a372916_R1.fifth`. Theorem 1.1. The fifth record is 5.
- `OMA.R_oeis_a372916_R1.thirty_second`. Section 1 and proof of Theorem 1.1. The thirty-second record is 105.
- `OMA.R_oeis_a372916_R1.past_prefix`. Proof of Theorem 1.1. A record is in position at least 33 exactly when its index is at least 106.
- `OMA.R_oeis_a372916_R1.tail_iff`. Theorem 1.1. After checking the initial list, both conjectures are equivalent to divisibility of all records from index 106.
- `OMA.R_oeis_a372916_R1.from_comparison`. Reduction of Theorem 1.1 to the weak comparison of the first Left to Solve reduction.
- `OMA.R_oeis_a372916_R1_H2_R1.scale_gain`. Lemma 5.1. Convert the divisor inequality and the weight comparison into the main term factor 53/50.
- `OMA.R_oeis_a372916_R1_H2_R1.compare_counts`. Section 8.2. Two errors bounded by one fortieth still allow strict comparison under the stated main term gain.
- `OMA.R_oeis_a372916_R1_H2_R1.finite_strict`. Proposition 6.2, alternative proof in Section 8.2. Strict comparison given the geometric bound and the three-polygon sieve.
- `LatticeTriangles.strict_transfer`. Theorem 1.2 implies the weak comparison in the first reduction, including the change from grid counts to rays.
- `LatticeTriangles.original_of_strict`. Theorem 1.2 implies both record assertions in the catalogue form.
- `LatticeTriangles.indexed_of_strict`. Theorem 1.2 implies the two assertions about the sequence indexed as in OEIS.
- `LatticeTriangles.strict_conditional`. Theorem 1.2 with the three hypotheses of Section 8.2. The earlier multiple is positive and its grid count is strictly larger.
- `LatticeTriangles.conditional_indexed`. Theorem 1.1 in the sequence formulation, assuming the three hypotheses of Section 8.2.

Theorem 1.2 and the divisibility clauses of Theorem 1.1 remain conditional in Lean. The three missing proofs concern a geometric bound, the finite sieve using the extra polygon at 13, and a uniform approximation with a weight comparison. The paper uses one fewer polygon and four direct comparisons. Theorem 7.2 and Corollary 7.3 are on paper. The C and Python checks are external to Lean.

## Verification

The only allowed axioms are `Classical.choice`, `Quot.sound` and `propext`. The independent statement file imports no proof modules. Its 31 placeholders specify the questions. The solution supplies the proofs. The configuration, sources of the proofs and pinned dependencies are identical to those in the linked release.

From the repository root, with Git and elan installed, run the following commands. The final command uses Linux with bubblewrap and user namespaces enabled.

```sh
cd lean
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

For additional axiom reports and portable replay, use the [verification instructions](https://github.com/yxchen-leo/record-lattice-triangles/blob/462f4b175e0bc95f156b643bc086ae3ee3e48388/docs/reproducibility.md) in the source release. The [workflow](.github/workflows/palomar.yml) calls the full Palomar mechanical preflight.

## Authorship and use

Chen Yanxi is the author and maintainer. OpenAI Codex assisted extensively in research, proof development, writing and validation. [Contributions](https://github.com/yxchen-leo/record-lattice-triangles/blob/462f4b175e0bc95f156b643bc086ae3ee3e48388/docs/contributions.md) and [formalization.yaml](formalization.yaml) record the sources, earlier results and model attribution. Independent peer review is unconfirmed and priority is unknown.

The contents of this branch are distributed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The manuscript retains its separate copyright.
