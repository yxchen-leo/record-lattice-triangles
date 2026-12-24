# Record indices for congruence classes of lattice triangles

Chen Yanxi · Lean 4.35.0 · [Paper](https://github.com/yxchen-leo/record-lattice-triangles/blob/4526efa45786ffccc30c9f8b5be4bba48f30651d/output/pdf/RecordLatticeTriangles.pdf) · [Complete source](https://github.com/yxchen-leo/record-lattice-triangles/tree/4526efa45786ffccc30c9f8b5be4bba48f30651d) · [Theorem map](https://github.com/yxchen-leo/record-lattice-triangles/blob/4526efa45786ffccc30c9f8b5be4bba48f30651d/docs/theorem-map.md)

For each positive integer $n$, count triangles of area $n$ with lattice vertices in the closed square $[0,n]^2$. Two triangles have the same signature when their sorted lists of squared side lengths agree. This identifies congruence classes, including reflections. We assign count zero at index zero and include it as the first strict record.

Felix Huber asked about the record indices [A372916](https://oeis.org/A372916) of the counts [A372915](https://oeis.org/A372915). The fifth record, 5, is the only one coprime to six. All records from the 33rd onward are divisible by six. The [final proof](lean/RecordTheorem.lean) gives a stronger assertion. For every $n\geq 106$ with $6\nmid n$, some positive multiple of six below $n$ has a strictly larger count. There are infinitely many records.

## What is compared

The [independent statement](lean/Challenge.lean) uses only Mathlib. The [configuration](lean/comparator.json) selects 18 declarations. It includes the strict comparison, the conjectures, their grid and indexed consequences, infinitude, rank identities, the initial records and the exact count of isosceles classes. A zero-based position of 32 corresponds to the 33rd record. The [metadata](formalization.yaml) maps each selected name to its proof.

The [solution](lean/Solution.lean) imports the full geometric and analytic argument. The [sieve](lean/SieveChain.lean) covers the finite range through 5,000,000, with [two direct comparisons](lean/ShortComparisons.lean) at 189 and 315. Three direction tables and 535 adjacent intervals are verified by kernel reduction. The proof supplies every premise of the final comparison. It does not read a result file or depend on the correctness of a search program.

The full development compares 95 statements and includes the C and Python cross-checks. The stronger asymptotic divisibility theorem and record-count bound in Section 7 have written proofs. This snapshot contains only software, attribution and metadata.

## Reproduce

Run these commands from the repository root with the pinned Lean toolchain available.

~~~sh
cd lean
lake exe cache get
lake build Solution Challenge Audit
lake comparator --config comparator.json
~~~

There are 18 deliberate placeholders in the question. The proof graph does not import the question. The [audit](lean/Audit.lean) reports the axioms of all 870 selected and supporting declarations. The linked development also has [instructions for fresh builds and export replay](https://github.com/yxchen-leo/record-lattice-triangles/blob/4526efa45786ffccc30c9f8b5be4bba48f30651d/docs/reproducibility.md).

The [source notice](NOTICE) and [upstream notice](lean/UPSTREAM-NOTICE.txt) credit the adapted problem, reductions and earlier proofs. The manuscript remains at its source. See the [Apache License](LICENSE) for the software terms.
