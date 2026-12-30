# Record indices for congruence classes of lattice triangles

**Chen Yanxi** · Revised 31 December 2026 · v1.3.0 · 19 pages

[Read the paper (PDF)](output/pdf/RecordLatticeTriangles.pdf) ·
[TeX](paper/main.tex) · [Reproduce the checks](docs/reproducibility.md) ·
[Theorem map](docs/theorem-map.md) · [Lean proofs](lean/README.md) · [Verification logs](verification/README.md) · [Releases](https://github.com/yxchen-leo/record-lattice-triangles/releases) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000316&version=1)

For a positive integer $n$, let $T(n)$ count congruence classes of unlabelled triangles of area $n$ with integer vertices in $[0,n]^2$. Reflections are allowed. An index $n$ sets a strict record when all earlier counts are smaller. We include $0$ as the first
record, with $T(0)=0$.

## Results

The paper and the Lean project prove both conjectures of Felix Huber in
[OEIS A372916](https://oeis.org/A372916), the record sequence of
[A372915](https://oeis.org/A372915).

* There are infinitely many records. The only one coprime to six is **5**, the fifth record.
* From the **33rd** record onward every record is divisible by six.
  More precisely, for each $n\ge106$ with $6\nmid n$ there is a positive multiple $m$ of six
  with $m\lt n$ and $T(m)>T(n)$.
* For each $n\ge 1$, the number $I(n)$ of **isosceles** congruence classes in the same grid is determined by the prime factorization of $n$. [Equation (8.1)](paper/sections/07-verification.tex) and [its Lean proof](lean/Solution.lean#L47) give

  $$
  I(n)+1=\prod_{p^e\parallel n}
  \begin{cases}
    e+1 & \text{if } p\equiv3\pmod4,\\
    2e+1 & \text{otherwise}.
  \end{cases}
  $$

  The product is empty at $n=1$, so $I(1)=0$. The prime $2$ uses the second factor. For example, $I(6)=3\cdot2-1=5$.
* **Growing divisibility.** Put $X(n)=(\log n)^{2/3}/(1+\log\log n)^4$. Every sufficiently large record $n$ is divisible by the least common multiple of $1,\ldots,\lfloor X(n)\rfloor$. This holds whenever $n\ge6$ is a record and $1+\log\log n\ge10^9$. The threshold is sufficient and has not been optimized. For each real $\theta\lt2/3$, all positive integers up to $(\log n)^\theta$ divide every sufficiently large record. In particular, this holds eventually for any fixed positive integer.
* **Density zero.** For all sufficiently large $N$, the number $C(N)$ of records in $[0,N]$, including zero, satisfies

  $$
  C(N)\le 3N\exp\bigl(-X(N)/16\bigr).
  $$

The key geometric estimate is [Lemma 7.1](lean/CornerGain.lean). For every prime $p\equiv1\pmod4$ and integer $a\ge1$, the normalized area of the union of squares grows by at least $1/(1024a\sqrt{p^a})$ when the exponent increases from $a-1$ to $a$. [Section 7](paper/sections/07-divisibility.tex) and the [Lean proofs](lean/GrowingDensity.lean) use this gain to establish both asymptotic results independently of the finite sieve.

For example, $315$ cannot set a record. There are $77{,}727$ classes at $315$
and $77{,}845$ at $312$. The two-polygon sieve in Section 6 leaves four comparisons of this kind for an exact check. Section 8.5 describes the separate Lean proof by three polygons.
The first 32 records end at 105. The next is 108, as seen in the [table of counts](computations/counts-1-666.csv).

## How the proof works

A longest side determines whether a representative fits in the box.
We organize integral triangles by their lattices of index $2n$. Up to translation and half-turn in a fixed lattice, each fitting primitive direction after the first two in length order contributes one triangle. The same shape can occur in several integral
orientations. Factoring in the Gaussian integers accounts for these
rotations by areas of unions of squares. A uniform estimate for the count
then allows a divisor replacement to produce an earlier, larger value.

| Range | Argument | Reproducible material |
| --- | --- | --- |
| $0\le n\le105$ | List all 32 records in this interval | [Determinant enumeration](computations/small_cases.py), [Lean](lean/RayTable.lean) |
| $106\le n\le5{,}000{,}000$ | Compare 4,166,579 indices with earlier multiples of six | [C sieve](computations/range.c), [Python sieve](computations/independent.py), [four exact comparisons](computations/small_cases.py) |
| $n\ge5{,}000{,}000$ | Uniform analytic error and a divisor replacement | [Estimate](paper/sections/04-estimate.tex), [comparison](paper/sections/05-comparison.tex), [Lean arithmetic](lean/DivResult.lean) |
| Sufficiently large records | A missing small prime power would allow a better earlier index | [Corner area](lean/CornerGain.lean), [divisibility](lean/GrowingDivisibility.lean), [density](lean/GrowingDensity.lean) |

## The proof in Lean

[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000316&version=1). The [registered list](https://github.com/yxchen-leo/record-lattice-triangles/blob/a17e5ed0dc4a43bb3f30fb1c60c96c175e22a7be/lean/comparator.json) at commit [`a17e5ed0`](https://github.com/yxchen-leo/record-lattice-triangles/tree/a17e5ed0dc4a43bb3f30fb1c60c96c175e22a7be/lean) contains 18 of the [129 comparison targets](lean/comparator.json) in this repository. These include both unconditional record conjectures and the strict comparison theorem. The new Section 7 proofs and the executable enumeration are part of this release. The v1 registry entry covers its own fixed list.

Start with [RecordTheorem.lean](lean/RecordTheorem.lean). Its main declarations live in the namespace `LatticeTriangles`.

| Theorem | Conclusion |
| --- | --- |
| `record_conjectures` | Both clauses of the [Left to Solve statement](https://lefttosolve.com/p/oeis-a372916) on the original grid, with the exact rank of 5 |
| `indexed_records` | In zero-based notation the only coprime term has index 4 and all terms with index at least 32 are multiples of six |
| `records_infinite` in [Sequence](lean/Sequence.lean) | Infinitude, via $T(n)\ge n$ for $n\ge2$ |
| `strict_comparison` | The earlier positive multiple has a strictly larger count, even when $n$ is not assumed to be a record |
| `finite_sieve` and `precise_sieve` | The finite comparison, first with a divisor bound and then with the exact isosceles correction |
| `uniform_estimate` | The uniform error and the weight ratio required in the unbounded range |
| `Corner.splitArea_gain` | The normalized area gain in Lemma 7.1 for every split prime and positive exponent |
| `Growing.growing_lcm`, `Growing.indexed_lcm` | Theorem 7.2 for record values and for the indexed sequence |
| `Growing.record_bound`, `Growing.density_zero` | Corollary 7.3 and the limit of the inclusive record count divided by the endpoint |
| `Enumeration.signatures_exact`, `Enumeration.row_correct` | The full set of grid classes at every index and all six output fields at every positive index |

The geometric count and the analytic estimate use the same marked triangles. The [rotation argument](lean/GridIdentity.lean) counts the embeddings by inclusion-exclusion. The [finite proof](lean/SieveTree.lean) covers 535 adjacent intervals, with [two direct arithmetic tests](lean/ShortComparisons.lean). The kernel checks the tables, interval endpoints, primality tests and inequalities. The external programs are not inputs to the Lean proof.

The independent interface compares [129 statements](docs/theorem-map.md), including the earlier reductions and the proofs of their hypotheses. The [full index](docs/lean-declarations.csv) locates 978 declarations in the axiom audit and distinguishes the 129 targets from the other 849 results.

## From the grid to a reproducible table

The [Lean executable](computations/Enumerate.lean) and [Python enumerator](computations/small_cases.py) solve one determinant equation per direction. [RayWalk](lean/RayWalk.lean) proves that the walk visits exactly the required points for any valid modular inverse. [RayRows](lean/RayRows.lean) proves that after sorting and deduplication the resulting signatures are exactly the grid classes. It identifies all six [table columns](computations/counts-1-666.csv) with geometric counts, including the two smallest positive rows.

The release checks compare all 59,089,768 indexed signatures and all six columns through 666 and an unreduced search over grid triples through 8. The mathematical proof is uniform in the index. The external programs and text encoding are tested separately.

[Read the two reductions](docs/lean-bridge.md) · [Check the coverage of each section](docs/theorem-map.md) · [Inspect the computations](computations/README.md)

## Reproduce the calculations

Use Python 3.10 or later and a C11 compiler.

~~~sh
python3 -B scripts/verify_all.py --quick
python3 -B scripts/check_computations.py --second-pass
~~~

The first command checks the published file inventory and the full two- and three-polygon C checks, then recreates both source archives. The second includes two full Python sieves and a comparison between determinant counts and rotated squares for every positive index through 666. After building the Lean project, compare the two enumerators with `python3 -B scripts/check_enumeration.py --last 666 --shapes 666`. The [reproduction guide](docs/reproducibility.md) covers the full Lean rebuild, TeX and Windows.

## Sources and citation

The problem, initial data and earlier formal contributions are credited in
[HISTORY.md](HISTORY.md) and [NOTICE](NOTICE).
OpenAI Codex (`gpt-6.3-astra`) assisted in the research, computation, proof
development, verification and writing. See [contributions](docs/contributions.md).
The manuscript is a preprint. Priority and independent peer review remain open.

Please cite the [manuscript or software](citation.bib) as appropriate.
Original software is under [Apache-2.0](LICENSE).
The manuscript, TeX, figures and PDF are © 2026 Chen Yanxi. All rights reserved.
Third-party material retains its own terms as described in [NOTICE](NOTICE).
