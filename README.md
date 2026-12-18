# Record indices for congruence classes of lattice triangles

**Chen Yanxi** · 18 December 2026 · Repository v1.0.1 · 13 pages

[Read the paper (PDF)](output/pdf/RecordLatticeTriangles.pdf) ·
[TeX](paper/main.tex) · [Reproduce the checks](docs/reproduction.md) ·
[Formalization map](docs/lean-bridge.md) · [Verification logs](verification/README.md) · [Releases](https://github.com/yxchen-leo/record-lattice-triangles/releases)

For a positive integer $n$, let $T(n)$ count congruence classes of unlabelled triangles of area $n$ with integer vertices in $[0,n]^2$. Reflections are allowed. An index $n$ sets
a record if $T(n)>T(j)$ for every $0\le j<n$. We include $0$ as the first
record, with $T(0)=0$.

## Results

The paper gives a computer-assisted proof of both conjectures of Felix Huber in
[OEIS A372916](https://oeis.org/A372916), the record sequence of
[A372915](https://oeis.org/A372915).

* There are infinitely many records. The only one coprime to six is **5**, the fifth record.
* From the **33rd** record onward every record is divisible by six.
  More precisely, for each $n\ge106$ with $6\nmid n$ there is a multiple
  $0<m<n$ of six with $T(m)>T(n)$.
* Every sufficiently large record $n$ is divisible by every positive integer
  at most $(\log n)^{2/3}/(1+\log\log n)^4$. In particular, every fixed
  positive integer divides all but finitely many records.

For example, $315$ cannot set a record. There are $77{,}727$ classes at $315$
and $77{,}845$ at $312$. The main finite sieve leaves four comparisons
of this kind for an exact check.

## How the proof works

A longest side determines whether a representative fits in the box.
We organize integral triangles by their lattices of index $2n$. Counting
primitive directions gives a count in each lattice, after setting aside
the first two directions in length order whenever both exist. The same shape can occur in several integral
orientations. Factoring in the Gaussian integers accounts for these
rotations by areas of unions of squares. A uniform estimate for the count
then allows a divisor replacement to produce an earlier, larger value.

| Range | Argument | Reproducible material |
| --- | --- | --- |
| $0\le n\le105$ | List all 32 records in this interval | [Determinant enumeration](computations/small_cases.py), [Lean](lean/RayTable.lean) |
| $106\le n\le5{,}000{,}000$ | Compare 4,166,579 indices with earlier multiples of six | [C sieve](computations/range.c), [Python sieve](computations/independent.py), [four exact comparisons](computations/small_cases.py) |
| $n\ge5{,}000{,}000$ | Uniform analytic error and a divisor replacement | [Estimate](paper/sections/04-estimate.tex), [comparison](paper/sections/05-comparison.tex), [Lean arithmetic](lean/DivResult.lean) |
| Sufficiently large records | Lower bound for the gain at every prime power | [Growing divisibility bound](paper/sections/07-divisibility.tex) |

## What Lean checks

The [six main declarations](lean/Solution.lean) prove a coordinate bound, a
Gram matrix estimate, the initial table, its record list, a divisor
replacement lemma, and a **conditional** implication to the two conjectures.
The implication still takes three hypotheses, stated in [RangeSpec](lean/RangeSpec.lean).
They concern the geometric count, a finite sieve, and the uniform comparison.
The full paper and its growing divisibility result have no end-to-end Lean
verification in this version. See the [map to the paper](docs/lean-bridge.md).

For the integer calculations, use Python 3.10+ and a C11 compiler.

```sh
python3 -B scripts/verify_all.py --quick
python3 -B scripts/check_computations.py --second-pass
```

The first command checks both full C sieves, file hashes, and additional
calculations. The second extends the independent Python sieve to the
full cutoff. See [reproduction instructions](docs/reproduction.md) for
Lean, TeX, Windows and resource requirements.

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
