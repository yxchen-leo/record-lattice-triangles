# Record indices for congruence classes of lattice triangles

**Chen Yanxi** · Revised 20 December 2026 · v1.1.0 · 17 pages

[Read the paper (PDF)](output/pdf/RecordLatticeTriangles.pdf) ·
[TeX](paper/main.tex) · [Reproduce the checks](docs/reproducibility.md) ·
[Theorem map](docs/theorem-map.md) · [Lean proofs](lean/README.md) · [Verification logs](verification/README.md) · [Releases](https://github.com/yxchen-leo/record-lattice-triangles/releases)

For a positive integer $n$, let $T(n)$ count congruence classes of unlabelled triangles of area $n$ with integer vertices in $[0,n]^2$. Reflections are allowed. An index $n$ sets a strict record when all earlier counts are smaller. We include $0$ as the first
record, with $T(0)=0$.

## Results

The paper gives a computer-assisted proof of both conjectures of Felix Huber in
[OEIS A372916](https://oeis.org/A372916), the record sequence of
[A372915](https://oeis.org/A372915).

* There are infinitely many records. The only one coprime to six is **5**, the fifth record.
* From the **33rd** record onward every record is divisible by six.
  More precisely, for each $n\ge106$ with $6\nmid n$ there is a positive multiple $m$ of six
  with $m\lt n$ and $T(m)>T(n)$.
* Every sufficiently large record $n$ is divisible by every positive integer
  at most $(\log n)^{2/3}/(1+\log\log n)^4$. In particular, every fixed
  positive integer divides all but finitely many records.

For example, $315$ cannot set a record. There are $77{,}727$ classes at $315$
and $77{,}845$ at $312$. The main finite sieve leaves four comparisons of this kind for an exact check.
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
| Sufficiently large records | Lower bound for the gain at every prime power | [Growing divisibility bound](paper/sections/07-divisibility.tex) |

## What Lean checks

The [31 compared results](docs/theorem-map.md) include an unconditional proof that $T(n)\ge n$ for $n\ge2$ and that there are infinitely many records. They also include the initial table, the exact rank of the 32nd record, several geometric bounds and the integer replacement for every index in the large range that is not divisible by six.

The [sequence formulation](lean/Sequence.lean) and [Left to Solve question](https://lefttosolve.com/p/oeis-a372916) are equivalent. The strict comparison in Theorem 1.2 implies the weaker comparison in the first reduction, and hence both original conjectures. The [formal derivation](lean/RecordResults.lean) of Theorem 1.2 itself still uses **three hypotheses** in [RangeSpec](lean/RangeSpec.lean). They are a geometric bound, the three-polygon sieve and a uniform estimate with a weight comparison. The growing divisibility result is a paper proof.

[Read the two reductions](docs/lean-bridge.md) · [Check the coverage of each section](docs/theorem-map.md) · [Inspect the computations](computations/README.md)

## Reproduce the calculations

Use Python 3.10 or later and a C11 compiler.

~~~sh
python3 -B scripts/verify_all.py --quick
python3 -B scripts/check_computations.py --second-pass
~~~

The first command checks the published file inventory and both complete C sieves, then recreates the source archive. The second includes two full Python sieves and a comparison between determinant counts and rotated squares for every positive index through 666. The [reproduction guide](docs/reproducibility.md) covers Lean, TeX and Windows.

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
