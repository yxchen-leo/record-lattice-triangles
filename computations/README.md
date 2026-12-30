# Integer calculations for the triangle counts

Use Python 3.10 or later with assertions enabled and a C11 compiler. From
the project root, run the full comparison with the following command.

~~~sh
python -B scripts/check_computations.py --second-pass
~~~

On Windows one can add `--lean-llvm PATH`, where PATH contains the
Lean distribution's bin/clang.exe and lib directory. No downloads are
needed. Omitting `--second-pass` keeps both full C sieves but restricts
the Python comparison in independent.py to 20,000, skips columns.py and
omits the full determinant recount.

## Direct counts

- small_cases.py enumerates sorted triples along determinant rays through
  105 and at the four exceptional pairs of Section 6.
- lattice_count.py computes all 666 positive rows of counts-1-666.csv by
  grouping the permitted Gaussian rotations and counting isosceles classes
  separately. The columns give the index, marked count, lattice count,
  isosceles count, oriented count and ordinary count.
- [recount.py](recount.py) reconstructs every column independently from the
  determinant signatures and the defining sum for $H(2n)$. It checks the
  header, all indices, all six fields, the empty grid at zero and the
  72 strict records up to 666, including zero.

## A proved enumerator and two independent checks

From the project root, after fetching the pinned dependencies, run

~~~sh
cd lean
lake build Solution
lake env lean --run ../computations/Enumerate.lean 1 8
lake env lean --run ../computations/Enumerate.lean 0 4 shapes
cd ..
python -B scripts/check_enumeration.py
python -B scripts/check_enumeration.py --last 666 --shapes 666
~~~

The short check ends at 32. The long check compares every positive row
of [counts-1-666.csv](counts-1-666.csv) and every signature set from zero
through 666. The streaming checker compares 59,089,768 indexed
signatures one grid at a time and discards each block before the next.
The shorter CI check uses `--last 105 --shapes 105`.
The rows use consecutive inclusive endpoints. The optional
`shapes` mode prints a block headed `n:` followed by sorted triples of
squared lengths. The order of those triples is unspecified. The checker
rejects duplicates and compares sets before comparing sizes. For
$n\le8$ it also tries every unordered triple of distinct grid points,
testing the determinant without a corner normalization.

| Operation | Executable and proof |
| --- | --- |
| Solve $py-qx=2n$ with $1\le p\le n$ and $0\le q\le n$ | [RayWalk](../lean/RayWalk.lean) proves the initial residue, ordinate, step bound, exact membership and lack of repeats. It handles $u=1$ and $q=0$. |
| Invert $v$ modulo $u$ when $u>1$ | [small_cases.py](small_cases.py) uses `pow(v, -1, u)`. The Lean proof allows every valid inverse and proves `bezout_valid` for the extended gcd used in [Enumerate.lean](Enumerate.lean). |
| Deduplicate the sorted squared lengths | [GridToRay](../lean/GridToRay.lean) and [RayRows](../lean/RayRows.lean) identify the full set with the grid classes at all nonnegative indices. Equality of adjacent entries detects a tie. |
| Compute the lattice term | Python sums $2n/g$ over $g\mid2n$ with no prime divisor congruent to 1 modulo 4. Lean uses $s\sum_{d\mid 2n/s}d$, where $s$ is the split part of $2n$. Theorem `lattice_correct` equates the two expressions. |
| Recover the other fields | Write $O=2T-I$ and $M=O+H-1$. Theorems `row_correct` and `row_labels` identify the fields at every positive index. Theorem `recover` proves the reverse subtraction and halving are exact. |

The six fields are `n,marked,h,isosceles,oriented,classes`. At 1 and 2
the rows are `1,2,3,0,0,0` and `2,8,7,2,2,2`. Zero has no row in the CSV.
The proof covers the Lean definitions. Neither compiled runtime behavior,
Python or C semantics, nor the contents of a text file are assumptions
in the proof. Agreement of executions is a separate finite test.

[Eleven regression tests](../scripts/test_enumeration.py) include replacing
one valid signature by another triple without changing the size, dropping
an empty block, repeating a signature and changing each field of a row.
They run with the integer checks or directly via
`python -B scripts/test_enumeration.py -v`.

## Two comparisons through 5,000,000

- range.c uses the two polygons in Section 6. independent.py computes
  the square by summing totients over complementary divisors and counts
  the correction by grouping equal quotients in a recursion over gcds.
  Of 4,166,579 tests, 4,166,480 use the square alone, 95 need the second
  polygon and four need the direct counts.
- three_polygons.c checks the alternative inequality of the second
  reduction, with a correction at 13 when 5 does not divide the index.
  columns.py checks the same inequality by factoring candidates on
  demand. It shares the square calculation with independent.py but
  reads no C output. It sums column lengths of each polygon before
  removing the gcd. The two column bounds switch at x = k/(u+v).
- A shortcut in columns.py uses H(2n) ≥ 2n from the term for divisor
  one, and τ(n²) ≤ 2n−1 by pairing divisors below n with those above n.
  Thus the uncorrected count bounds both the lower and upper expressions
  from above. The program can skip a candidate that cannot improve the
  lower bound or reduce the current positive slack. Both implementations
  give a least slack of 167 at n = 315 in the bounds on twice the count.

## Generating the Lean data

[The generator](../scripts/sieve_intervals.py) independently enumerates
coprime pairs for each of the three polygons at radii 0 through 1,024.
It also filters the 558 increasing C candidates to 535 successive
witness intervals by computing conservative lower scores. Those scores
use all divisors in the correction at the earlier index. The files
contain endpoints and thresholds. The proof checks every inequality.

~~~sh
cc -O3 -std=c11 -DSIEVE_RECORDS computations/three_polygons.c -o three_polygons
./three_polygons | python -B scripts/sieve_intervals.py -
~~~

The default operation compares the result with the Lean sources.
Use `--write` only when regenerating the numeric literals and interval files.
The main computation checker runs the comparison automatically.
The switch `-DEXACT_ISOSCELES` instead uses the product from (8.1) at
both indices. Both C and Python find a minimum difference of 236 at 315,
twice the difference of the two ordinary counts.

## Other checks

divisor_test.py searches for replacement factors. generate_trees.py
reconstructs the three Lean trees and compares them with the source
files. Lean checks the trees separately by kernel reduction. constants.py
checks rational bounds and sample corners. The C and Python computations
are external to Lean. See the paper for the geometric and analytic
arguments linking these integer tests to the record conjectures.
