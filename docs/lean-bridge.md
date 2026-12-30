# From the paper to the Lean statements

## The original question and the catalogue

[OEIS A372915](https://oeis.org/A372915) counts unlabelled triangles of area $n$ in a square of side $n$ on the integer grid. Its example at $n=4$ and its coordinate enumeration use five possible coordinates on each axis. At $n=0$ the count is zero, and $T(1)=0$, $T(2)=2$, $T(4)=9$. A grid with only $n$ points along each axis could not give $T(2)=2$.

The [catalogue formulation](https://github.com/lefttosolve2/open-math-agents/pull/111678) takes ordered triples, imposes $n>0$ and absolute determinant $2n$, and counts the image under the sorted triple of squared side lengths. Reordering and reflection leave this triple unchanged. Conversely, equality of the sorted triples gives the same three side lengths and thus ordinary congruence. This last identification uses the side-side-side criterion in the paper. The formal count in [GridSpec](../lean/GridSpec.lean) uses signatures directly.

[OEIS A372916](https://oeis.org/A372916) indexes strict records starting at position 1. A tie is not a record, so the first two are $0,2$ and the fifth is $5$. A record with $j$ earlier records is at position $j+1$. In [Sequence](../lean/Sequence.lean), the triangles with vertices $(0,0),(2,0),(j+1,n)$ for $0\le j\lt n$ prove unboundedness for $n\ge2$. The proof of `indexed_iff` then works in both directions without assuming that the sequence has a term at every rank. The cutoff at position 33 means at least 32 **earlier** records.

## First reduction

[GridToRay](../lean/GridToRay.lean) proves equality of the grid and ray counts at all indices. The [first reduction](https://github.com/lefttosolve2/open-math-agents/pull/297652) asks for the table from 6 through 105 and a weak comparison with an earlier multiple of six for $n\ge106$ with $6\nmid n$. The table [proof](https://github.com/lefttosolve2/open-math-agents/pull/311866) and the direct checks before six give the 32 terms ending at 105. [AssembleRecords](../lean/AssembleRecords.lean) proves that the remaining requirement for the two conjectures is precisely divisibility of all record indices from 106 on.

Theorem 1.2 gives an earlier **positive** multiple with **strictly larger** count. In [RecordResults](../lean/RecordResults.lean), `strict_transfer` uses the grid equality and weakens that comparison. Then `original_of_strict` and `indexed_of_strict` deduce both formulations. The [unconditional proof](../lean/RecordTheorem.lean) supplies this universal comparison, then gives `record_conjectures` and `indexed_records`. The separate [infinitude argument](../lean/Sequence.lean) ensures that each sequence position exists.

## Second reduction

The [second reduction](https://github.com/lefttosolve2/open-math-agents/pull/312541) splits that comparison in
[RangeSpec](../lean/RangeSpec.lean). In what follows, **H1 to H4 refer
to this new split**, with namespace `OMA.R_oeis_a372916_R1_H2_R1`.
[RangeBridge](../lean/RangeBridge.lean) proves that these four statements
suffice. The corresponding proofs are `geometry`, `finite_sieve` and
`uniform_estimate` in [RecordTheorem](../lean/RecordTheorem.lean), and
`arithmetic` in [RecordResults](../lean/RecordResults.lean). Each is
proved without assumptions. Below, $H(2n)$ in the paper is `H n` in Lean,
while $S(2n)$ denotes the split part of $2n$.

## H1. A geometric bound

Use the notation $M,H,I$ of Sections 2 and 3. Take $d=5$ when $5\mid n$,
otherwise $d=13$ when $13\mid n$, and $d=1$ in the remaining case.
Set $U=C_1$ if $d=1$, and $U=C_1-C_d$ otherwise. Here $C_p$ is the
sum in Section 6, extended by

$$
h_{13}(x,y)=\max(3x+2y,2x+3y),\qquad
C_{13}(n)=\sum_{g\mid 2n/13}gP_{13}(\lfloor n/g\rfloor)
\quad (13\mid n).
$$

The count $P_{13}$ uses the same coprimality and quadrant conventions.
The intersections of the two vector tests for $3+2i$ and $3-2i$ impose
exactly these inequalities. In the first quadrant the other absolute
coordinates are bounded by the displayed sums. The forest argument of
Section 6 applies to either $p=5$ or $p=13$. Thus $M\le U$ and

$$
  2T(n)+H(2n)\le U(n)+1+\tau(n^2) \qquad (n\ge3).
$$

If $n/d$ has no prime divisor congruent to 1 modulo 4, the split part
of $2n$ is precisely $d$. For $d=1$ all embeddings differ by units.
For $d=p$, the common split factor of a lattice has norm either 1 or
$p$. In the second case there are just two choices up to units,
$\pi$ and $\bar\pi$. Whenever both marked vectors fit, they are the
two ends of the corresponding forest edge. Hence all identifications
are accounted for, $M=U$, and $U+1\le2T+H$.

[DirectionEstimate](../lean/DirectionEstimate.lean) proves this assertion for
the oriented count using [KeepLabels](../lean/KeepLabels.lean) and
[RigidDirections](../lean/RigidDirections.lean). The exact formula
[I(n)+1](../lean/IsoProduct.lean) is a product over the prime powers in $n$.
The [bridge](../lean/IsoBridge.lean) then gives both original inequalities.

## H2. A finite inequality

[three_polygons.c](../computations/three_polygons.c) maintains the
largest earlier $U(m)-H(2m)+1$ over positive multiples $m$ of six with
$m/d(m)$ free of split primes. At each $n$ under test it verifies

$$
   U(n)+\tau(n^2)+H(2m) \lt U(m)+H(2n).
$$

For $p=u^2+v^2$ with $(u,v)=(2,1)$ or $(3,2)$, count the solutions
of $ux+vy=k$, $x\ge y\ge0$ by the progression
$0\le y\le k/(u+v)$, $y\equiv vk\bmod u$. Reflecting gives twice this
count, less one if $u\mid k$ for the excluded axis, and less one if
$u+v\mid k$ for the diagonal. The square has $2k$ points on shell $k$.
Removing multiples of all smaller primitive shells then taking prefix
sums gives $P_p$. The remaining sums use $g\mid2t$ exactly when
$g/\gcd(g,2)\mid t$. Prime-power updates give the split part and
$\tau(n^2)=\prod_{p^e\parallel n}(2e+1)$.

The computation yields 4,166,579 comparisons and minimum slack 167 at
$n=315$. This slack is a difference of bounds for **twice** the count.
The direct difference of counts at 312 and 315 is 118. Section 6
proves the desired comparison with two polygons and four direct checks.
The extra polygon permits a uniform finite statement in Lean. [columns.py](../computations/columns.py) checks the same statement by a separate column count. Both sieves are external programs.

The proof does not trust either program. [TableSound](../lean/TableSound.lean)
checks 1,025 radii per polygon using the content recurrence. [DirectionBounds](../lean/DirectionBounds.lean)
proves outward bounds for larger radii. At each node of the [division tree](../lean/SieveTree.lean),
the proof either bounds all remaining candidates at once, checks a single
candidate, or splits on divisibility. Each successful comparison supplies
the left endpoint of its interval as the required witness. The two
[short comparisons](../lean/ShortComparisons.lean) use $m=180$ at $n=189$
and $m=312$ at $n=315$. [RecordTheorem](../lean/RecordTheorem.lean)
joins all ten blocks and derives both H2 and the stronger test with the
exact isosceles correction.

## H3. An estimate and a ratio

Write $N=5{,}000{,}000$, take $w(t)=W(2t)/\zeta(2)$ for $t>0$ and
$w(0)=0$. For $t\ge3$ the paper proves $w(t)\ge9/10$ and bounds the
absolute error in $2T(t)$ by $E(t)+2t(1+\log(2t))$. Equation (4.2) gives this error bound. It
increases up to $N$, and after division by $t^2$ decreases for $t\ge N$.
At $N$ the relative bound is at most

$$
 (9\cdot216\cdot55+36)/5{,}000{,}000 \lt 1/40.
$$

This gives the stated error $\max(N,t)^2/40$. For the ratio in H3,
write $S(t)=\sigma_1(2t)$, as in the Lean statement. Since $u\mid k$
and $u$ has only the nonsplit prime factors 2 and 3, the divisibility
lemma in Section 4 implies

$$
 \frac{w(bkv)}{w(bsv)}
 \ge\frac{\sigma_{-1}(2buv)}{\sigma_{-1}(2bsv)}
 \ge\frac{\sigma_{-1}(2bu)}{\sigma_{-1}(2bs)}
 =\frac{sS(bu)}{uS(bs)}.
$$

For the middle inequality, $\gcd(u,bsv)=1$ ensures the gain from
adjoining $u$ to $2b$ stays the same when $v$ is included. At each prime
of $s$, the relative cost of adjoining $s$ decreases or stays constant
as the initial exponent increases. This is the monotonicity of successive
ratios of finite geometric sums used in Section 5.

The concrete area function is `Squares.splitArea` from
[NormFrames](../lean/NormFrames.lean). Its divisibility monotonicity and the
area bounds hold for the same function. [GridIdentity](../lean/GridIdentity.lean)
realizes the signed expansion on actual grid labels, including the rotation
of each summand. [WindowExpansion](../lean/WindowExpansion.lean) and
[MarkedEstimate](../lean/MarkedEstimate.lean) give the required estimates.
The result concerns every $n\ge3$, including the smaller arguments needed
when the earlier multiple falls below the cutoff.

## H4. Arithmetic replacement

[DivLarge](../lean/DivLarge.lean) handles a prime factor at least 37.
[DivTree](../lean/DivTree.lean) proves the traversal rule used with the
three explicit trees for smaller primes. The tree data are checked with
kernel reduction. The arithmetic theorem supplies $n=bsv$, $k\lt s$, $u\mid k$,
$6\mid bkv$ and $53suS(bs)\le50k^2S(bu)$. Using H3, the main term at
$m=bkv$ is at least $53/50$ times the one at $n$. The relative gain
is at least $27/500$ in units of $n^2$, larger than the combined
error $2/40$.

The solution derives the strict comparison using H1 and H2 in the finite range, and H3 together with the proved H4 in the large range. The intermediate implications expose their assumptions as arguments. The final proof discharges all four. See the full [theorem map](theorem-map.md) and [axiom reports](../verification/lean.log).

## Lemma 7.1. The new corner

The [phase calculation](../lean/CornerGain.lean) expresses each old square in the coordinates of the new one. Its normalized multiplier is a unit times $(\bar\lambda/\lambda)^j$, with $1\le j\le a$. Rotate by a Gaussian unit into the sector $c\ge |s|$ on the unit circle. Gaussian integer spacing gives $|s|\ge 1/(2\sqrt{p^a})$. If representatives of both signs had absolute imaginary part below $1/(8a)$, the crossed powers would be distinct, less than one unit apart, and unit multiples of the same point. [CornerSigns](../lean/CornerSigns.lean) excludes that possibility.

Consequently one sign has the stronger separation $1/(8a)$. The two lower bounds give a [closed rectangular patch](../lean/CornerPatch.lean) at the new corner. A rotated coordinate of every patch point is strictly greater than one for each old square. The new square contains the patch. Its area divided by four is at least $1/(1024a\sqrt{p^a})$. The resulting `splitArea_gain` uses the actual `Squares.splitArea` of the uniform estimate.

For [Figure 1](../paper/figures/corner.tex), take $p=5$, $\lambda=2+i$ and $a=2$. Then $\rho=(3-4i)/5$. The sector representatives are $i\rho=(4+3i)/5$ and $i\rho^2=(24-7i)/25$. Thus $d_+=3/5$ and $d_-=7/25$. In the new frame the patch is $[93/100,1]\times[17/20,1]$. On it the first rotated imaginary coordinate is at least $619/500$ and the second rotated real coordinate is at least $2827/2500$. Both exceed one even on the boundary. This accounts for the shaded rectangle of normalized area $21/8000$ in the figure.

## Theorem 7.2. A threshold shared by all divisors

Write $Y=\log n$, $L=1+\log Y$, $X=Y^{2/3}/L^4$ and $R=Y/(5L)$. Fix an arbitrary prime power $p^a\le X$ missing from $n$.

1. [GrowingTotient](../lean/GrowingTotient.lean) bounds $t/\varphi(t)$ by $512L^3$ for $1\le t\le n$ in the stated logarithmic range. The finite product proof does not need a prime number asymptotic.
2. [GrowingGain](../lean/GrowingGain.lean) keeps the term with all other split exponents zero. For nonsplit primes it accounts for the extra factor of two. Inserting $p$ at a divisor $b$ of $n$ raises the weight by a factor at least $1+100L/Y$.
3. [GrowingRemoval](../lean/GrowingRemoval.lean) chooses a divisor $s$ coprime to $p$, with $s\ge R^2$. It removes either two large distinct primes or part of a large prime power. For $b=n/s$ the index $m=bp\lfloor s/p\rfloor$ satisfies $(1-2/R)n\le m\lt n$.
4. [GrowingDivisibility](../lean/GrowingDivisibility.lean) takes $d=2/R$. The main-term ratio is at least $(1-d)^3(1+10d)\ge1+4d$. The total of both absolute errors is at most $2dn^2$. Since the normalized weight exceeds $9/10$, the competitor has strictly more classes.

Thus for every record $n\ge6$ with $L\ge10^9$, all the prime powers up to $X$ divide $n$. This proves the entire least common multiple divides $n$. The cutoff tends to infinity and dominates each fixed $(\log n)^\theta$ with $\theta\lt2/3$. The bound for fixed $d>0$ is a consequence of the uniform result. The theorem places no condition on the record being drawn from a special subsequence.

## Corollary 7.3. Counting values and indexing records

[GrowingDensity](../lean/GrowingDensity.lean) uses infinitude to state `indexed_lcm` along `Nat.nth IsRecord`. Its counting proof works with record values. For large $N$ and every $\sqrt N\le m\le N$ one has $X(m)\ge X(N)/2$. Put $D=\operatorname{lcm}(1,\ldots,\lfloor X(N)/2\rfloor)$. All records in that interval are multiples of $D$. The Chebyshev bound in Mathlib implies $\log D\ge X(N)/16$ once $X(N)\ge512$. The lower segment contributes at most $\sqrt N+1$ records. Therefore `priorRecordCount (N+1)` is eventually bounded by $3N\exp(-X(N)/16)$. Dividing by $N$ gives a limit of zero.

## Section 8.3. An executable proof of the enumeration formula

The [enumeration guide](../computations/README.md) pairs each program step with its proof. The set-level statement `classes_eq_ray` implies the count identity even before restricting the index to the finite table. [RayWalk](../lean/RayWalk.lean) proves exact membership for every inverse satisfying the modular identity. [RayRows](../lean/RayRows.lean) gives `signatures_exact` for all $n$, proves the equality and tie tests, and identifies all six fields at every positive index. Kernel reduction of the two initial marked sets extends the geometric interpretation to $n=1,2$. The row calculation uses no downloaded values.
