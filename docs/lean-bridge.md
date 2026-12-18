# From the paper to the Lean statements

The formal target [RecordConjectures](../lean/GridSpec.lean) uses points
of the integer grid with both coordinates between $0$ and $n$, inclusive.
It counts distinct sorted triples of squared side lengths with absolute
determinant $2n$. The sign of the determinant disappears and the three
side lengths specify the ordinary congruence class. The number of
earlier strict records is one less than the position of a record.
This accounts for the cutoffs 4 and 32 in the formal target.

[GridToRay](../lean/GridToRay.lean) and [AssembleRecords](../lean/AssembleRecords.lean)
adapt the existing Left to Solve reduction. Its first step is the
initial table for $6\le n\le105$. Its second step asks for a comparison
with an earlier multiple of six for $n\ge106$ and $6\nmid n$.
The paper proves a strict comparison. The original target only needs a
weak comparison.

## Six checked declarations

Each short name below has prefix `RecordTriangleClaim.` in
[Solution](../lean/Solution.lean). The implementation also checks the
auxiliary declarations listed in [Audit](../lean/Audit.lean).

| Name | Content | Proof |
| --- | --- | --- |
| `box` | Coordinate inequalities for the longest edge | [LongEdge](../lean/LongEdge.lean) |
| `gram` | Short-vector coefficient bound when the Gram matrix satisfies the stated inequalities | [DirectionGram](../lean/DirectionGram.lean) |
| `initialTable` | All determinant counts through 105, including 0 | [RayCount](../lean/RayCount.lean), [RayTable](../lean/RayTable.lean) |
| `initialRecords` | Exact record list through 105 | [RayTable](../lean/RayTable.lean) |
| `divisorReplacement` | Integer witnesses and factor $53/50$ for all $n\ge5{,}000{,}000$ missing six | [DivResult](../lean/DivResult.lean) |
| `conditionalRecords` | The two record assertions given H1, H2 and H3 below | [RecordResults](../lean/RecordResults.lean) |

The second step of the original reduction is split again in
[RangeSpec](../lean/RangeSpec.lean). In what follows, **H1 to H4 refer
to this new split**, with namespace `OMA.R_oeis_a372916_R1_H2_R1`.
[RangeBridge](../lean/RangeBridge.lean) proves that these four statements
suffice. H4 is proved here. The following mathematical explanations
of H1 to H3 describe the outstanding formalization work.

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
The extra polygon permits a uniform finite statement in Lean.

## H3. An estimate and a ratio

Write $N=5{,}000{,}000$, take $w(t)=W(2t)/\zeta(2)$ for $t>0$ and
$w(0)=0$. For $t\ge3$ the paper proves $w(t)\ge9/10$ and bounds the
absolute error in $2T(t)$ by $E(t)+2t(1+\log(2t))$. The error bound
increases up to $N$, and after division by $t^2$ decreases for $t\ge N$.
At $N$ the relative bound is at most

$$
 (9\cdot216\cdot55+36)/5{,}000{,}000 <1/40.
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

## H4. Arithmetic replacement

[DivLarge](../lean/DivLarge.lean) handles a prime factor at least 37.
[DivTree](../lean/DivTree.lean) proves the traversal rule used with the
three explicit trees for smaller primes. The tree data are checked with
kernel reduction. The arithmetic theorem supplies $n=bsv$, $k<s$, $u\mid k$,
$6\mid bkv$ and $53suS(bs)\le50k^2S(bu)$. Using H3, the main term at
$m=bkv$ is at least $53/50$ times the one at $n$. The relative gain
is at least $27/500$ in units of $n^2$, larger than the combined
error $2/40$.

The two bounds on the original count, the finite inequality and the
uniform comparison have no Lean proofs in this version. The separate
[Challenge](../lean/Challenge.lean) file has six specification placeholders.
No solution module imports that file. The declared hypotheses remain
visible in the compared theorem types.
