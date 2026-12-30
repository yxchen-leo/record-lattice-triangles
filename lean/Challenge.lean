module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
/-!
The statements use grid coordinates and the two Left to Solve reductions,
with common functions factored out. See NOTICE.
This module is compiled independently of every solution module.
-/

/-! Data from the determinant enumeration of @para1lel, adapted for
the standalone project. See NOTICE for source and license. -/
namespace A372916Box

-- The raw list and the table restate the private definitions of
-- @para1lel in reductions/oeis-a372916.R1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
/-- Sorted squared sides from the determinant search, with repetitions. -/
def raw (n : ℕ) : List (List ℕ) :=
  ((List.range n).flatMap fun i =>
      let p := i + 1
      (List.range (n+1)).flatMap fun q =>
        let g := Nat.gcd p q
        let u := p / g
        let v := q / g
        let d := 2*n / g
        let a := ((-((d : ℤ) * Nat.gcdB u v)) % (u : ℤ)).toNat
        let b := (v*a+d) / u
        (List.range (n / max u v + 1)).filterMap fun k =>
          let x := a + k*u
          let y := b + k*v
          if g ∣ 2*n ∧ x ≤ n ∧ y ≤ n then
            some ([p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·))
          else none)

/-- Reference counts at indices zero through 105. -/
def table : List ℕ :=
  [0, 0, 2, 4, 9, 10, 25, 22, 38, 49, 56, 56,
   111, 71, 119, 141, 153, 126, 249, 166, 244, 299, 279, 244,
   463, 288, 361, 489, 517, 373, 677, 436, 626, 719, 620, 665,
   1078, 604, 811, 936, 1000, 749, 1444, 842, 1221, 1384, 1173, 1016,
   1871, 1261, 1393, 1597, 1566, 1259, 2328, 1566, 2145, 2065, 1790, 1596,
   2898, 1662, 2111, 3006, 2507, 2017, 3392, 2048, 2688, 3023, 3137, 2296,
   4471, 2388, 2920, 3583, 3497, 3387, 4409, 2842, 4027, 4462, 3575, 3160,
   6210, 3435, 4021, 4644, 5043, 3587, 6523, 4362, 5067, 5401, 4805, 4509,
   7511, 4242, 5985, 7088, 5980, 4602, 7510, 4838, 6512, 7986]

/-- Number of distinct signatures in the determinant search. -/
def rayCount (n : ℕ) := (raw n).toFinset.card

/-- Strict record indices through 105, including zero. -/
def recordList : List ℕ :=
  [0,2,3,4,5,6,8,9,10,12,14,15,16,18,21,24,27,28,30,33,36,42,48,54,60,63,66,72,84,90,96,105]

/-- The ray count exceeds every earlier ray count. -/
def StrictRecord (n : ℕ) : Prop := ∀ i < n, rayCount i < rayCount n

end A372916Box

/-!
Coordinate definitions adapted from AlfredMelson's A372916 Lean statement,
Apache-2.0. See NOTICE. The original proof placeholder is excluded.
Source: https://github.com/lefttosolve2/open-math-agents/pull/111678
Conjectures: Felix Huber, https://oeis.org/A372916
-/

namespace OMA.S_oeis_a372916

/-- Integer points in the closed square from zero to n on both axes. -/
abbrev GridPoint (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- Absolute determinant of two edge vectors. -/
def twiceArea {n : ℕ} (a b c : GridPoint n) : ℕ :=
  Int.natAbs
    (((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) -
      ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val))

/-- Squared Euclidean distance between grid points. -/
def squaredLength {n : ℕ} (a b : GridPoint n) : ℕ :=
  Int.natAbs ((a.1.val : ℤ) - b.1.val) ^ 2 +
    Int.natAbs ((a.2.val : ℤ) - b.2.val) ^ 2

/-- The three squared side lengths in increasing order, allowing ties. -/
def triangleSignature {n : ℕ} (a b c : GridPoint n) : List ℕ :=
  [squaredLength a b, squaredLength a c, squaredLength b c].mergeSort (· ≤ ·)

/-- Number of distinct signatures of area n on the grid, zero at n = 0. -/
def triangleCount (n : ℕ) : ℕ :=
  let triples : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  ((triples.filter fun (a, b, c) => 0 < n ∧ twiceArea a b c = 2 * n).image
    fun (a, b, c) => triangleSignature a b c).card

/-- The grid count exceeds every earlier count. -/
def IsRecord (n : ℕ) : Prop :=
  ∀ j < n, triangleCount j < triangleCount n

/-- Number of strict grid records before n. -/
noncomputable def priorRecordCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter IsRecord).card

/-- Huber’s two conjectures with zero as the first record. -/
def RecordConjectures : Prop :=
    IsRecord 5 ∧ priorRecordCount 5 = 4 ∧
      (∀ n, IsRecord n → ((¬ 2 ∣ n ∧ ¬ 3 ∣ n) ↔ n = 5)) ∧
      (∀ n, IsRecord n → 32 ≤ priorRecordCount n → 6 ∣ n)

/-- The strict comparison of the paper, stated directly on the grid. -/
def StrictComparison : Prop :=
  ∀ n, 106 ≤ n → ¬ 6 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m

end OMA.S_oeis_a372916

namespace LatticeDivisors

/-- Sum of the positive divisors of twice a. -/
def S (a : ℕ) := ∑ d ∈ (2*a).divisors, d

/-- Factorization and divisor inequalities for the smaller index b k v. -/
def Witness (n : ℕ) : Prop :=
  ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
    u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
    6 ∣ b*k*v ∧ 0 < S (b*s) ∧ 53*s*u*S (b*s) ≤ 50*k^2*S (b*u)

end LatticeDivisors

namespace OMA.R_oeis_a372916_R1_H2_R1

open A372916Box (rayCount)
open LatticeDivisors (S Witness)

/- Common input functions for the geometric bounds and finite sieve.
D selects the first applicable correction, with 5 taking priority. -/
/-- No prime factor is one modulo four. -/
abbrev clean (n : ℕ) := ∀ p ∈ n.primeFactors, p%4 ≠ 1
/-- Choose 5 when possible, then 13, otherwise 1. -/
def D (n : ℕ) := if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
/-- Coprime pairs in the square or either of the two cut polygons. -/
def J (p r : ℕ) :=
  (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
    Nat.Coprime z.1 z.2 ∧
    (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
     else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
/-- Weighted direction count on divisors of the quotient of 2n by p. -/
def C (p n : ℕ) := ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
/-- Direction sum after the selected rotation correction. -/
def U (n : ℕ) := C 1 n - if D n = 1 then 0 else C (D n) n
/-- Sum of complementary divisors over clean divisors of twice n. -/
def H (n : ℕ) := ∑ g ∈ (2*n).divisors.filter clean, 2*n/g

-- Count primitive directions in index 2n lattices, correcting for
-- rotations above 5 or 13. When D exhausts the split part there
-- are no further rotations. H is the lattice term and the number
-- of isosceles classes is bounded by the number of divisors of n^2.
/-- Geometric bounds for the ray count from index three. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    2*rayCount n + H n ≤ U n + 1 + (n^2).divisors.card ∧
    (clean (n / D n) → U n + 1 ≤ 2*rayCount n + H n)

-- Finite sieve of coprime points in three polygons, using only divisor
-- sums and rational-prime data. No triangle enumeration in this step.
/-- Divisor comparison on the finite range from 106 to 5,000,000. -/
def H2 : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + (n^2).divisors.card + H m < U m + H n

-- Uniform main term for twice the number of classes. One may take
-- w n = sigma_{-1}((2n)_0) G(split(2n)) / zeta(2) with G the averaged
-- area factor. Error 1/40 follows by the lattice discrepancy bound.
-- The second inequality controls replacing s by a multiple of u.
/-- Uniform quadratic approximation and weight comparison under replacement. -/
def H3 : Prop :=
  ∃ w : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n → 9/10 ≤ w n ∧
      |(2:ℝ)*rayCount n - (n:ℝ)^2*w n| ≤ (max 5000000 (n:ℝ))^2/40) ∧
    ∀ b s v u k : ℕ, 0 < b → 0 < s → 0 < v → 0 < k →
      u ∈ ([2,3,4,6,8,16] : List ℕ) → u ∣ k → Nat.Coprime u (b*s*v) →
      w (b*s*v) * S (b*u) * s ≤ w (b*k*v) * S (b*s) * u

-- A divisor certificate. Use a prime factor >= 37 if one exists.
-- Otherwise cover the smooth integers by a finite divisibility tree,
-- where q=b*s is an initial divisor, n=q*v and k=u*floor(s/u).
/-- Existence of a divisor witness for large nonmultiples of six. -/
def H4 : Prop :=
  ∀ n : ℕ, 5000000 ≤ n → ¬ 6 ∣ n → Witness n

/-- A larger class count at a positive, earlier multiple of six. -/
def Earlier (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ rayCount n < rayCount m

end OMA.R_oeis_a372916_R1_H2_R1

namespace OMA.R_oeis_a372916_R1

open A372916Box (rayCount table)

/-- Verify the finite ray enumeration through the last exceptional record.
This task only involves pointwise finite cardinalities. -/
def H1 : Prop := ∀ n, 6 ≤ n → n ≤ 105 → rayCount n = table[n]?.getD 0

/-- Large-index comparison on primitive determinant rays. Construct a
strictly earlier multiple of six whose set of signatures is at least as
large. The multiple need not be the immediately preceding one. -/
def H2 : Prop := ∀ n, 106 ≤ n → ¬ 6 ∣ n →
  ∃ k : ℕ, 6*k < n ∧ rayCount n ≤ rayCount (6*k)

end OMA.R_oeis_a372916_R1

namespace RecordTriangleClaim

theorem box {n a b x y : ℤ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ n) (hB : b ≤ n)
    (hd : |a*y-b*x| ≤ 2*n)
    (h₁ : x^2+y^2 ≤ a^2+b^2)
    (h₂ : (a-x)^2+(b-y)^2 ≤ a^2+b^2) :
    a-n ≤ x ∧ x ≤ n ∧ b-n ≤ y ∧ y ≤ n := by sorry

theorem gram {s t r a b : ℤ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hrv : 2*r ≤ s) (hrw : 2*r ≤ t)
    (h : a^2*s + 2*a*b*r + b^2*t ≤ s) :
    a = 0 ∨ ((a = 1 ∨ a = -1) ∧ (b = 0 ∨ (b = -a ∧ t = 2*r))) := by sorry

theorem initialTable (n : ℕ) (hn : n ≤ 105) :
    A372916Box.rayCount n = A372916Box.table[n]?.getD 0 := by sorry

theorem initialRecords (n : ℕ) (hn : n ≤ 105) :
    A372916Box.StrictRecord n ↔ n ∈ A372916Box.recordList := by sorry

theorem divisorReplacement : OMA.R_oeis_a372916_R1_H2_R1.H4 := by sorry

theorem conditionalRecords (h₁ : OMA.R_oeis_a372916_R1_H2_R1.H1)
    (h₂ : OMA.R_oeis_a372916_R1_H2_R1.H2)
    (h₃ : OMA.R_oeis_a372916_R1_H2_R1.H3) :
    OMA.S_oeis_a372916.RecordConjectures := by sorry

end RecordTriangleClaim

open scoped Classical
open OMA.S_oeis_a372916

namespace LatticeTriangles

open OMA.R_oeis_a372916_R1_H2_R1

theorem projection_interval {s t r : ℤ} (ht : 0 < t)
    (h₁ : t ≤ s) (h₂ : s+t-2*r ≤ s) (hp : 0 < s+t-2*r) :
    0 < r ∧ r < s := by sorry

theorem thin_lengths {n s t r : ℤ} (hn : 3 ≤ n)
    (hs : 0 < s) (hst : s ≤ t) (hr : 0 ≤ r) (hrv : 2*r ≤ s)
    (hd : s*t-r^2 = 4*n^2) (hl : n^2 < t)
    (hxy : ∃ x y : ℤ, s = x^2+y^2) : s = 1 ∨ s = 2 ∨ s = 4 := by sorry

theorem count_lower {n : ℕ} (hn : 2 ≤ n) : n ≤ triangleCount n := by sorry

theorem records_infinite : (Set.ofPred IsRecord).Infinite := by sorry

theorem nth_strictMono : StrictMono (Nat.nth IsRecord) := by sorry

theorem nth_record (j : ℕ) : IsRecord (Nat.nth IsRecord j) := by sorry

theorem nth_rank (j : ℕ) : priorRecordCount (Nat.nth IsRecord j) = j := by sorry

theorem nth_inverse {n : ℕ} (h : IsRecord n) :
    Nat.nth IsRecord (priorRecordCount n) = n := by sorry

theorem indexed_iff : RecordConjectures ↔
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by sorry

end LatticeTriangles

namespace OMA.R_oeis_a372916_R1

theorem grid_eq_ray (n : ℕ) : triangleCount n = A372916Box.rayCount n := by sorry

theorem grid_records (i : ℕ) (hi : i ≤ 105) :
    IsRecord i ↔ i ∈ A372916Box.recordList := by sorry

theorem grid_rank (i : ℕ) (hi : i ≤ 106) :
    priorRecordCount i = ((Finset.range i).filter (· ∈ A372916Box.recordList)).card := by sorry

theorem fifth : Nat.nth IsRecord 4 = 5 := by sorry

theorem thirty_second : Nat.nth IsRecord 31 = 105 := by sorry

theorem past_prefix {j : ℕ} : 32 ≤ j ↔ 106 ≤ Nat.nth IsRecord j := by sorry

theorem tail_iff : RecordConjectures ↔ ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by sorry

theorem from_comparison (h : H2) : RecordConjectures := by sorry

end OMA.R_oeis_a372916_R1

namespace OMA.R_oeis_a372916_R1_H2_R1

theorem scale_gain (b s v u k A B x y : ℝ)
    (hs : 0 ≤ s) (hu : 0 < u) (hB : 0 < B) (hx : 0 ≤ x)
    (hcost : 53*s*u*B ≤ 50*k^2*A) (hcomp : x*A*s ≤ y*B*u) :
    53*(b*s*v)^2*x ≤ 50*(b*k*v)^2*y := by sorry

theorem compare_counts (n m x y t r : ℝ)
    (hn : 0 < n) (hm : m ≤ n) (hn' : 5000000 ≤ n)
    (hx : 9/10 ≤ x)
    (h₁ : |2*t - n^2*x| ≤ (max 5000000 n)^2/40)
    (h₂ : |2*r - m^2*y| ≤ (max 5000000 m)^2/40)
    (hgain : 53*n^2*x ≤ 50*m^2*y) : t < r := by sorry

theorem finite_strict (h₁ : H1) (h₂ : H2)
    (n : ℕ) (hn : 106 ≤ n) (h : n ≤ 5000000) (hd : ¬ 6 ∣ n) : Earlier n := by sorry

end OMA.R_oeis_a372916_R1_H2_R1

namespace LatticeTriangles

open OMA.R_oeis_a372916_R1_H2_R1

theorem strict_transfer (h : StrictComparison) : OMA.R_oeis_a372916_R1.H2 := by sorry

theorem original_of_strict (h : StrictComparison) : RecordConjectures := by sorry

theorem indexed_of_strict (h : StrictComparison) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by sorry

theorem strict_conditional (h₁ : H1) (h₂ : H2) (h₃ : H3) : StrictComparison := by sorry

theorem conditional_indexed (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by sorry

end LatticeTriangles

namespace RecordTriangleClaim

open OMA.S_oeis_a372916

/-- Count isosceles classes in the grid without reference to any reduction. -/
theorem isoscelesFormula (n : ℕ) (hn : 0 < n) :
    let vertices : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
    let shapes := (vertices.filter fun s => 0 < n ∧ twiceArea s.1 s.2.1 s.2.2 = 2*n).image
      fun s => triangleSignature s.1 s.2.1 s.2.2
    (shapes.filter fun s => ¬ s.Nodup).card + 1 =
      ∏ p ∈ n.primeFactors,
        if p % 4 = 3 then n.factorization p + 1 else 2 * n.factorization p + 1 := by sorry

end RecordTriangleClaim

namespace LatticeTriangles
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1

/-- Grid shapes are sorted triples of squared lengths. -/
def classes (n : ℕ) : Finset (List ℕ) :=
  let grid : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  (grid.filter fun s => 0 < n ∧ twiceArea s.1 s.2.1 s.2.2 = 2*n).image
    fun s => triangleSignature s.1 s.2.1 s.2.2

/-- Grid signatures having a repeated squared length. -/
def isosceles (n : ℕ) : Finset (List ℕ) :=
  (classes n).filter fun s => ¬ s.Nodup

/-- Sorted candidate isosceles signature for the norm parameter i. -/
def isoSides (n i : ℕ) : List ℕ :=
  let t := i + n^2 / i
  [t,t,4*i].mergeSort (· ≤ ·)

/-- Positive divisors of n squared that are sums of two squares. -/
def normDivisors (n : ℕ) : Finset ℕ :=
  (n^2).divisors.filter fun d => ∃ x y : ℕ, d = x^2 + y^2

/-- Local norm divisor count for a prime of exponent e in n. -/
def normFactor (p e : ℕ) : ℕ := if p % 4 = 3 then e + 1 else 2*e + 1

/-- Only scalene classes have two distinct orientations. -/
def oriented (n : ℕ) : ℕ :=
  (classes n).card + ((classes n).filter fun s => s.Nodup).card

/-- Product of the local norm divisor counts over the primes of n. -/
def correction (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, normFactor p (n.factorization p)

/-- Bounds on oriented classes after correcting for directions. -/
def DirectionEstimate : Prop :=
  ∀ n : ℕ, 3 ≤ n → oriented n + H n ≤ U n + 1 ∧
    (clean (n / D n) → U n + 1 ≤ oriented n + H n)

/-- Finite comparison using the exact norm divisor products. -/
def PreciseSieve : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + correction n + H m < U m + correction m + H n

theorem side_identity {n : ℕ} {p q r : GridPoint n} (ha : twiceArea p q r = 2*n) :
    let x := squaredLength p q
    let y := squaredLength p r
    let z := squaredLength q r
    2*(x*y+x*z+y*z) = x^2+y^2+z^2+16*n^2 := by sorry

theorem iso_factors {n t b : ℕ} (hn : 0 < n) (h : 4*t*b = b^2+16*n^2) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i*j = n^2 ∧ b = 4*i ∧ t = i+j := by sorry

theorem no_equilateral {n : ℕ} {p q r : GridPoint n} (hn : 0 < n)
    (ha : twiceArea p q r = 2*n) (he : squaredLength p q = squaredLength p r) :
    squaredLength q r ≠ squaredLength p q := by sorry

theorem split_norm {n i : ℕ} (hi : i ∈ normDivisors n) :
    ∃ a b x y : ℕ, 0 < a ∧ 0 < b ∧
      i = a^2*(x^2+y^2) ∧ n = a*b*(x^2+y^2) := by sorry

theorem realize_norm {n i : ℕ} (hi : i ∈ normDivisors n) (hne : i ≠ n^2) :
    isoSides n i ∈ isosceles n := by sorry

theorem iso_param {n : ℕ} {l : List ℕ} (hl : l ∈ isosceles n) :
    ∃ i ∈ (normDivisors n).erase (n^2), isoSides n i = l := by sorry

theorem iso_injective (n : ℕ) : Function.Injective (isoSides n) := by sorry

theorem iso_image (n : ℕ) :
    isosceles n = ((normDivisors n).erase (n^2)).image (isoSides n) := by sorry

theorem iso_count {n : ℕ} (hn : 0 < n) :
    (isosceles n).card + 1 = (normDivisors n).card := by sorry

theorem iso_bound {n : ℕ} (hn : 0 < n) :
    (isosceles n).card + 1 ≤ (n^2).divisors.card ∧ (n^2).divisors.card ≤ 2*n-1 := by sorry

theorem norm_product {n : ℕ} (hn : 0 < n) :
    (normDivisors n).card = ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) := by sorry

theorem divisor_lower {n : ℕ} (hn : 0 < n) :
    n.divisors.card ≤ (isosceles n).card + 1 := by sorry

theorem divisor_equality {n : ℕ} (hn : 0 < n) :
    (isosceles n).card + 1 = (n^2).divisors.card ↔
      ∀ p ∈ n.primeFactors, p % 4 ≠ 3 := by sorry

theorem count_with_product {n : ℕ} (hn : 0 < n) :
    2*triangleCount n + 1 = oriented n +
      ∏ p ∈ n.primeFactors, normFactor p (n.factorization p) := by sorry

theorem corrected (hg : DirectionEstimate) (n : ℕ) (hn : 3 ≤ n) :
    2*triangleCount n + H n ≤ U n + correction n ∧
    (clean (n / D n) → 2*triangleCount n + H n = U n + correction n) := by sorry

theorem original_geometry (hg : DirectionEstimate) : H1 := by sorry

theorem precise_of_old (hs : H2) : PreciseSieve := by sorry

theorem precise_finite (hg : DirectionEstimate) (hs : PreciseSieve)
    (n : ℕ) (hn : 106 ≤ n) (he : n ≤ 5000000) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m := by sorry

theorem precise_strict (hg : DirectionEstimate) (hs : PreciseSieve) (hu : H3) :
    StrictComparison := by sorry

theorem precise_records (hg : DirectionEstimate) (hs : PreciseSieve) (hu : H3) :
    RecordConjectures := by sorry

end LatticeTriangles

namespace LatticeTriangles.Weight

open ArithmeticFunction Real
open scoped ArithmeticFunction.sigma
open LatticeDivisors

/-- Sum of the positive divisors, viewed in the reals. -/
def mass (d : ℕ) : ℝ := (σ 1 d : ℕ)

/-- Product of prime powers at primes congruent to one modulo four. -/
def splitPart (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (if p % 4 = 1 then p else 1)^e

/-- Product of the remaining prime powers, including powers of two. -/
def core (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (if p % 4 = 1 then 1 else p)^e

/-- Divisor sum divided by the argument, zero at zero. -/
noncomputable def reciprocal (d : ℕ) : ℝ := mass d / d

/-- Divisor sum of A weighted by the totient of the complementary divisor. -/
noncomputable def weightedSum (A : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ f ∈ s.divisors, ((s/f).totient : ℝ) * A f

/-- Totient weighted sum divided by s. -/
noncomputable def average (A : ℕ → ℝ) (s : ℕ) : ℝ := weightedSum A s / s

/-- Product of the core reciprocal sum and the split part average. -/
noncomputable def W (A : ℕ → ℝ) (d : ℕ) : ℝ :=
  reciprocal (core d) * average A (splitPart d)

/-- Divisibility monotonicity and bounds from one to eleven sevenths. -/
def AreaBounds (A : ℕ → ℝ) : Prop :=
  (∀ d, 0 < d → 1 ≤ A d ∧ A d ≤ 11 / 7) ∧
    ∀ m n, 0 < n → m ∣ n → A m ≤ A n

/-- Divisibility monotonicity and bounds from one to half pi. -/
def Admissible (A : ℕ → ℝ) : Prop :=
  (∀ d, 0 < d → 1 ≤ A d ∧ A d ≤ π / ((2:ℕ):ℝ)) ∧
    ∀ m n, 0 < n → m ∣ n → A m ≤ A n

/-- Value of the Riemann zeta function at two. -/
noncomputable def zetaTwo : ℝ := π^2 / 6

/-- Weight at twice n divided by the normalizing factor z. -/
noncomputable def mainWeight (A : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ := W A (2*n) / z

theorem ratio_mul {n s v : ℕ} (hn : 0 < n) (hv : 0 < v) (hs : 0 < s) :
    mass (s*(n*v)) / mass (n*v) ≤ mass (s*n) / mass n ∧
      (s.Coprime v → mass (s*(n*v)) / mass (n*v) = mass (s*n) / mass n) := by sorry

theorem reciprocal_sum {n : ℕ} (hn : 0 < n) :
    reciprocal n = ∑ d ∈ n.divisors, 1 / (d:ℝ) := by sorry

theorem average_formula {n : ℕ} (A : ℕ → ℝ) (hn : 0 < n) :
    average A n = ∑ f ∈ n.divisors, A f / f *
      ∏ p ∈ (n/f).primeFactors, (1 - (p:ℝ)⁻¹) := by sorry

theorem increment {p t : ℕ} (A : ℕ → ℝ) (hp : p.Prime) (ht : 0 < t)
    (hc : p.Coprime t) (e : ℕ) :
    weightedSum A (p^(e+1)*t) - p * weightedSum A (p^e*t) =
      ∑ d ∈ t.divisors, ((t/d).totient:ℝ) * (A (p^(e+1)*d) - A (p^e*d)) := by sorry

theorem average_range {A : ℕ → ℝ} {n : ℕ} (ha : Admissible A) (hn : 0 < n) :
    1 ≤ average A n ∧ average A n ≤ π / ((2:ℕ):ℝ) := by sorry

theorem growth {A : ℕ → ℝ} {m n : ℕ} (ha : AreaBounds A)
    (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    1 ≤ W A n / W A m ∧ W A n / W A m ≤ reciprocal n / reciprocal m ∧
      (splitPart (n/m) = 1 → W A n / W A m = reciprocal n / reciprocal m) := by sorry

theorem exchange {A : ℕ → ℝ} {x s u k v : ℕ} (ha : AreaBounds A)
    (hx : 0 < x) (hv : 0 < v) (hs : 0 < s) (hu : 0 < u) (hk : 0 < k)
    (hd : u ∣ k) (he : splitPart u = 1) (hc : u.Coprime v) :
    W A (s*(x*v)) * mass (u*x) * s ≤ W A (k*(x*v)) * mass (s*x) * u := by sorry

theorem replacement {A : ℕ → ℝ} {b s u k v : ℕ} (ha : AreaBounds A)
    {z : ℝ} (hz : 0 < z) (hb : 0 < b) (hs : 0 < s) (hv : 0 < v) (hk : 0 < k)
    (hu : u ∈ ([2,3,4,6,8,16] : List ℕ)) (hd : u ∣ k) (hc : u.Coprime (b*s*v)) :
    mainWeight A z (b*s*v) * S (b*u) * s ≤ mainWeight A z (b*k*v) * S (b*s) * u := by sorry

theorem lower {A : ℕ → ℝ} {n : ℕ} (ha : Admissible A) (hn : 0 < n) :
    9/10 < mainWeight A zetaTwo n := by sorry

end LatticeTriangles.Weight

namespace LatticeTriangles
open Weight
open OMA.S_oeis_a372916
open OMA.R_oeis_a372916_R1_H2_R1

/-- Oriented class count plus the lattice term, less one. -/
def adjusted (n : ℕ) : ℕ := oriented n + H n - 1

/-- Explicit error allowance for the marked count. -/
noncomputable def discrepancy (x : ℝ) : ℝ :=
  ((9:ℕ):ℝ) * (((2:ℕ):ℝ)*x)^(1 / ((3:ℕ):ℝ)) * x * (((7:ℕ):ℝ)+((3:ℕ):ℝ)*Real.log x)

/-- Approximation of the adjusted count from index three. -/
def MarkedEstimate (A : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    |(adjusted n:ℝ) - (n:ℝ)^2*mainWeight A zetaTwo n| ≤ discrepancy n

theorem H_formula {n : ℕ} (hn : 0 < n) :
    (H n : ℝ) = 2*n*reciprocal (core (2*n)) ∧
      (H n : ℝ) = splitPart (2*n) * mass (core (2*n)) := by sorry

theorem H_lower {n : ℕ} (hn : 0 < n) : 2*n ≤ H n := by sorry

theorem H_upper {n : ℕ} (hn : 0 < n) :
    (H n : ℝ) ≤ 2*n*(1+Real.log (2*n)) := by sorry

theorem adjusted_exact {n : ℕ} (hn : 0 < n) :
    2*triangleCount n + H n = adjusted n + correction n := by sorry

theorem conversion {n : ℕ} (hn : 0 < n) :
    (adjusted n:ℝ) - 2*n*(1+Real.log (2*n)) ≤ 2*triangleCount n ∧
    2*(triangleCount n:ℝ) ≤ adjusted n := by sorry

theorem uniform_errors {x : ℝ} (hx : 1 ≤ x) :
    discrepancy x ≤ 106920/5000000 * (max 5000000 x)^2 ∧
    2*x*(1+Real.log (2*x)) ≤ 36/5000000 * (max 5000000 x)^2 := by sorry

theorem error_cutoff {x : ℝ} (hx : 1 ≤ x) :
    discrepancy x + 2*x*(1+Real.log (2*x)) ≤ (max 5000000 x)^2 / 40 ∧
    2*discrepancy x + 2*x*(1+Real.log (2*x)) < 43/1000 * (max 5000000 x)^2 := by sorry

theorem grid_error {A : ℕ → ℝ} (hM : MarkedEstimate A) (n : ℕ) (hn : 3 ≤ n) :
    |(2:ℝ)*triangleCount n - (n:ℝ)^2*mainWeight A zetaTwo n| ≤
      discrepancy n + 2*n*(1+Real.log (2*n)) := by sorry

theorem uniform_of_marked {A : ℕ → ℝ} (ha : Admissible A) (hM : MarkedEstimate A) :
    H3 := by sorry

theorem main_gain {A : ℕ → ℝ} (ha : Admissible A) (n : ℕ) (hn : 5000000 ≤ n)
    (hd : ¬ 6 ∣ n) : ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧
      53*(n:ℝ)^2*W A (2*n) ≤ 50*(m:ℝ)^2*W A (2*m) := by sorry

theorem large_of_marked {A : ℕ → ℝ} (ha : Admissible A) (hM : MarkedEstimate A)
    (n : ℕ) (hn : 5000000 ≤ n) (hd : ¬ 6 ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m := by sorry

theorem comparison_of_marked {A : ℕ → ℝ} (ha : Admissible A) (hM : MarkedEstimate A)
    (hg : DirectionEstimate) (hs : PreciseSieve) : StrictComparison := by sorry

theorem records_of_marked {A : ℕ → ℝ} (ha : Admissible A) (hM : MarkedEstimate A)
    (hg : DirectionEstimate) (hs : PreciseSieve) : RecordConjectures := by sorry

end LatticeTriangles

namespace LatticeTriangles.Primitive

open Real Finset Weight ArithmeticFunction
open scoped ArithmeticFunction.Moebius

theorem inv_zeta_sum : HasSum (fun k : ℕ => (μ k:ℝ) / (k:ℝ)^2) (1 / zetaTwo) := by sorry

theorem zeta_tail {l : ℕ} (hl : 0 < l) :
    |(∑ k ∈ Icc 1 l, (μ k:ℝ) / (k:ℝ)^2) - 1 / zetaTwo| ≤ 1/(l:ℝ) := by sorry

/-- Real coordinates of an integer pair. -/
def point (v : ℤ × ℤ) : ℝ × ℝ := (v.1,v.2)

/-- A homogeneous gauge with the stated size and Lipschitz bounds. -/
def Gauge (q : ℝ × ℝ → ℝ) : Prop :=
  (∀ x, max |x.1| |x.2| ≤ √((2:ℕ):ℝ) * q x) ∧
  (∀ r : ℝ, 0 ≤ r → ∀ x : ℝ × ℝ, q (r*x.1,r*x.2) = r * q x) ∧
    ∀ x y, q x - q y ≤ √((2:ℕ):ℝ) * max |x.1 - y.1| |x.2 - y.2|

/-- Lattice points in the finite search box with gauge at most R. -/
noncomputable def window (q : ℝ × ℝ → ℝ) (R : ℝ) : Finset (ℤ × ℤ) :=
  let l : ℤ := ⌊√((2:ℕ):ℝ) * R⌋₊
  (Icc (-l) l ×ˢ Icc (-l) l).filter fun v => q (point v) ≤ R

/-- The lattice window with the origin removed. -/
noncomputable def nonzeroPoints (q : ℝ × ℝ → ℝ) (R : ℝ) : Finset (ℤ × ℤ) :=
  (window q R).erase (0,0)

/-- One quarter of the nonzero lattice count. -/
noncomputable def latticeCount (q : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  ((nonzeroPoints q R).card:ℝ) / 4

/-- One quarter of the coprime lattice count. -/
noncomputable def primitiveCount (q : ℝ × ℝ → ℝ) (R : ℝ) : ℝ :=
  (((nonzeroPoints q R).filter fun v => Int.gcd v.1 v.2 = 1).card:ℝ) / 4

/-- Truncated Möbius sum over dilations of the radius. -/
noncomputable def estimate (F : ℝ → ℝ) (R : ℝ) : ℝ :=
  ∑ d ∈ Icc 1 ⌊√((2:ℕ):ℝ) * R⌋₊, (μ d:ℝ) * F (R / d)

theorem inversion {q : ℝ × ℝ → ℝ} (hq : Gauge q) (R : ℝ) :
    primitiveCount q R = estimate (latticeCount q) R := by sorry

/-- Real sublevel set at height R. -/
def region (q : ℝ × ℝ → ℝ) (R : ℝ) : Set (ℝ × ℝ) := {x | q x ≤ R}

open MeasureTheory

/-- One quarter of the Lebesgue area of the unit sublevel set. -/
noncomputable def area (q : ℝ × ℝ → ℝ) : ℝ :=
  volume.real (region q 1) / ((4:ℕ):ℝ)

theorem region_area {q : ℝ × ℝ → ℝ} {R : ℝ} (hq : Gauge q) (hR : 0 < R) :
    volume.real (region q R) = 4 * area q * R^2 := by sorry

/-- Empty small windows and the two area bounds from unit square tiling. -/
def TileBounds (F : ℝ → ℝ) (A : ℝ) : Prop :=
  (∀ R, 0 < R → √((2:ℕ):ℝ) * R < 1 → F R = 0) ∧
    ∀ R, 1 ≤ √((2:ℕ):ℝ) * R →
      A * (R - √((2:ℕ):ℝ) / ((2:ℕ):ℝ))^2 - 1 / ((4:ℕ):ℝ) ≤ F R ∧ F R ≤ A * (R + √((2:ℕ):ℝ) / ((2:ℕ):ℝ))^2 - 1 / ((4:ℕ):ℝ)

theorem tiling {q : ℝ × ℝ → ℝ} (hq : Gauge q) :
    TileBounds (latticeCount q) (area q) := by sorry

theorem count_error {q : ℝ × ℝ → ℝ} {R : ℝ} (hq : Gauge q)
    (ha : 1 ≤ area q ∧ area q ≤ π/2) (hR : 0 < R) :
    |primitiveCount q R - area q * R^2 / zetaTwo| ≤ R * (7+3*Real.log (max 1 R)) := by sorry

end LatticeTriangles.Primitive

namespace LatticeTriangles.Squares

open Real Finset Primitive Weight

/-- Complex number with the given real and imaginary parts. -/
noncomputable def embed (x : ℝ × ℝ) : ℂ := Complex.measurableEquivRealProd.symm x

/-- Maximum absolute coordinate. -/
noncomputable def box (z : ℂ) : ℝ := max |z.re| |z.im|

/-- Least box norm over the rotations, or the box norm for an empty set. -/
noncomputable def gauge (U : Finset Circle) (x : ℝ × ℝ) : ℝ :=
  if h : U.Nonempty then U.inf' h (fun u => box (rotation u (embed x)))
  else box (embed x)

theorem valid {U : Finset Circle} (hu : U.Nonempty) : Gauge (gauge U) := by sorry

theorem frame_comparison {U V : Finset Circle} (hu : U.Nonempty) (hv : V.Nonempty)
    (a : Circle) (h : ∀ u ∈ U, u*a ∈ V) :
    area (gauge U) ≤ area (gauge V) := by sorry

theorem lower_area {U : Finset Circle} (hu : U.Nonempty) : 1 ≤ area (gauge U) := by sorry

theorem upper_area {U : Finset Circle} (hu : U.Nonempty) : area (gauge U) ≤ π/2 := by sorry

theorem primitive_discrepancy {U : Finset Circle} (h : U.Nonempty) {R : ℝ} (hR : 0 < R) :
    |primitiveCount (gauge U) R - area (gauge U) * R^2 / zetaTwo| ≤ R * (7+3*log (max 1 R)) := by sorry

end LatticeTriangles.Squares

namespace LatticeTriangles.Marks
open LatticeTriangles

theorem direction_estimate : DirectionEstimate := by sorry

end LatticeTriangles.Marks

namespace LatticeTriangles
open OMA.S_oeis_a372916 OMA.R_oeis_a372916_R1_H2_R1

theorem area_estimate : ∃ A : ℕ → ℝ, Weight.Admissible A ∧ MarkedEstimate A := by sorry

theorem geometry : H1 := by sorry

theorem finite_sieve : H2 := by sorry

theorem precise_sieve : PreciseSieve := by sorry

theorem uniform_estimate : H3 := by sorry

theorem strict_comparison : StrictComparison := by sorry

theorem record_conjectures : RecordConjectures := by sorry

theorem record_tail : ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by sorry

open scoped Classical

theorem indexed_records :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by sorry

end LatticeTriangles

namespace LatticeTriangles.Squares
open Primitive Weight

/-- The lattice point as a complex number. -/
noncomputable def asComplex (z : ℤ × ℤ) : ℂ :=
  ⟨z.1, z.2⟩
/-- All integer pairs of squared length n. -/
def shells (n : ℕ) : Finset (ℤ × ℤ) :=
  let J := Finset.Icc (-(n:ℤ)) (n:ℤ)
  (J ×ˢ J).filter fun z => z.1^2 + z.2^2 = (n:ℤ)
/-- Direction of a nonzero complex number, with 1 used at zero. -/
noncomputable def unitDirection (x : ℂ) : Circle :=
  if hx : x = 0 then 1 else
    ⟨x / (‖x‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hx)⟩
/-- Rotations indexed by the norm shell, retaining all unit multiples. -/
noncomputable def frames (n : ℕ) : Finset Circle :=
  (shells n).image (fun z => unitDirection (asComplex z))
/-- Area of the union of the rotated squares at the split part, divided by four. -/
noncomputable def splitArea (n : ℕ) : ℝ :=
  area (gauge (frames (splitPart n)))
end LatticeTriangles.Squares

namespace LatticeTriangles.Corner
open Squares
variable {p a : ℕ}
theorem splitArea_gain (hp : p.Prime) (hs : p % 4 = 1) (ha : 1 ≤ a) :
    1 / (1024 * (a:ℝ) * √((p:ℝ)^a)) ≤ splitArea (p^a) - splitArea (p^(a-1)) := by sorry
end LatticeTriangles.Corner

namespace LatticeTriangles.Growing
open Real Weight Squares Filter OMA.S_oeis_a372916
open scoped Topology Classical Asymptotics
variable {Y L R : ℝ} {n b p a t : ℕ}

/-- Real divisor threshold for Y = log n and L = 1 + log Y. -/
noncomputable def cutoff (Y L : ℝ) : ℝ := Y ^ ((↑(2:ℕ) : ℝ) / ↑(3:ℕ)) / L^4
/-- The threshold before taking its floor. -/
noncomputable def X (n : ℕ) : ℝ := cutoff (log n) (1 + log (log n))

theorem totient_bound (ht : 0 < t) (hY : 0 < Y) (hy : 2 ≤ log Y)
    (hL : log Y ≤ L) (hty : log t ≤ Y) :
    (t:ℝ) ≤ 512 * L^3 * t.totient := by sorry
theorem prime_gain (hY : 0 < Y) (hL : 1000000000 ≤ L) (hy : log Y ≤ L) (h₂ : 2 ≤ log Y)
    (hp : p.Prime) (hb : 0 < b) (hby : log b ≤ Y)
    (h : (p:ℝ)^a ≤ cutoff Y L) (hm : ¬p^a ∣ b) :
    (1+100*L/Y) * W splitArea (2*b) ≤ W splitArea (p*(2*b)) := by sorry
theorem competitor (hn : 0 < n) (hR : 20 ≤ R) (hL : 1000000000 ≤ L)
    (he : log n = R*(5*L)) (hy : log (log n) ≤ L) (h₂ : 2 ≤ log (log n))
    (hp : p.Prime) (h : (p:ℝ)^a ≤ cutoff (log n) L) (hm : ¬p^a ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ (1-2/R)*(n:ℝ) ≤ m ∧
      (1+20/R) * ((1-2/R) * W splitArea (2*n)) ≤ W splitArea (2*m) := by sorry
theorem beaten {R L : ℝ} {n p a : ℕ} (hn : 6 ≤ n) (hR : 20 ≤ R) (hL : 1000000000 ≤ L)
    (he : log n = R*(5*L)) (hy : log (log n) ≤ L) (h₂ : 2 ≤ log (log n))
    (hp : p.Prime) (h : (p:ℝ)^a ≤ cutoff (log n) L) (hm : ¬p^a ∣ n) :
    ∃ m < n, triangleCount n < triangleCount m := by sorry

theorem divides_of_large_log (hn : 6 ≤ n) (hl : 1000000000 ≤ 1+log (log n))
    (hr : IsRecord n) {d : ℕ} (hd : 1 ≤ d) (hu : (d:ℝ) ≤ X n) : d ∣ n := by sorry
theorem growing_lcm :
    ∀ᶠ n : ℕ in atTop, IsRecord n → Nat.lcmUpto ⌊X n⌋₊ ∣ n := by sorry
theorem X_atTop : Tendsto X atTop atTop := by sorry
theorem growing_divisors :
    ∀ᶠ n : ℕ in atTop, IsRecord n → ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ X n → d ∣ n := by sorry
theorem log_power_divisors {θ : ℝ} (hθ : θ < 2/3) :
    ∀ᶠ n : ℕ in atTop, IsRecord n → ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (log n)^θ → d ∣ n := by sorry
theorem fixed_divisor {d : ℕ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, IsRecord n → d ∣ n := by sorry

theorem indexed_lcm :
    ∀ᶠ j : ℕ in atTop, Nat.lcmUpto ⌊X (Nat.nth IsRecord j)⌋₊ ∣ Nat.nth IsRecord j := by sorry
theorem common_divisor :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, √(n:ℝ) ≤ m → m ≤ n → IsRecord m →
      Nat.lcmUpto ⌊X n / 2⌋₊ ∣ m := by sorry
theorem record_bound :
    ∀ᶠ n : ℕ in atTop,
      (priorRecordCount (n+1):ℝ) ≤ 3 * n * exp (-(X n/16)) := by sorry
theorem record_bigO :
    ∃ c : ℝ, 0 < c ∧
      (fun n : ℕ => (priorRecordCount (n+1):ℝ)) =O[atTop] fun n => (n:ℝ) * exp (-c * X n) := by sorry
theorem density_zero :
    Tendsto (fun n : ℕ => (priorRecordCount (n+1):ℝ)/n) atTop (𝓝 0) := by sorry
end LatticeTriangles.Growing

namespace OMA.R_oeis_a372916_R1
theorem classes_eq_ray (n : ℕ) : LatticeTriangles.classes n = (A372916Box.raw n).toFinset := by sorry
end OMA.R_oeis_a372916_R1

namespace LatticeTriangles.Enumeration
open OMA.S_oeis_a372916 OMA.R_oeis_a372916_R1_H2_R1 Weight
variable {n u v a b k p q x y : ℕ} {inv : ℕ → ℕ → ℤ} {l : List ℕ}

/-- Emit successive points while both coordinates fit, for at most k steps. -/
def walk (n u v : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k+1, x, y =>
    if x ≤ n ∧ y ≤ n then (x,y) :: walk n u v k (x+u) (y+v) else []
/-- An inverse of v modulo u when u > 1 and the two inputs are coprime. -/
def ValidInverse (inv : ℕ → ℕ → ℤ) : Prop :=
  ∀ u v : ℕ, 1 < u → u.Coprime v → ∃ t : ℤ, (v:ℤ) * inv v u = 1 + (u:ℤ)*t
/-- Bézout coefficient of v in the extended gcd of u and v. -/
def bezout (v u : ℕ) := Nat.gcdB u v
/-- Least nonnegative initial abscissa, zero for modulus one. -/
def firstX (inv : ℕ → ℕ → ℤ) (u v d : ℕ) : ℕ :=
  if u = 1 then 0 else ((-((d:ℤ) * inv v u)) % (u:ℤ)).toNat
/-- One determinant ray, empty if the gcd does not divide twice the area. -/
def ray (inv : ℕ → ℕ → ℤ) (n p q : ℕ) : List (ℕ × ℕ) :=
  let g := p.gcd q
  if g ∣ 2*n then
    let u := p/g
    let v := q/g
    let a := firstX inv u v (2*n/g)
    walk n u v (n+1) a ((q*a+2*n)/p)
  else []

theorem walk_iff : (x,y) ∈ walk n u v k a b ↔
    x ≤ n ∧ y ≤ n ∧ ∃ j < k, x = a+j*u ∧ y = b+j*v := by sorry
theorem fuel_sufficient (hu : 0 < u) (hk : n < k) : n < a + k*u := by sorry
theorem walk_nodup (hu : 0 < u) : (walk n u v k a b).Nodup := by sorry
theorem bezout_valid : ValidInverse bezout := by sorry
theorem firstX_eq (hi : ValidInverse inv) (hu : 0 < u) (hc : u.Coprime v) (d : ℕ) :
    firstX inv u v d = ((-((d:ℤ) * Nat.gcdB u v)) % (u:ℤ)).toNat := by sorry
theorem firstY_eq (hp : 0 < p) (hd : p.gcd q ∣ 2*n) (a : ℕ) :
    (q*a+2*n)/p = (q/(p.gcd q)*a + 2*n/(p.gcd q)) / (p/(p.gcd q)) := by sorry
theorem ray_correct (hi : ValidInverse inv) (hp : 0 < p) :
    (x,y) ∈ ray inv n p q ↔ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n := by sorry
theorem ray_nodup (inv : ℕ → ℕ → ℤ) (hp : 0 < p) : (ray inv n p q).Nodup := by sorry

/-- Sorted squared lengths for the two edge vectors. -/
def sides (p q x y : ℕ) : List ℕ :=
  [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·)
/-- Signatures for the first coordinate i + 1, allowing repetitions. -/
def band (inv : ℕ → ℕ → ℤ) (n i : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun q =>
    (ray inv n (i+1) q).map fun z => sides (i+1) q z.1 z.2
/-- List of distinct signatures from all bands, with unspecified order. -/
def signatures (inv : ℕ → ℕ → ℤ) (n : ℕ) : List (List ℕ) :=
  ((List.range n).foldl (fun s i => s.insertMany (band inv n i))
    (∅ : Std.HashSet (List ℕ))).toList
/-- Equality of two consecutive entries of a sorted triple. -/
def tie : List ℕ → Bool
  | [a,b,c] => a == b || b == c
  | _ => false
/-- The lattice count computed from divisors of the complementary factor. -/
def lattice (n : ℕ) : ℕ :=
  let s := splitPart (2*n)
  (∑ d ∈ (2*n/s).divisors, d) * s
/-- Index, marked count, lattice count, isosceles count, oriented count and total. -/
def row (inv : ℕ → ℕ → ℤ) (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let l := signatures inv n
  let i := l.countP tie
  let t := l.length
  let o := 2*t-i
  let h := lattice n
  (n,o+h-1,h,i,o,t)

theorem signatures_nodup (inv : ℕ → ℕ → ℤ) (n : ℕ) :
    (signatures inv n).Nodup := by sorry
theorem signatures_exact (hi : ValidInverse inv) (n : ℕ) :
    (signatures inv n).toFinset = classes n := by sorry
theorem count_correct (hi : ValidInverse inv) (n : ℕ) :
    (signatures inv n).length = triangleCount n := by sorry
theorem tie_iff (hl : l ∈ classes n) : tie l = true ↔ ¬l.Nodup := by sorry
theorem iso_correct (hi : ValidInverse inv) (n : ℕ) :
    (signatures inv n).countP tie = (isosceles n).card := by sorry
theorem lattice_correct (hn : 0 < n) : lattice n = H n := by sorry
theorem row_correct {inv : ℕ → ℕ → ℤ} {n : ℕ} (hi : ValidInverse inv) (hn : 0 < n) :
    row inv n = (n, adjusted n, H n, (isosceles n).card, oriented n, triangleCount n) := by sorry
theorem initial_rows :
    row bezout 1 = (1,2,3,0,0,0) ∧ row bezout 2 = (2,8,7,2,2,2) := by sorry
theorem recover (hn : 0 < n) :
    H n ≤ adjusted n + 1 ∧
    adjusted n + 1 - H n = oriented n ∧
    (oriented n + (isosceles n).card) % 2 = 0 ∧
    (oriented n + (isosceles n).card)/2 = triangleCount n := by sorry
end LatticeTriangles.Enumeration
