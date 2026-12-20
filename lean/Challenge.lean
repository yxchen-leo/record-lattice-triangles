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

@[expose] public section
/-!
The statements use grid coordinates and the two Left to Solve reductions,
with common functions factored out. See NOTICE and UPSTREAM-NOTICE.txt.
This module is compiled independently of every solution module.
-/

/-! Data from the determinant enumeration of @para1lel, adapted for
the standalone project. See NOTICE for source and license. -/
namespace A372916Box

-- The raw list and the table restate the private definitions of
-- @para1lel in reductions/oeis-a372916.R1.lean.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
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

def rayCount (n : ℕ) := (raw n).toFinset.card

def recordList : List ℕ :=
  [0,2,3,4,5,6,8,9,10,12,14,15,16,18,21,24,27,28,30,33,36,42,48,54,60,63,66,72,84,90,96,105]

def StrictRecord (n : ℕ) : Prop := ∀ i < n, rayCount i < rayCount n

end A372916Box

/-!
Coordinate definitions adapted from AlfredMelson's A372916 Lean statement,
Apache-2.0. See NOTICE. The original proof placeholder is excluded.
Source: https://github.com/lefttosolve2/open-math-agents/pull/111678
Conjectures: Felix Huber, https://oeis.org/A372916
-/

namespace OMA.S_oeis_a372916

abbrev GridPoint (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def twiceArea {n : ℕ} (a b c : GridPoint n) : ℕ :=
  Int.natAbs
    (((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) -
      ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val))

def squaredLength {n : ℕ} (a b : GridPoint n) : ℕ :=
  Int.natAbs ((a.1.val : ℤ) - b.1.val) ^ 2 +
    Int.natAbs ((a.2.val : ℤ) - b.2.val) ^ 2

def triangleSignature {n : ℕ} (a b c : GridPoint n) : List ℕ :=
  [squaredLength a b, squaredLength a c, squaredLength b c].mergeSort (· ≤ ·)

def triangleCount (n : ℕ) : ℕ :=
  let triples : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  ((triples.filter fun (a, b, c) => 0 < n ∧ twiceArea a b c = 2 * n).image
    fun (a, b, c) => triangleSignature a b c).card

def IsRecord (n : ℕ) : Prop :=
  ∀ j < n, triangleCount j < triangleCount n

noncomputable def priorRecordCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter IsRecord).card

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

def S (a : ℕ) := ∑ d ∈ (2*a).divisors, d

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
abbrev clean (n : ℕ) := ∀ p ∈ n.primeFactors, p%4 ≠ 1
def D (n : ℕ) := if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
def J (p r : ℕ) :=
  (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
    Nat.Coprime z.1 z.2 ∧
    (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
     else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
def C (p n : ℕ) := ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
def U (n : ℕ) := C 1 n - if D n = 1 then 0 else C (D n) n
def H (n : ℕ) := ∑ g ∈ (2*n).divisors.filter clean, 2*n/g

-- Count primitive directions in index 2n lattices, correcting for
-- rotations above 5 or 13. When D exhausts the split part there
-- are no further rotations. H is the lattice term and the number
-- of isosceles classes is bounded by the number of divisors of n^2.
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    2*rayCount n + H n ≤ U n + 1 + (n^2).divisors.card ∧
    (clean (n / D n) → U n + 1 ≤ 2*rayCount n + H n)

-- Finite sieve of coprime points in three polygons, using only divisor
-- sums and rational-prime data. No triangle enumeration in this step.
def H2 : Prop :=
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + (n^2).divisors.card + H m < U m + H n

-- Uniform main term for twice the number of classes. One may take
-- w n = sigma_{-1}((2n)_0) G(split(2n)) / zeta(2) with G the averaged
-- area factor. Error 1/40 follows by the lattice discrepancy bound.
-- The second inequality controls replacing s by a multiple of u.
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
    a-n ≤ x ∧ x ≤ n ∧ b-n ≤ y ∧ y ≤ n := by
  sorry

theorem gram {s t r a b : ℤ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hrv : 2*r ≤ s) (hrw : 2*r ≤ t)
    (h : a^2*s + 2*a*b*r + b^2*t ≤ s) :
    a = 0 ∨ ((a = 1 ∨ a = -1) ∧ (b = 0 ∨ (b = -a ∧ t = 2*r))) := by
  sorry

theorem initialTable (n : ℕ) (hn : n ≤ 105) :
    A372916Box.rayCount n = A372916Box.table[n]?.getD 0 := by
  sorry

theorem initialRecords (n : ℕ) (hn : n ≤ 105) :
    A372916Box.StrictRecord n ↔ n ∈ A372916Box.recordList := by
  sorry

theorem divisorReplacement : OMA.R_oeis_a372916_R1_H2_R1.H4 := by
  sorry

theorem conditionalRecords (h₁ : OMA.R_oeis_a372916_R1_H2_R1.H1)
    (h₂ : OMA.R_oeis_a372916_R1_H2_R1.H2)
    (h₃ : OMA.R_oeis_a372916_R1_H2_R1.H3) :
    OMA.S_oeis_a372916.RecordConjectures := by
  sorry

end RecordTriangleClaim

open scoped Classical
open OMA.S_oeis_a372916

namespace LatticeTriangles

open OMA.R_oeis_a372916_R1_H2_R1

theorem projection_interval {s t r : ℤ} (ht : 0 < t)
    (h₁ : t ≤ s) (h₂ : s+t-2*r ≤ s) (hp : 0 < s+t-2*r) :
    0 < r ∧ r < s := by
  sorry

theorem thin_lengths {n s t r : ℤ} (hn : 3 ≤ n)
    (hs : 0 < s) (hst : s ≤ t) (hr : 0 ≤ r) (hrv : 2*r ≤ s)
    (hd : s*t-r^2 = 4*n^2) (hl : n^2 < t)
    (hxy : ∃ x y : ℤ, s = x^2+y^2) : s = 1 ∨ s = 2 ∨ s = 4 := by
  sorry

theorem count_lower {n : ℕ} (hn : 2 ≤ n) : n ≤ triangleCount n := by
  sorry

theorem records_infinite : (Set.ofPred IsRecord).Infinite := by
  sorry

theorem nth_strictMono : StrictMono (Nat.nth IsRecord) := by
  sorry

theorem nth_record (j : ℕ) : IsRecord (Nat.nth IsRecord j) := by
  sorry

theorem nth_rank (j : ℕ) : priorRecordCount (Nat.nth IsRecord j) = j := by
  sorry

theorem nth_inverse {n : ℕ} (h : IsRecord n) :
    Nat.nth IsRecord (priorRecordCount n) = n := by
  sorry

theorem indexed_iff : RecordConjectures ↔
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
  sorry

end LatticeTriangles

namespace OMA.R_oeis_a372916_R1

theorem grid_eq_ray (n : ℕ) : triangleCount n = A372916Box.rayCount n := by
  sorry

theorem grid_records (i : ℕ) (hi : i ≤ 105) :
    IsRecord i ↔ i ∈ A372916Box.recordList := by
  sorry

theorem grid_rank (i : ℕ) (hi : i ≤ 106) :
    priorRecordCount i = ((Finset.range i).filter (· ∈ A372916Box.recordList)).card := by
  sorry

theorem fifth : Nat.nth IsRecord 4 = 5 := by
  sorry

theorem thirty_second : Nat.nth IsRecord 31 = 105 := by
  sorry

theorem past_prefix {j : ℕ} : 32 ≤ j ↔ 106 ≤ Nat.nth IsRecord j := by
  sorry

theorem tail_iff : RecordConjectures ↔ ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by
  sorry

theorem from_comparison (h : H2) : RecordConjectures := by
  sorry

end OMA.R_oeis_a372916_R1

namespace OMA.R_oeis_a372916_R1_H2_R1

theorem scale_gain (b s v u k A B x y : ℝ)
    (hs : 0 ≤ s) (hu : 0 < u) (hB : 0 < B) (hx : 0 ≤ x)
    (hcost : 53*s*u*B ≤ 50*k^2*A) (hcomp : x*A*s ≤ y*B*u) :
    53*(b*s*v)^2*x ≤ 50*(b*k*v)^2*y := by
  sorry

theorem compare_counts (n m x y t r : ℝ)
    (hn : 0 < n) (hm : m ≤ n) (hn' : 5000000 ≤ n)
    (hx : 9/10 ≤ x)
    (h₁ : |2*t - n^2*x| ≤ (max 5000000 n)^2/40)
    (h₂ : |2*r - m^2*y| ≤ (max 5000000 m)^2/40)
    (hgain : 53*n^2*x ≤ 50*m^2*y) : t < r := by
  sorry

theorem finite_strict (h₁ : H1) (h₂ : H2)
    (n : ℕ) (hn : 106 ≤ n) (h : n ≤ 5000000) (hd : ¬ 6 ∣ n) : Earlier n := by
  sorry

end OMA.R_oeis_a372916_R1_H2_R1

namespace LatticeTriangles

open OMA.R_oeis_a372916_R1_H2_R1

theorem strict_transfer (h : StrictComparison) : OMA.R_oeis_a372916_R1.H2 := by
  sorry

theorem original_of_strict (h : StrictComparison) : RecordConjectures := by
  sorry

theorem indexed_of_strict (h : StrictComparison) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
  sorry

theorem strict_conditional (h₁ : H1) (h₂ : H2) (h₃ : H3) : StrictComparison := by
  sorry

theorem conditional_indexed (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
  sorry

end LatticeTriangles
