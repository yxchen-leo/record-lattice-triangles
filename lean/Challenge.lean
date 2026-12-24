module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Strict records of lattice triangles

For positive n count unordered triangles of area n with integer vertices in
[0,n] × [0,n], up to Euclidean congruence including reflection. The signature
is the sorted triple of squared side lengths. The index 0 counts as the
first strict record. Positions in Nat.nth are zero-based.

The question is due to Felix Huber (OEIS A372916 for counts A372915).
The stronger comparison rules out every new record off the multiples of
six from 106 onward. It gives an earlier positive multiple with a strictly
larger count. The other main results identify the only record coprime to
six, prove infinitude and give the exact isosceles correction.

The grid and prefix definitions adapt the public work of AlfredMelson
and para1lel. See NOTICE and UPSTREAM-NOTICE.txt for provenance.
-/

@[expose] public section

namespace OMA.S_oeis_a372916

/-- A lattice point in the closed square of side length n, including the origin. -/
abbrev GridPoint (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- Absolute determinant of two edge vectors. Each orientation gives twice the unsigned area. -/
def twiceArea {n : ℕ} (a b c : GridPoint n) : ℕ :=
  Int.natAbs
    (((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) -
      ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val))

/-- Squared Euclidean distance, computed with signed coordinate differences. -/
def squaredLength {n : ℕ} (a b : GridPoint n) : ℕ :=
  Int.natAbs ((a.1.val : ℤ) - b.1.val) ^ 2 +
    Int.natAbs ((a.2.val : ℤ) - b.2.val) ^ 2

/-- The sorted list of the three squared lengths, with repetitions retained. -/
def triangleSignature {n : ℕ} (a b c : GridPoint n) : List ℕ :=
  [squaredLength a b, squaredLength a c, squaredLength b c].mergeSort (· ≤ ·)

/-- Number of distinct side signatures of positive-area triangles of area n. It is zero at n = 0. -/
def triangleCount (n : ℕ) : ℕ :=
  let triples : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
  ((triples.filter fun (a, b, c) => 0 < n ∧ twiceArea a b c = 2 * n).image
    fun (a, b, c) => triangleSignature a b c).card

/-- An index is a record if its count exceeds all earlier counts. This includes 0. -/
def IsRecord (n : ℕ) : Prop :=
  ∀ j < n, triangleCount j < triangleCount n

/-- Number of strict records with index strictly below n. -/
noncomputable def priorRecordCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter IsRecord).card

/-- Both assertions about record indices. Ranks count earlier records and start at zero. -/
def RecordConjectures : Prop :=
    IsRecord 5 ∧ priorRecordCount 5 = 4 ∧
      (∀ n, IsRecord n → ((¬ 2 ∣ n ∧ ¬ 3 ∣ n) ↔ n = 5)) ∧
      (∀ n, IsRecord n → 32 ≤ priorRecordCount n → 6 ∣ n)

/-- The strict comparison of the paper, stated directly on the grid. -/
def StrictComparison : Prop :=
  ∀ n, 106 ≤ n → ¬ 6 ∣ n →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 6 ∣ m ∧ triangleCount n < triangleCount m

end OMA.S_oeis_a372916

open scoped Classical
open OMA.S_oeis_a372916

namespace LatticeTriangles

theorem strict_comparison : StrictComparison := by
  sorry

theorem record_conjectures : RecordConjectures := by
  sorry

theorem record_tail : ∀ i, 106 ≤ i → IsRecord i → 6 ∣ i := by
  sorry

theorem indexed_records :
    Nat.nth IsRecord 4 = 5 ∧
    (∀ j, (Nat.nth IsRecord j).Coprime 6 ↔ j = 4) ∧
    (∀ j, 32 ≤ j → 6 ∣ Nat.nth IsRecord j) := by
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

namespace A372916Box

/-- The claimed complete list of strict record indices from 0 through 105, inclusive. -/
def recordList : List ℕ :=
  [0,2,3,4,5,6,8,9,10,12,14,15,16,18,21,24,27,28,30,33,36,42,48,54,60,63,66,72,84,90,96,105]

end A372916Box

namespace OMA.R_oeis_a372916_R1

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

end OMA.R_oeis_a372916_R1

namespace RecordTriangleClaim

open OMA.S_oeis_a372916

/-- Count isosceles classes in the grid without reference to any reduction. -/
theorem isoscelesFormula (n : ℕ) (hn : 0 < n) :
    let vertices : Finset (GridPoint n × GridPoint n × GridPoint n) := Finset.univ
    let shapes := (vertices.filter fun s => 0 < n ∧ twiceArea s.1 s.2.1 s.2.2 = 2*n).image
      fun s => triangleSignature s.1 s.2.1 s.2.2
    (shapes.filter fun s => ¬ s.Nodup).card + 1 =
      ∏ p ∈ n.primeFactors,
        if p % 4 = 3 then n.factorization p + 1 else 2 * n.factorization p + 1 := by
  sorry

end RecordTriangleClaim
end
