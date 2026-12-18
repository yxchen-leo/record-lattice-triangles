import AssembleRecords
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace OMA.R_oeis_a372916_R1_H2_R1

-- Count primitive directions in index 2n lattices, correcting for
-- rotations above 5 or 13. When D exhausts the split part there
-- are no further rotations. H is the lattice term and the number
-- of isosceles classes is bounded by the number of divisors of n^2.
def H1 : Prop :=
  let T : ℕ → ℕ := fun n : ℕ =>
      (((List.range n).flatMap fun i =>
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
            else none).toFinset : Finset (List ℕ)).card
  let clean := fun n : ℕ => ∀ p ∈ n.primeFactors, p%4 ≠ 1
  let D := fun n : ℕ => if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
  let J := fun p r : ℕ =>
    (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
      Nat.Coprime z.1 z.2 ∧
      (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
       else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
  let C := fun p n : ℕ => ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
  let U := fun n : ℕ => C 1 n - if D n = 1 then 0 else C (D n) n
  let H := fun n : ℕ => ∑ g ∈ (2*n).divisors.filter clean, 2*n/g
  ∀ n : ℕ, 3 ≤ n →
    2*T n + H n ≤ U n + 1 + (n^2).divisors.card ∧
    (clean (n / D n) → U n + 1 ≤ 2*T n + H n)

-- Finite sieve of coprime points in three polygons, using only divisor
-- sums and rational-prime data. No triangle enumeration in this step.
def H2 : Prop :=
  let clean := fun n : ℕ => ∀ p ∈ n.primeFactors, p%4 ≠ 1
  let D := fun n : ℕ => if 5 ∣ n then 5 else if 13 ∣ n then 13 else 1
  let J := fun p r : ℕ =>
    (((Finset.Icc 1 r) ×ˢ (Finset.range (r+1))).filter fun z =>
      Nat.Coprime z.1 z.2 ∧
      (p = 1 ∨ if p = 5 then max (2*z.1+z.2) (z.1+2*z.2) ≤ r
       else max (3*z.1+2*z.2) (2*z.1+3*z.2) ≤ r)).card
  let C := fun p n : ℕ => ∑ g ∈ (2*n/p).divisors, g * J p (n/g)
  let U := fun n : ℕ => C 1 n - if D n = 1 then 0 else C (D n) n
  let H := fun n : ℕ => ∑ g ∈ (2*n).divisors.filter clean, 2*n/g
  ∀ n : ℕ, 106 ≤ n → n ≤ 5000000 → ¬ 6 ∣ n →
    ∃ m : ℕ, 3 ≤ m ∧ m < n ∧ 6 ∣ m ∧ clean (m / D m) ∧
      U n + (n^2).divisors.card + H m < U m + H n

-- Uniform main term for twice the number of classes. One may take
-- w n = sigma_{-1}((2n)_0) G(split(2n)) / zeta(2) with G the averaged
-- area factor. Error 1/40 follows by the lattice discrepancy bound.
-- The second inequality controls replacing s by a multiple of u.
def H3 : Prop :=
  let T : ℕ → ℕ := fun n : ℕ =>
      (((List.range n).flatMap fun i =>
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
            else none).toFinset : Finset (List ℕ)).card
  let S := fun n : ℕ => ∑ d ∈ (2*n).divisors, d
  ∃ w : ℕ → ℝ,
    (∀ n : ℕ, 3 ≤ n → 9/10 ≤ w n ∧
      |(2:ℝ)*T n - (n:ℝ)^2*w n| ≤ (max 5000000 (n:ℝ))^2/40) ∧
    ∀ b s v u k : ℕ, 0 < b → 0 < s → 0 < v → 0 < k →
      u ∈ ([2,3,4,6,8,16] : List ℕ) → u ∣ k → Nat.Coprime u (b*s*v) →
      w (b*s*v) * S (b*u) * s ≤ w (b*k*v) * S (b*s) * u

-- A divisor certificate. Use a prime factor >= 37 if one exists.
-- Otherwise cover the smooth integers by a finite divisibility tree,
-- where q=b*s is an initial divisor, n=q*v and k=u*floor(s/u).
def H4 : Prop :=
  let S := fun n : ℕ => ∑ d ∈ (2*n).divisors, d
  ∀ n : ℕ, 5000000 ≤ n → ¬ 6 ∣ n →
    ∃ b s v u k : ℕ, n = b*s*v ∧ 0 < b ∧ 0 < s ∧ 0 < v ∧ 0 < k ∧ k < s ∧
      u ∈ ([2,3,4,6,8,16] : List ℕ) ∧ u ∣ k ∧ Nat.Coprime u n ∧
      6 ∣ b*k*v ∧ 0 < S (b*s) ∧ 53*s*u*S (b*s) ≤ 50*k^2*S (b*u)


end OMA.R_oeis_a372916_R1_H2_R1
