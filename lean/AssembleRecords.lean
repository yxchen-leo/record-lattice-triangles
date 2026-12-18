import GridToRay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Adapted from para1lel's reduction, Apache-2.0. We name the conjunction of
record conjectures directly and use GridToRay for the enumeration theorem.
See NOTICE. Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
-/
namespace OMA.R_oeis_a372916_R1

open OMA.S_oeis_a372916

private def signatures : ℕ → Finset (List ℕ) := fun n : ℕ =>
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
          else none).toFinset : Finset (List ℕ))

private theorem count_eq (n : ℕ) : triangleCount n = (signatures n).card := grid_eq_ray n

private def table : List ℕ :=
  [0, 0, 2, 4, 9, 10, 25, 22, 38, 49, 56, 56,
   111, 71, 119, 141, 153, 126, 249, 166, 244, 299, 279, 244,
   463, 288, 361, 489, 517, 373, 677, 436, 626, 719, 620, 665,
   1078, 604, 811, 936, 1000, 749, 1444, 842, 1221, 1384, 1173, 1016,
   1871, 1261, 1393, 1597, 1566, 1259, 2328, 1566, 2145, 2065, 1790, 1596,
   2898, 1662, 2111, 3006, 2507, 2017, 3392, 2048, 2688, 3023, 3137, 2296,
   4471, 2388, 2920, 3583, 3497, 3387, 4409, 2842, 4027, 4462, 3575, 3160,
   6210, 3435, 4021, 4644, 5043, 3587, 6523, 4362, 5067, 5401, 4805, 4509,
   7511, 4242, 5985, 7088, 5980, 4602, 7510, 4838, 6512, 7986]

private def exceptions : Finset ℕ :=
  {0,2,3,4,5,6,8,9,10,12,14,15,16,18,21,24,27,28,30,33,36,42,48,54,60,63,66,
    72,84,90,96}

private lemma early (n : ℕ) (hn : n ≤ 5) : (signatures n).card = table[n]?.getD 0 := by
  interval_cases n <;> decide +kernel

private lemma table_check :
    (∀ i : Fin 106, i.val ∉ exceptions → i.val ≠ 105 →
      ∃ j : Fin 106, j.val < i.val ∧ (table[i.val]?.getD 0) ≤ (table[j.val]?.getD 0)) ∧
    (∀ i : Fin 106, i.val ∈ exceptions ∨ i.val = 105 →
      ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val = 5) ∧ exceptions.card = 31 := by
  decide +kernel

private lemma small (n : ℕ) (hn : n ≤ 5) : IsRecord n ↔ n ≠ 1 := by
  unfold IsRecord
  simp_rw [count_eq]
  constructor
  · intro h h₁
    subst n
    have hbad := h 0 (by decide)
    rw [early 0 (by decide),early 1 (by decide)] at hbad
    exact (by decide : ¬ (table[0]?.getD 0 < table[1]?.getD 0)) hbad
  intro h j hj
  rw [early j (by omega),early n hn]
  interval_cases n <;> interval_cases j <;> first | omega | decide

private lemma rank_five : priorRecordCount 5 = 4 := by
  classical
  have h : (Finset.range 5).filter IsRecord = {0,2,3,4} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    by_cases hi : i < 5
    · rw [small i (by omega)]
      omega
    omega
  unfold priorRecordCount
  rw [h]
  decide

/-- Verify the finite ray enumeration through the last exceptional record.
This task only involves pointwise finite cardinalities. -/
def H1 : Prop := ∀ n, 6 ≤ n → n ≤ 105 → (signatures n).card = table[n]?.getD 0

/-- Large-index comparison on primitive determinant rays. Construct a
strictly earlier multiple of six whose set of signatures is at least as
large. The multiple need not be the immediately preceding one. -/
def H2 : Prop := ∀ n, 106 ≤ n → ¬ 6 ∣ n →
  ∃ k : ℕ, 6*k < n ∧ (signatures n).card ≤ (signatures (6*k)).card

theorem assemble_records : H1 → H2 → RecordConjectures := by
  classical
  intro h₁ h₂
  have ht (i : ℕ) (hi : i ≤ 105) : triangleCount i = table[i]?.getD 0 := by
    rw [count_eq]
    rcases le_or_gt i 5 with h | h
    · exact early i h
    exact h₁ i h hi
  have hp (i : ℕ) (hi : i ≤ 105) (hr : IsRecord i) : i ∈ exceptions ∨ i = 105 := by
    by_contra! h
    obtain ⟨j,hj,hbad⟩ := table_check.1 ⟨i,by omega⟩ h.1 h.2
    have hlt := hr j hj
    rw [ht i hi, ht j (by omega)] at hlt
    exact hbad.not_gt hlt
  have large (i : ℕ) (hi : 106 ≤ i) (hr : IsRecord i) : 6 ∣ i := by
    by_contra h
    obtain ⟨k,hk,hbad⟩ := h₂ i hi h
    have hlt := hr _ hk
    rw [count_eq,count_eq] at hlt
    exact hbad.not_gt hlt
  refine ⟨(small 5 (by decide)).mpr (by decide),rank_five,?_,?_⟩
  · intro i hr
    constructor
    · rintro ⟨h₂',h₃'⟩
      rcases le_or_gt i 105 with h | h
      · exact table_check.2.1 ⟨i,by omega⟩ (hp i h hr) h₂' h₃'
      exact False.elim (h₂' (dvd_trans (by decide : 2 ∣ 6) (large i h hr)))
    rintro rfl
    decide
  intro i hr hrank
  apply large i _ hr
  by_contra! h
  have hs : (Finset.range i).filter IsRecord ⊆ exceptions := by
    intro j hj
    obtain ⟨hji,hjr⟩ := Finset.mem_filter.mp hj
    have hji' := Finset.mem_range.mp hji
    exact (hp j (by omega) hjr).resolve_right (by omega)
  have hc : priorRecordCount i ≤ 31 := table_check.2.2 ▸ Finset.card_le_card hs
  omega

end OMA.R_oeis_a372916_R1
