module

public import RayWalk
public import Std.Data.HashSet.Lemmas
public import GridIdentity

/-!
# From the executable determinant walk to every column of the table

The hash set stores the sorted triples themselves. Its membership and
duplicate-freedom lemmas suffice for the proof; a hash collision cannot
identify two different triples.
-/

@[expose] public section
namespace LatticeTriangles.Enumeration

open OMA.S_oeis_a372916 OMA.R_oeis_a372916_R1 A372916Box
open OMA.R_oeis_a372916_R1_H2_R1 Weight
set_option autoImplicit false

variable {inv : ℕ → ℕ → ℤ} {n : ℕ} {l : List ℕ}

def sides (p q x y : ℕ) : List ℕ :=
  [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·)

def band (inv : ℕ → ℕ → ℤ) (n i : ℕ) : List (List ℕ) :=
  (List.range (n+1)).flatMap fun q =>
    (ray inv n (i+1) q).map fun z => sides (i+1) q z.1 z.2

/-- Insert each band immediately. The output order of the set is immaterial. -/
def signatures (inv : ℕ → ℕ → ℤ) (n : ℕ) : List (List ℕ) :=
  ((List.range n).foldl (fun s i => s.insertMany (band inv n i))
    (∅ : Std.HashSet (List ℕ))).toList

theorem fold_mem (f : ℕ → List (List ℕ)) (is : List ℕ) (s : Std.HashSet (List ℕ)) :
    l ∈ is.foldl (fun t i => t.insertMany (f i)) s ↔ l ∈ s ∨ ∃ i ∈ is, l ∈ f i := by
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.mem_insertMany_list, List.contains_iff_mem,
      List.mem_cons]
    aesop

theorem signatures_nodup (inv : ℕ → ℕ → ℤ) (n : ℕ) :
    (signatures inv n).Nodup := by
  unfold signatures
  apply List.nodup_iff_pairwise_ne.mpr
  refine Std.HashSet.distinct_toList.imp ?_
  rintro a b h rfl
  simp at h

theorem signatures_exact (hi : ValidInverse inv) (n : ℕ) :
    (signatures inv n).toFinset = classes n := by
  ext l
  rw [List.mem_toFinset, classes_eq_ray, A372916Box.mem_raw]
  simp only [signatures, Std.HashSet.mem_toList, fold_mem, Std.HashSet.not_mem_empty, false_or,
    List.mem_range, band, List.mem_flatMap, Nat.lt_succ_iff, List.mem_map, Prod.exists,
    ray_correct hi (Nat.succ_pos _)]
  constructor
  · rintro ⟨i,hi,q,hq,x,y,⟨hx,hy,he⟩,rfl⟩
    exact ⟨i+1,q,x,y,Nat.succ_pos _,hi,hq,hx,hy,he,rfl⟩
  · rintro ⟨(_|i),q,x,y,hp,hpn,hq,hx,hy,he,hl⟩
    · omega
    · exact ⟨i,hpn,q,hq,x,y,⟨hx,hy,he⟩,hl.symm⟩

theorem count_correct (hi : ValidInverse inv) (n : ℕ) :
    (signatures inv n).length = triangleCount n := by
  rw [← List.toFinset_card_of_nodup (signatures_nodup inv n), signatures_exact hi, grid_card]

def tie : List ℕ → Bool
  | [a,b,c] => a == b || b == c
  | _ => false

theorem tie_iff (hl : l ∈ classes n) : tie l = true ↔ ¬l.Nodup := by
  obtain ⟨a,b,c,rfl,_,_,h⟩ := Marks.class_list hl
  simp [tie, h.ne]
  tauto

theorem iso_correct (hi : ValidInverse inv) (n : ℕ) :
    (signatures inv n).countP tie = (isosceles n).card := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((signatures_nodup inv n).filter tie), List.toFinset_filter, signatures_exact hi, isosceles]
  exact congrArg Finset.card (Finset.filter_congr fun _ hl => tie_iff hl)

/-- The lattice column H, evaluated in the form used in lattice_count.py. -/
def lattice (n : ℕ) : ℕ :=
  let s := splitPart (2*n)
  (∑ d ∈ (2*n/s).divisors, d) * s

theorem lattice_correct (hn : 0 < n) : lattice n = H n := by
  have he := (H_formula hn).2
  rw [mass_sum] at he
  have ht : 0 < 2*n := by omega
  have hq : 2*n / splitPart (2*n) = core (2*n) := by
    exact Nat.div_eq_of_eq_mul_right (split_pos ht) (parts ht).symm
  simp only [lattice, hq]
  rw [mul_comm]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_sum]
  exact he.symm

/-- Column order of counts-1-666.csv. Starting with determinant
signatures avoids any appeal to the optimized rotation program. -/
def row (inv : ℕ → ℕ → ℤ) (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let l := signatures inv n
  let i := l.countP tie
  let t := l.length
  let o := 2*t-i
  let h := lattice n
  (n,o+h-1,h,i,o,t)

theorem row_correct (hi : ValidInverse inv) (hn : 0 < n) :
    row inv n = (n, adjusted n, H n, (isosceles n).card, oriented n, triangleCount n) := by
  have ho : 2*triangleCount n - (isosceles n).card = oriented n := by
    rw [← exact_orientation, Nat.add_sub_cancel]
  simp only [row, iso_correct hi, count_correct hi, lattice_correct hn, ho, adjusted]

theorem marked_one : (Marks.labels 1).card = 2 := by
  decide +kernel

theorem marked_two : (Marks.labels 2).card = 8 := by
  decide +kernel

theorem initial_rows :
    row bezout 1 = (1,2,3,0,0,0) ∧ row bezout 2 = (2,8,7,2,2,2) := by
  rw [row_correct bezout_valid (by decide), row_correct bezout_valid (by decide)]
  have h₁ : triangleCount 1 = 0 ∧ triangleCount 2 = 2 := by
    rw [grid_eq_ray, grid_eq_ray, rayCount, rayCount, all_sizes (by decide), all_sizes (by decide)]
    decide +kernel
  have h₂ : (isosceles 1).card + 1 = 1 ∧ (isosceles 2).card + 1 = 3 := by
    rw [iso_product (by decide), iso_product (by decide)]
    decide +kernel
  have h₃ : H 1 = 3 ∧ H 2 = 7 := by decide +kernel
  have ho₁ := exact_orientation 1
  have ho₂ := exact_orientation 2
  simp only [Prod.mk.injEq, adjusted, true_and]
  repeat' constructor <;> omega

/-- The geometric identity was originally needed from n = 3 on.
Kernel reduction of the two initial marked sets closes the remaining rows. -/
theorem adjusted_all (hn : 0 < n) : adjusted n = (Marks.labels n).card := by
  rcases lt_or_ge n 3 with hs | hs
  · obtain ⟨h₁,h₂⟩ := initial_rows
    rw [row_correct bezout_valid (by decide)] at h₁ h₂
    interval_cases n
    · rw [marked_one]
      exact congrArg (fun r => r.2.1) h₁
    · rw [marked_two]
      exact congrArg (fun r => r.2.1) h₂
  · exact Marks.adjusted_labels hs

theorem row_labels (hi : ValidInverse inv) (hn : 0 < n) :
    row inv n = (n, (Marks.labels n).card, (Marks.freeLabels (2*n)).card,
      (isosceles n).card, (Marks.orientedLabels n).card, (classes n).card) := by
  rw [row_correct hi hn, adjusted_all hn, Marks.free_correction hn,
    Marks.card_orientedLabels, grid_card]

/-- The marked column is also the analytic expansion with the actual
Gaussian directions. -/
theorem row_expansion (hi : ValidInverse inv) (hn : 0 < n) :
    ((row inv n).2.1 : ℝ) = Inversion.expanded Marks.directions n := by
  rw [row_labels hi hn]
  exact Marks.marked_expansion hn

/-- The unsigned subtraction and final division in the reverse
reconstruction are exact on every positive row. -/
theorem recover (hn : 0 < n) :
    H n ≤ adjusted n + 1 ∧
    adjusted n + 1 - H n = oriented n ∧
    (oriented n + (isosceles n).card) % 2 = 0 ∧
    (oriented n + (isosceles n).card)/2 = triangleCount n := by
  have h := H_lower hn
  have ho := exact_orientation n
  unfold adjusted
  omega

end LatticeTriangles.Enumeration
