module

public import GridSpec
public import IsoData
public import RayCount
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Int.ModEq

@[expose] public section
/-!
Adapted from para1lel's reduction, Apache-2.0. The conclusion names the
ray enumeration in RayData. We retain the coordinate argument and
reuse the determinant parametrization of RayCount for the full set equality. See NOTICE.
Source: https://github.com/lefttosolve2/open-math-agents/pull/297652
-/
namespace OMA.R_oeis_a372916_R1

open OMA.S_oeis_a372916

variable {n : ℕ}

private lemma sort_perm {l r : List ℕ} (h : l.Perm r) :
    l.mergeSort (· ≤ ·) = r.insertionSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) _ (List.pairwise_insertionSort _ _)
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.perm_insertionSort _ _).symm)
  have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; omega) (by simp; omega) l
  simpa using hp

private lemma flip_length (a b : GridPoint n) : squaredLength a b = squaredLength b a := by
  unfold squaredLength
  rw [← neg_sub (b.1.val : ℤ) (a.1.val : ℤ), ← neg_sub (b.2.val : ℤ) (a.2.val : ℤ),
    Int.natAbs_neg, Int.natAbs_neg]

private lemma flip (a b c : GridPoint n) :
    twiceArea a b c = twiceArea b a c ∧ triangleSignature a b c = triangleSignature b a c := by
  constructor
  · unfold twiceArea
    rw [← Int.natAbs_neg]
    congr 1
    ring
  · unfold triangleSignature
    rw [flip_length b a, sort_perm (List.Perm.refl _),
        sort_perm (List.Perm.cons _ (List.Perm.swap _ _ []))]

private lemma rotate (a b c : GridPoint n) :
    twiceArea a b c = twiceArea c a b ∧ triangleSignature a b c = triangleSignature c a b := by
  constructor
  · unfold twiceArea
    congr 1
    ring
  · unfold triangleSignature
    rw [flip_length c a, flip_length c b, sort_perm (List.Perm.refl _)]
    exact (sort_perm (List.perm_append_comm (l₁ := [squaredLength a c, squaredLength b c])
        (l₂ := [squaredLength a b]))).symm

private lemma gap (a b : ℕ) : ((a : ℤ) - b).natAbs = a.dist b := by
  rw [Nat.dist]
  omega

/-- Two of the three indices are extreme in each coordinate. Hence at
least one index can be moved to the origin of the positive quadrant by
translation and coordinate reflections. Absolute differences along the
opposite edge are unchanged by this operation. -/
private lemma anchored (a b c : GridPoint n)
    (he : (((a.1.val ≤ b.1.val ∧ a.1.val ≤ c.1.val) ∨
            (b.1.val ≤ a.1.val ∧ c.1.val ≤ a.1.val))) ∧
          (((a.2.val ≤ b.2.val ∧ a.2.val ≤ c.2.val) ∨
            (b.2.val ≤ a.2.val ∧ c.2.val ≤ a.2.val)))) :
    ∃ p q x y : ℕ, p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧
      twiceArea a b c = ((p : ℤ) * y - (q : ℤ) * x).natAbs ∧
      triangleSignature a b c =
        [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  let p := a.1.val.dist b.1.val
  let q := a.2.val.dist b.2.val
  let x := a.1.val.dist c.1.val
  let y := a.2.val.dist c.2.val
  refine ⟨p,q,x,y,?_,?_,?_,?_,?_,?_⟩
  · unfold p Nat.dist; omega
  · unfold q Nat.dist; omega
  · unfold x Nat.dist; omega
  · unfold y Nat.dist; omega
  · unfold twiceArea
    have hor : (((b.1.val : ℤ) - a.1.val = p ∧ (c.1.val : ℤ) - a.1.val = x) ∨
        ((b.1.val : ℤ) - a.1.val = -(p : ℤ) ∧ (c.1.val : ℤ) - a.1.val = -(x : ℤ))) := by
      unfold p x Nat.dist; omega
    have ver : (((b.2.val : ℤ) - a.2.val = q ∧ (c.2.val : ℤ) - a.2.val = y) ∨
        ((b.2.val : ℤ) - a.2.val = -(q : ℤ) ∧ (c.2.val : ℤ) - a.2.val = -(y : ℤ))) := by
      unfold q y Nat.dist; omega
    rcases hor with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases ver with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
      rw [h₁,h₂,h₃,h₄]
    all_goals first | (rw [← Int.natAbs_neg]; congr 1; ring1) | (congr 1; ring1)
  · have h₁ : b.1.val.dist c.1.val = p.dist x := by unfold p x Nat.dist; omega
    have h₂ : b.2.val.dist c.2.val = q.dist y := by unfold q y Nat.dist; omega
    unfold triangleSignature squaredLength
    simp only [gap,h₁,h₂]
    exact sort_perm (List.Perm.refl _)

private lemma oriented (a b c : GridPoint n) (hn : 0 < n) (ha : twiceArea a b c = 2*n) :
    ∃ p q x y : ℕ, 0 < p ∧ p ≤ n ∧ q ≤ n ∧ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n ∧
      triangleSignature a b c =
        [p^2+q^2,x^2+y^2,(p.dist x)^2+(q.dist y)^2].insertionSort (· ≤ ·) := by
  let extreme (a b c : GridPoint n) :=
    ((a.1.val ≤ b.1.val ∧ a.1.val ≤ c.1.val) ∨ (b.1.val ≤ a.1.val ∧ c.1.val ≤ a.1.val)) ∧
    ((a.2.val ≤ b.2.val ∧ a.2.val ≤ c.2.val) ∨ (b.2.val ≤ a.2.val ∧ c.2.val ≤ a.2.val))
  have pick : ∃ i j k : GridPoint n, extreme i j k ∧ twiceArea i j k = 2*n ∧
      triangleSignature a b c = triangleSignature i j k := by
    have h : extreme a b c ∨ extreme b a c ∨ extreme c a b := by unfold extreme; omega
    rcases h with h | h | h
    · exact ⟨a,b,c,h,ha,rfl⟩
    · exact ⟨b,a,c,h,(flip a b c).1.symm.trans ha, (flip a b c).2⟩
    exact ⟨c,a,b,h,(rotate a b c).1.symm.trans ha, (rotate a b c).2⟩
  obtain ⟨i,j,k,h,ha',hs⟩ := pick
  obtain ⟨p,q,x,y,hp,hq,hx,hy,he,hs'⟩ := anchored i j k h
  rw [he, Int.natAbs_eq_iff] at ha'
  rcases ha' with hpos | hneg
  · have eq : p*y = q*x+2*n := by exact_mod_cast (sub_eq_iff_eq_add'.mp hpos)
    exact ⟨p,q,x,y,Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega),
      hp,hq,hx,hy,eq,hs.trans hs'⟩
  have eq : x*q = y*p+2*n := by
    have h : (q : ℤ)*x = p*y + ↑(2*n) := by linarith
    rw [mul_comm x, mul_comm y]
    exact_mod_cast h
  refine ⟨x,y,p,q,Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega),
    hx,hy,hp,hq,eq,?_⟩
  rw [hs,hs',Nat.dist_comm x p,Nat.dist_comm y q]
  exact (sort_perm (List.Perm.refl _)).symm.trans (sort_perm (List.Perm.swap _ _ _))

/-- No geometric overcount: equality of sorted squared-length triples
removes all duplications, even rotations not preserving the lattice. -/
theorem classes_eq_ray (n : ℕ) : LatticeTriangles.classes n = (A372916Box.raw n).toFinset := by
  ext l
  rw [A372916Box.mem_raw, LatticeTriangles.classes]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨hn,ha⟩,rfl⟩
    exact oriented a b c hn ha
  rintro ⟨p,q,x,y,hp,hpn,hqn,hxn,hyn,he,rfl⟩
  let a : GridPoint n := (0,0)
  let b : GridPoint n := (⟨p,by omega⟩,⟨q,by omega⟩)
  let c : GridPoint n := (⟨x,by omega⟩,⟨y,by omega⟩)
  refine ⟨(a,b,c),⟨by omega,?_⟩,?_⟩
  · simp only [a,b,c,twiceArea,Fin.val_zero,Nat.cast_zero,sub_zero]
    apply Int.natAbs_eq_iff.mpr
    left
    apply sub_eq_iff_eq_add'.mpr
    exact_mod_cast he
  · simp only [a,b,c,triangleSignature,squaredLength,Fin.val_zero,Nat.cast_zero,zero_sub,
      Int.natAbs_neg,Int.natAbs_natCast,gap]
    exact sort_perm (List.Perm.refl _)

theorem grid_eq_ray (n : ℕ) : triangleCount n = A372916Box.rayCount n := by
  rw [A372916Box.rayCount, ← classes_eq_ray]
  unfold triangleCount LatticeTriangles.classes
  apply congrArg Finset.card
  ext l
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

end OMA.R_oeis_a372916_R1
