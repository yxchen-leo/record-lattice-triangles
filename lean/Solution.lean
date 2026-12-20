module

public import RecordResults

@[expose] public section
namespace RecordTriangleClaim

theorem box {n a b x y : ℤ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ n) (hB : b ≤ n)
    (hd : |a*y-b*x| ≤ 2*n)
    (h₁ : x^2+y^2 ≤ a^2+b^2)
    (h₂ : (a-x)^2+(b-y)^2 ≤ a^2+b^2) :
    a-n ≤ x ∧ x ≤ n ∧ b-n ≤ y ∧ y ≤ n := by
  exact LatticeTriangles.box_of_longest hn ha hb hA hB hd h₁ h₂

theorem gram {s t r a b : ℤ}
    (hs : 0 < s) (ht : 0 < t) (hr : 0 ≤ r) (hrv : 2*r ≤ s) (hrw : 2*r ≤ t)
    (h : a^2*s + 2*a*b*r + b^2*t ≤ s) :
    a = 0 ∨ ((a = 1 ∨ a = -1) ∧ (b = 0 ∨ (b = -a ∧ t = 2*r))) := by
  exact LatticeTriangles.short_coefficients hs ht hr hrv hrw h

theorem initialTable (n : ℕ) (hn : n ≤ 105) :
    A372916Box.rayCount n = A372916Box.table[n]?.getD 0 := by
  exact A372916Box.initial_table n hn

theorem initialRecords (n : ℕ) (hn : n ≤ 105) :
    A372916Box.StrictRecord n ↔ n ∈ A372916Box.recordList := by
  exact A372916Box.initial_records n hn

theorem divisorReplacement : OMA.R_oeis_a372916_R1_H2_R1.H4 := by
  exact LatticeTriangles.arithmetic

theorem conditionalRecords (h₁ : OMA.R_oeis_a372916_R1_H2_R1.H1)
    (h₂ : OMA.R_oeis_a372916_R1_H2_R1.H2)
    (h₃ : OMA.R_oeis_a372916_R1_H2_R1.H3) :
    OMA.S_oeis_a372916.RecordConjectures := by
  exact LatticeTriangles.conditional h₁ h₂ h₃

end RecordTriangleClaim
