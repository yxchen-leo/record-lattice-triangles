import DivResult
import RangeBridge
import RayTable
import LongEdge
import DirectionGram

namespace LatticeTriangles

open OMA.R_oeis_a372916_R1_H2_R1

/-- The earlier ray reduction's finite table, now proved entirely locally. -/
theorem finite_table : OMA.R_oeis_a372916_R1.H1 := by
  intro n _ hn
  exact A372916Box.initial_table n hn

/-- The general arithmetic step has no geometric hypotheses. -/
theorem arithmetic : H4 := LatticeDivisors.replacement

/-- Three open formalization tasks remain in this implication. -/
theorem comparison (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    OMA.R_oeis_a372916_R1.H2 :=
  main h₁ h₂ h₃ arithmetic

theorem conditional (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    OMA.S_oeis_a372916.RecordConjectures :=
  OMA.R_oeis_a372916_R1.assemble_records finite_table (comparison h₁ h₂ h₃)

end LatticeTriangles
