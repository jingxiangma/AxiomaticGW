import marked.Input79

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def questions : Fin 1 → SurfaceQuery X := ![⟨2, ![1, 1, 1], [⟨.point, 3⟩]⟩]
private def numbers : Fin 1 → ℚ := ![-1/240]

private theorem inputs (j : Fin 1) : queryValue? 0 (questions j) = some (numbers j) := by
  fin_cases j
  · exact singleton79

theorem row1535 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (-1/240) := by
  exact .mixed singleton79

#print axioms row1535

theorem row1561 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.unit, 0⟩, ⟨.point, 4⟩]⟩ : SurfaceQuery .blowupTwo) (-1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1561

theorem row1562 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.unit, 1⟩, ⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (-1/80) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1562

theorem row1585 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.hyperplane, 0⟩, ⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (-1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1585

theorem row1599 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 4⟩]⟩ : SurfaceQuery .blowupTwo) (1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1599

theorem row1603 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.exceptional 0, 4⟩, ⟨.exceptional 0, 0⟩]⟩ : SurfaceQuery .blowupTwo) (1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1603

theorem row1623 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.exceptional 1, 0⟩, ⟨.exceptional 1, 4⟩]⟩ : SurfaceQuery .blowupTwo) (1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1623

theorem row1627 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.exceptional 1, 4⟩, ⟨.exceptional 1, 0⟩]⟩ : SurfaceQuery .blowupTwo) (1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1627

theorem row1634 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.point, 3⟩, ⟨.unit, 1⟩]⟩ : SurfaceQuery .blowupTwo) (-1/80) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1634

theorem row1635 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.point, 4⟩, ⟨.unit, 0⟩]⟩ : SurfaceQuery .blowupTwo) (-1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1635

theorem row1639 : CheckedDescendant 0 (⟨2, ![1, 1, 1], [⟨.point, 3⟩, ⟨.hyperplane, 0⟩]⟩ : SurfaceQuery .blowupTwo) (-1/240) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row1639

end AxiomaticGW.BlowupTwoHigherNumbers
