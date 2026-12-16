import marked.Input54

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def questions : Fin 1 → SurfaceQuery X := ![⟨2, ![0, 0, 3], [⟨.point, 3⟩]⟩]
private def numbers : Fin 1 → ℚ := ![0]

private theorem inputs (j : Fin 1) : queryValue? 0 (questions j) = some (numbers j) := by
  fin_cases j
  · exact singleton54

theorem row4 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  exact .mixed singleton54

#print axioms row4

theorem row30 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.unit, 0⟩, ⟨.point, 4⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row30

theorem row31 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.unit, 1⟩, ⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row31

theorem row56 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.hyperplane, 0⟩, ⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row56

theorem row81 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.exceptional 0, 0⟩, ⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row81

theorem row106 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.exceptional 1, 0⟩, ⟨.point, 3⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row106

theorem row113 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.point, 3⟩, ⟨.unit, 1⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row113

theorem row114 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.point, 4⟩, ⟨.unit, 0⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row114

theorem row118 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.point, 3⟩, ⟨.hyperplane, 0⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row118

theorem row122 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.point, 3⟩, ⟨.exceptional 0, 0⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row122

theorem row126 : CheckedDescendant 0 (⟨2, ![0, 0, 3], [⟨.point, 3⟩, ⟨.exceptional 1, 0⟩]⟩ : SurfaceQuery .blowupTwo) (0) := by
  apply markedPairValueWith?_checked 0 (singletonTable?_sound inputs)
  decide +kernel

#print axioms row126

end AxiomaticGW.BlowupTwoHigherNumbers
