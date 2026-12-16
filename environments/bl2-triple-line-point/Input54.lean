import higher.Checked
import higher.Square054

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def terms54 : List (ℚ × Fin 175) :=
  [(1, 54)]

theorem singleton54 : queryValue? 0 (⟨2, ![0, 0, 3], [⟨.point, 3⟩]⟩ : SurfaceQuery X) = some (0) := by
  have ht : oneMarkingTerms cal ![0, 0, 3] (.point) 3 0 =
      pairExpression key terms54 := by decide +kernel
  rw [mixed recurrence ![0, 0, 3] (by decide +kernel) (.point) 3 (by decide) terms54 ht]
  simp only [terms54, List.map_cons, List.map_nil, ancestor54]
  decide +kernel

#print axioms singleton54

end AxiomaticGW.BlowupTwoHigherNumbers
