import higher.Checked
import higher.Lower
import higher.Square079

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def terms79 : List (ℚ × Fin 175) :=
  [(1, 79), (1, 0), (1, 1), (1, 4), (1, 11), (-1, 13), (1, 14), (1, 16), (-1, 17), (1, 19)]

theorem singleton79 : queryValue? 0 (⟨2, ![1, 1, 1], [⟨.point, 3⟩]⟩ : SurfaceQuery X) = some (-1/240) := by
  have ht : oneMarkingTerms cal ![1, 1, 1] (.point) 3 0 =
      pairExpression key terms79 := by decide +kernel
  rw [mixed recurrence ![1, 1, 1] (by decide +kernel) (.point) 3 (by decide) terms79 ht]
  simp only [terms79, List.map_cons, List.map_nil, ancestor0, ancestor1, ancestor4, ancestor11, ancestor13, ancestor14, ancestor16, ancestor17, ancestor19, ancestor79]
  decide +kernel

#print axioms singleton79

end AxiomaticGW.BlowupTwoHigherNumbers
