import assembly.Base
import assembly.Known
import leading.Leading099

namespace AxiomaticGW.GKM.F1Interior.Assembly
open SurfaceGenusTwo SurfaceGenusTwoPositiveSquare SurfaceGenusTwoPositiveDivisorPairs
open SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def terms99 : List (ℚ × Fin 149) :=
  [(1, 68), (1, 63), (1, 67), (-1, 25), (-1, 40), (-1, 12), (-2, 8), (1, 2)]

private theorem expand99 :
    properTails 99 = pairExpression key terms99 := by
  decide +kernel

theorem accepted99 : CheckedDescendant 0 (requests 99) (1/2880) := by
  apply CheckedDescendant.mixed
  rw [mixed_value 99 99 (by decide +kernel) terms99 expand99, leading99]
  simp only [terms99, List.map_cons, List.map_nil, tail2, tail8, tail12, tail25, tail40, tail63, tail67, tail68]
  decide +kernel

/-- Bind the result independently to the ordered external request. -/
theorem claim99 :
    CheckedDescendant 0 (⟨2, ![1, 1], [⟨.exceptional 0, 3⟩, ⟨.point, 0⟩]⟩ : SurfaceQuery X) (1/2880) := by
  rw [← show requests 99 = (⟨2, ![1, 1], [⟨.exceptional 0, 3⟩, ⟨.point, 0⟩]⟩ : SurfaceQuery X) by decide +kernel]
  exact accepted99

#print axioms claim99

private def terms106 : List (ℚ × Fin 149) :=
  [(1, 68), (1, 63), (1, 67), (-1, 25), (-1, 40), (-1, 12), (-2, 8), (1, 2)]

private theorem expand106 :
    properTails 106 = pairExpression key terms106 := by
  decide +kernel

theorem accepted106 : CheckedDescendant 0 (requests 106) (1/2880) := by
  apply CheckedDescendant.mixed
  rw [mixed_value 106 99 (by decide +kernel) terms106 expand106, leading99]
  simp only [terms106, List.map_cons, List.map_nil, tail2, tail8, tail12, tail25, tail40, tail63, tail67, tail68]
  decide +kernel

/-- Bind the result independently to the ordered external request. -/
theorem claim106 :
    CheckedDescendant 0 (⟨2, ![1, 1], [⟨.point, 0⟩, ⟨.exceptional 0, 3⟩]⟩ : SurfaceQuery X) (1/2880) := by
  rw [← show requests 106 = (⟨2, ![1, 1], [⟨.point, 0⟩, ⟨.exceptional 0, 3⟩]⟩ : SurfaceQuery X) by decide +kernel]
  exact accepted106

#print axioms claim106

end AxiomaticGW.GKM.F1Interior.Assembly
