import higher.Calibration

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem coefficients1 (n : Fin 5) : step n ![0, 0, 1] := by
  unfold step
  fin_cases n <;> decide +kernel

#print axioms coefficients1

end AxiomaticGW.BlowupTwoHigherNumbers
