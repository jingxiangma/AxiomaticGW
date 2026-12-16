import higher.Base

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem source54At0 : graph ![0, 0, 3] (.point) 1 0 = (0) := by
  decide +kernel

#print axioms source54At0

end AxiomaticGW.BlowupTwoHigherNumbers
