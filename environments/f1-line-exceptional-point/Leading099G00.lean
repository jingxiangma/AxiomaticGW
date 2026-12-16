import leading.Leading099Data

namespace AxiomaticGW.GKM.F1Interior
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 6000000 in
-- Evaluate only this signed source, retaining the original marking order.
theorem graph99At0 : Graded.leadingPart (CertifiedComponents.bounded X) 99 (by decide) 0 = signed99 0 := by
  decide +kernel

#print axioms graph99At0

end AxiomaticGW.GKM.F1Interior
