import hyper.Square188Base

namespace AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 6000000 in
theorem zero0 : term 0 = 0 := by
  decide +kernel

#print axioms zero0
end AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
