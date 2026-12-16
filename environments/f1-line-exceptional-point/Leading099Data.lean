import graded.Square
import AxiomaticGW.GKM.Fixtures.F1InteriorSources

namespace AxiomaticGW.GKM.F1Interior
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

def signed99 : Fin 11 → ℚ :=
  ![0, 155/67392, 35/33696, 23/224640, -41/143208, 7/33696, 31/33696, 0, 101/11456640, 1/4160, -1/56160]

end AxiomaticGW.GKM.F1Interior
