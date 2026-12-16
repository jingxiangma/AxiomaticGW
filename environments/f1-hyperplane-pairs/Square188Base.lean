import AxiomaticGW.GKM.Fixtures.F1InteriorGraded
import components.X1K33eaebf39b58Degree4

/-! # Signed hyperplane square at original ancestor 188

Each kernel check treats a single signed source, retaining the fundamental
correction at zero and all ten boundary graphs. -/

namespace AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

def backend : CertifiedComponents X :=
  AxiomaticGW.PairComponents.X1K33eaebf39b58.stage4

def term (g : Fin 11) : ℚ :=
  Graded.leadingPart backend 188 (by decide) g

end AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
