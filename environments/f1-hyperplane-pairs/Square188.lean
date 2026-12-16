import hyper.Square188G00
import hyper.Square188G01
import hyper.Square188G02
import hyper.Square188G03
import hyper.Square188G04
import hyper.Square188G05
import hyper.Square188G06
import hyper.Square188G07
import hyper.Square188G08
import hyper.Square188G09
import hyper.Square188G10

namespace AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

/-- The original ancestor vanishes after the complete signed pullback. -/
theorem checked : ordinary (leading 188) = 0 := by
  rw [square_sum backend 188 (by decide)]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  rw [← Graded.leadingPart_eq]
  change term g = 0
  fin_cases g
  · exact zero0
  · exact zero1
  · exact zero2
  · exact zero3
  · exact zero4
  · exact zero5
  · exact zero6
  · exact zero7
  · exact zero8
  · exact zero9
  · exact zero10

#print axioms checked
end AxiomaticGW.GKM.F1Interior.HyperplanePairs.Square188
