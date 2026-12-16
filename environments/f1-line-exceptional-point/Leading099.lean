import leading.Leading099G00
import leading.Leading099G01
import leading.Leading099G02
import leading.Leading099G03
import leading.Leading099G04
import leading.Leading099G05
import leading.Leading099G06
import leading.Leading099G07
import leading.Leading099G08
import leading.Leading099G09
import leading.Leading099G10

namespace AxiomaticGW.GKM.F1Interior
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

private theorem graph99 (g : Fin 11) :
    Graded.leadingPart (CertifiedComponents.bounded X) 99 (by decide) g = signed99 g := by
  fin_cases g
  · exact graph99At0
  · exact graph99At1
  · exact graph99At2
  · exact graph99At3
  · exact graph99At4
  · exact graph99At5
  · exact graph99At6
  · exact graph99At7
  · exact graph99At8
  · exact graph99At9
  · exact graph99At10

theorem leading99 : ordinary (leading 99) = 13/2880 := by
  rw [square_sum (CertifiedComponents.bounded X) 99 (by decide)]
  simp only [← Graded.leadingPart_eq, graph99]
  decide +kernel

#print axioms leading99

end AxiomaticGW.GKM.F1Interior
