import marked.Square79G0
import marked.Square79G1
import marked.Square79G2
import marked.Square79G3
import marked.Square79G4
import marked.Square79G5
import marked.Square79G6
import marked.Square79G7
import marked.Square79G8
import marked.Square79G9

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def raw79 : Fin 10 → ℚ :=
  ![-11/576, -11/576, 0, -1/96, -7/12, -1/3, 0, -1/4, -11/24, 3]

private theorem parts79 (j : Fin 10) :
    graph ![1, 1, 1] (.point) 1 j = raw79 j := by
  fin_cases j
  · exact source79At0
  · exact source79At1
  · exact source79At2
  · exact source79At3
  · exact source79At4
  · exact source79At5
  · exact source79At6
  · exact source79At7
  · exact source79At8
  · exact source79At9

theorem ancestor79 : ancestorValueWith terminals (key 79) = -119/5760 := by
  refine (leading ![1, 1, 1] (.point) 1).trans ?_
  simp only [parts79]
  decide +kernel

#print axioms ancestor79

end AxiomaticGW.BlowupTwoHigherNumbers
