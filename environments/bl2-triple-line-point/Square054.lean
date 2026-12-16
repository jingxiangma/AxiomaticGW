import marked.Square54G0
import marked.Square54G1
import marked.Square54G2
import marked.Square54G3
import marked.Square54G4
import marked.Square54G5
import marked.Square54G6
import marked.Square54G7
import marked.Square54G8
import marked.Square54G9

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def raw54 : Fin 10 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem parts54 (j : Fin 10) :
    graph ![0, 0, 3] (.point) 1 j = raw54 j := by
  fin_cases j
  · exact source54At0
  · exact source54At1
  · exact source54At2
  · exact source54At3
  · exact source54At4
  · exact source54At5
  · exact source54At6
  · exact source54At7
  · exact source54At8
  · exact source54At9

theorem ancestor54 : ancestorValueWith terminals (key 54) = 0 := by
  refine (leading ![0, 0, 3] (.point) 1).trans ?_
  simp only [parts54]
  decide +kernel

#print axioms ancestor54

end AxiomaticGW.BlowupTwoHigherNumbers
