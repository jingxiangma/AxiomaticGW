import higher.Base

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private theorem reuse {q : SurfaceAncestorKey X} {v : ℚ}
    (h : ancestorValueWith terminals q = v) {j : Fin 175} {z : ℚ}
    (hk : key j = q) (hv : v = z) : ancestorValueWith terminals (key j) = z := by
  rw [hk, h, hv]


theorem ancestor0 : ancestorValueWith terminals (key 0) = 49/5760 := by
  refine reuse (BlowupTwoRuling.tail_values 0 0) ?_ ?_ <;> decide +kernel

#print axioms ancestor0

theorem ancestor1 : ancestorValueWith terminals (key 1) = -1/960 := by
  refine reuse (BlowupTwoRuling.tail_values 0 1) ?_ ?_ <;> decide +kernel

#print axioms ancestor1

theorem ancestor4 : ancestorValueWith terminals (key 4) = 0 := by
  refine reuse (BlowupTwoRuling.tail_values 0 4) ?_ ?_ <;> decide +kernel

#print axioms ancestor4

theorem ancestor11 : ancestorValueWith terminals (key 11) = 0 := by
  refine reuse ((BlowupTwoExceptionalOneMarking.exceptional_ancestors base 1).2.1) ?_ ?_ <;> decide +kernel

#print axioms ancestor11

theorem ancestor13 : ancestorValueWith terminals (key 13) = -13/2880 := by
  refine reuse ((BlowupTwoExceptionalOneMarking.exceptional_ancestors base 1).2.2 1) ?_ ?_ <;> decide +kernel

#print axioms ancestor13

theorem ancestor14 : ancestorValueWith terminals (key 14) = 0 := by
  refine reuse (BlowupTwoRuling.tail_values 1 10) ?_ ?_ <;> decide +kernel

#print axioms ancestor14

theorem ancestor16 : ancestorValueWith terminals (key 16) = 0 := by
  refine reuse ((BlowupTwoExceptionalOneMarking.exceptional_ancestors base 0).2.1) ?_ ?_ <;> decide +kernel

#print axioms ancestor16

theorem ancestor17 : ancestorValueWith terminals (key 17) = -13/2880 := by
  refine reuse ((BlowupTwoExceptionalOneMarking.exceptional_ancestors base 0).2.2 0) ?_ ?_ <;> decide +kernel

#print axioms ancestor17

theorem ancestor19 : ancestorValueWith terminals (key 19) = 0 := by
  refine reuse (BlowupTwoRuling.tail_values 0 10) ?_ ?_ <;> decide +kernel

#print axioms ancestor19

end AxiomaticGW.BlowupTwoHigherNumbers
