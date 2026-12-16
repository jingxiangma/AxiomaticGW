module

import AxiomaticGW.GKM.Fixtures.BlowupRulingUnitPointBenchmark

set_option linter.privateModule false
namespace AxiomaticGWTest.GKM.BlowupShiftedPointBenchmark
open AxiomaticGW AxiomaticGW.GKM
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients BlowupTwoPositivePlaneEnergyTwoPairs

/-- For every newly counted row the exact ordered request, ordinary answer and field agree. -/
example (j : Fin 300) (h : j ∈ BlowupRulingUnitPointBenchmark.newRows) :
    CheckedDescendant 0 (requests j) (values j) ∧ equivariant j = (values j : Coefficient) ∧
      Specializes (equivariant j) (values j) :=
  ⟨BlowupRulingUnitPointBenchmark.accepted h, equivariant_eq_ordinary j, specializes j⟩

/-- The doubled strict line includes all hundred marked pairs, including both point orders. -/
example (j : Fin 100) :
    CheckedDescendant 0 (BlowupTwoDoubleLinePairs.requests j) (BlowupTwoDoubleLinePairs.values j) :=
  (BlowupTwoDoubleLinePairs.all_certified j).1

end AxiomaticGWTest.GKM.BlowupShiftedPointBenchmark
