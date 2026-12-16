module

import AxiomaticGW.GKM.Fixtures.PlanePrimitivePairSix

set_option linter.privateModule false
namespace AxiomaticGWTest.GKM.PlanePrimitivePairSix
open AxiomaticGW AxiomaticGW.GKM

-- Both computations use the same ordered query, including its positive curve class.
example : BelorousskiPandharipande.planeQueryValue?
      ⟨2, ![1], [⟨.unit, 1⟩, ⟨.unit, 5⟩]⟩ = some (3 / 128) ∧
    GenusTwoPrimitivePair.highValue .plane 0 0 0 1 5 = 3 / 128 := by
  have h := PlanePrimitivePairSix.comparison 1
  rw [PlanePrimitivePairSix.frame] at h
  norm_num [PlanePrimitivePairSix.row, PlaneGenusTwoFewMarkingsReplay.values] at h
  exact h

end AxiomaticGWTest.GKM.PlanePrimitivePairSix
