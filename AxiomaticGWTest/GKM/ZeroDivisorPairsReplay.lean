module

import AxiomaticGW.GKM.Fixtures.BlowupTwoZeroDivisorPairsReplay

set_option linter.privateModule false
namespace AxiomaticGWTest.GKM.ZeroDivisorPairsReplay
open AxiomaticGW AxiomaticGW.GKM F1ZeroDivisorPairs

-- A zero intersection and a zero cup correction remove all singleton inputs.
example : requests 4 =
    (⟨2, ![1, 1], [⟨.hyperplane, 4⟩, ⟨.exceptional 0, 0⟩]⟩ : SurfaceQuery .hirzebruchOne) ∧
    SurfaceGenusTwoBlowupDescendants.CheckedDescendant 0 (requests 4) 0 ∧
      equivariant 4 = 0 :=
  ⟨by decide +kernel, (values_zero 4) ▸ accepted 4, equivariant_zero 4⟩

end AxiomaticGWTest.GKM.ZeroDivisorPairsReplay

namespace AxiomaticGWTest.GKM.BlowupTwoZeroDivisorPairs
open AxiomaticGW AxiomaticGW.GKM AxiomaticGW.GKM.BlowupTwoZeroDivisorPairs

-- On the energy-four class 2E₁ + 2L the primary E₁ has zero intersection
-- and cupping it with the surviving hyperplane class also gives zero.
example : requests 126 =
    (⟨2, ![2, 0, 2], [⟨.hyperplane, 5⟩, ⟨.exceptional 0, 0⟩]⟩ : SurfaceQuery .blowupTwo) ∧
    ∀ pivot, SurfaceGenusTwo.divisorPairValue? pivot (requests 126) = some 0 := by
  exact ⟨by decide +kernel, fun pivot ↦ SurfaceGenusTwo.zeroDivisorPair?_original pivot _
    (frame 126).2⟩

end AxiomaticGWTest.GKM.BlowupTwoZeroDivisorPairs
