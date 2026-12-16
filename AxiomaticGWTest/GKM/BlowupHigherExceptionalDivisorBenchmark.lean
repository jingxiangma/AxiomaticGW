module

import AxiomaticGW.GKM.Fixtures.BlowupHigherExceptionalDivisorBenchmark
import AxiomaticGW.GKM.Fixtures.BlowupTwoHigherExceptionalDivisorReplay

set_option linter.privateModule false
namespace AxiomaticGWTest.GKM.BlowupHigherExceptionalDivisorBenchmark
open AxiomaticGW SurfaceGenusTwo BlowupTwoHigherExceptionalDivisorPairs

-- A unit-valued test singleton distinguishes H² = pt from Eᵢ² = -pt even when the
-- geometric point descendant vanishes. It also checks the lowered power and full class.
example (j : Fin 13 × Bool) :
    let (a, b, D) := entries j.1
    let lowered : SurfaceQuery .blowupTwo := ⟨2, ![a, b, 0], [⟨.point, a + b⟩]⟩
    divisorPairValueWith? (fun q ↦ if q = lowered then some 1 else none) (request j) =
      some (if D = .hyperplane then 1 else -1) := by
  revert j
  decide +kernel

-- Both orders of every ordinary request occur in the native archive, with the same value.
open AxiomaticGW.GKM.BlowupTwoHigherExceptionalDivisorReplay in
example (j : Fin 13 × Bool) :
    request j ∈ Finset.univ.image requests ∧
      exceptionalDivisorPair? (request j) = some (values (row j)) := by
  constructor
  · rw [native_frame]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  · simpa only [binding j] using ordinary_replay (row j)

end AxiomaticGWTest.GKM.BlowupHigherExceptionalDivisorBenchmark
