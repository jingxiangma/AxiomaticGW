module

import AxiomaticGW.GKM.Fixtures.F1ExceptionalHyperplanePairs

set_option linter.privateModule false
namespace AxiomaticGWTest.GKM.F1ExceptionalHyperplanePairs
open AxiomaticGW SurfaceGenusTwo GKM.F1ExceptionalHyperplanePairs

-- On nE the curve term vanishes, but the divisor equation still needs the lowered point singleton.
-- A lookup supported at that exact query detects a lost cup term, class, or marking power.
example (j : Bool × Bool) :
    let n : ℕ := if j.1 then 4 else 3
    let lowered : SurfaceQuery .hirzebruchOne := ⟨2, ![n, 0], [⟨.point, n⟩]⟩
    divisorPairValueWith? (fun q ↦ if q = lowered then some 1 else none) (request j) = some 1 := by
  obtain ⟨h, l⟩ := j
  cases h <;> cases l <;> decide +kernel

end AxiomaticGWTest.GKM.F1ExceptionalHyperplanePairs
