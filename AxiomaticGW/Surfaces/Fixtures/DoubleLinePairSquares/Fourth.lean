/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Third

/-! # Cotangent degree 4 in the two-marked squares of twice the strict line -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
open GenusTwoSecondUnitPairs.TwoBlowupComponents
open BlowupTwoDoubleLine (curve)

namespace Fourth

/-- At the preceding cotangent degree, an off-dimension terminal contributes zero
before another boundary recursion is opened. -/
abbrev previous := Third.backend.withVirtualDimension

/-- Full marked vertices in class zero, L or 2L used by the original square equations. -/
def key (j : Fin 6) : SurfaceAncestorKey X :=
  (#[componentKey 1 curve [u₀, h₀, h₁, ⟨.unit, 3⟩],
    componentKey 1 curve [u₀, a₀, a₁, ⟨.unit, 3⟩],
    componentKey 1 curve [u₀, b₀, b₁, ⟨.unit, 3⟩],
    componentKey 1 curve [h₀, h₀, u₁, ⟨.unit, 3⟩],
    componentKey 1 curve [a₀, a₀, u₁, ⟨.unit, 3⟩],
    componentKey 1 curve [b₀, b₀, u₁, ⟨.unit, 3⟩]] :
    Array (SurfaceAncestorKey X))[j.val]'j.isLt

/-- Source values for these rational and elliptic vertices, in the same order. -/
def values (j : Fin 6) : ℚ :=
  (#[1/8, 1/8, 1/8, 1/8, 1/8, 1/8] : Array ℚ)[j.val]'j.isLt

set_option Elab.async false
set_option maxRecDepth 65536

set_option maxHeartbeats 4000000 in
-- Check the original boundary recursion on every full marked vertex at this degree.
/-- Check each complete key by its preceding cotangent equation. -/
theorem accepted (j : Fin 6) : values j = stagedValue previous.value (key j) := by
  fin_cases j <;> decide +kernel

/-- Hash buckets for these keys. Acceptance still requires full curve and marking equality. -/
def indices (s : ℕ) : List (Fin 6) :=
  let buckets : Array (List (Fin 6)) :=
    #[[], [], [], [], [4], [], [0], [], [], [], [], [], [], [], [], [], [], [], [],
      [3], [], [], [], [], [], [], [], [5], [], [], [], [], [], [], [], [], [1], [2],
      [], [], [], [], [], [], [], [], []]
  (buckets[s]?).getD []

theorem index_complete (j : Fin 6) : j ∈ indices (slot (key j)) := by
  revert j
  decide +kernel

/-- Reuse checked values at this degree while retaining the original fallback everywhere. -/
def backend : CertifiedComponents X := supplement previous 4 fun s ↦
  ((indices s).map fun j ↦ previous.entry (key j) (values j) (accepted j))

end Fourth
end AxiomaticGW.BlowupTwoDoubleLinePairComponents
