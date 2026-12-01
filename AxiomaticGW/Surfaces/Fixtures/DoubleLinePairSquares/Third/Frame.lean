/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.DoubleLinePairSquares.Second
public import AxiomaticGW.Surfaces.Fixtures.ComponentVirtualDimension

/-! # Cotangent degree 3 in the two-marked squares of twice the strict line -/

@[expose] public section
namespace AxiomaticGW.BlowupTwoDoubleLinePairComponents
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
open GenusTwoSecondUnitPairs.TwoBlowupComponents
open BlowupTwoDoubleLine (curve)

namespace Third

/-- At the preceding cotangent degree, an off-dimension terminal contributes zero
before another boundary recursion is opened. -/
abbrev previous := Second.backend.withVirtualDimension

/-- Full marked vertices in class zero, L or 2L used by the original square equations. -/
def key (j : Fin 91) : SurfaceAncestorKey X :=
  (#[componentKey 0 curve [u₀, h₀, h₀, h₀, h₀, ⟨.unit, 3⟩],
    componentKey 0 curve [u₀, h₀, h₀, a₀, a₀, ⟨.unit, 3⟩],
    componentKey 0 curve [u₀, h₀, h₀, b₀, b₀, ⟨.unit, 3⟩],
    componentKey 0 curve [u₀, h₀, h₀, b₀, b₁, u₂],
    componentKey 0 curve [u₀, a₀, a₀, a₀, a₀, ⟨.unit, 3⟩],
    componentKey 0 curve [u₀, a₀, a₀, b₀, b₀, ⟨.unit, 3⟩],
    componentKey 0 curve [u₀, a₀, a₀, b₀, b₁, u₂],
    componentKey 0 curve [u₀, b₀, b₀, b₀, b₀, ⟨.unit, 3⟩],
    componentKey 0 curve [u₀, b₀, b₀, b₀, b₁, u₂],
    componentKey 1 z [u₀, u₀, ⟨.unit, 3⟩],
    componentKey 1 l [u₀, h₀, ⟨.unit, 3⟩],
    componentKey 1 l [u₀, a₀, ⟨.unit, 3⟩],
    componentKey 1 l [u₀, b₀, ⟨.unit, 3⟩],
    componentKey 1 l [u₀, u₁, ⟨.hyperplane, 2⟩],
    componentKey 1 l [u₀, u₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 l [u₀, u₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 l [u₀, h₁, u₂],
    componentKey 1 l [u₀, a₁, u₂],
    componentKey 1 l [u₀, b₁, u₂],
    componentKey 1 l [u₁, u₁, h₁],
    componentKey 1 l [u₁, u₁, a₁],
    componentKey 1 l [u₁, u₁, b₁],
    componentKey 1 curve [u₀, h₀, h₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [u₀, h₀, h₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [u₀, h₀, h₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [u₀, a₀, a₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [u₀, a₀, a₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [u₀, a₀, a₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [u₀, b₀, b₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [u₀, b₀, b₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [u₀, b₀, b₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [u₀, h₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [u₀, h₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [u₀, h₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [u₀, a₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [u₀, a₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [u₀, a₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [u₀, b₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [u₀, b₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [u₀, b₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [h₀, h₀, u₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [h₀, h₀, u₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [h₀, h₀, u₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [h₀, h₀, h₁, u₂],
    componentKey 1 curve [h₀, h₀, a₁, u₂],
    componentKey 1 curve [h₀, h₀, b₁, u₂],
    componentKey 1 curve [h₀, a₀, ⟨.unit, 3⟩],
    componentKey 1 curve [h₀, b₀, ⟨.unit, 3⟩],
    componentKey 1 curve [h₀, u₁, h₁, h₁],
    componentKey 1 curve [h₀, u₁, h₁, a₁],
    componentKey 1 curve [h₀, u₁, h₁, b₁],
    componentKey 1 curve [h₀, u₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [h₀, u₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [h₀, u₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [h₀, a₁, u₂],
    componentKey 1 curve [h₀, b₁, u₂],
    componentKey 1 curve [a₀, a₀, u₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [a₀, a₀, u₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [a₀, a₀, u₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [a₀, a₀, h₁, u₂],
    componentKey 1 curve [a₀, a₀, a₁, u₂],
    componentKey 1 curve [a₀, a₀, b₁, u₂],
    componentKey 1 curve [a₀, b₀, ⟨.unit, 3⟩],
    componentKey 1 curve [a₀, u₁, h₁, a₁],
    componentKey 1 curve [a₀, u₁, a₁, a₁],
    componentKey 1 curve [a₀, u₁, a₁, b₁],
    componentKey 1 curve [a₀, u₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [a₀, u₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [a₀, u₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [a₀, h₁, u₂],
    componentKey 1 curve [a₀, b₁, u₂],
    componentKey 1 curve [b₀, b₀, u₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [b₀, b₀, u₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [b₀, b₀, u₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [b₀, b₀, h₁, u₂],
    componentKey 1 curve [b₀, b₀, a₁, u₂],
    componentKey 1 curve [b₀, b₀, b₁, u₂],
    componentKey 1 curve [b₀, u₁, h₁, b₁],
    componentKey 1 curve [b₀, u₁, a₁, b₁],
    componentKey 1 curve [b₀, u₁, b₁, b₁],
    componentKey 1 curve [b₀, u₁, ⟨.hyperplane, 2⟩],
    componentKey 1 curve [b₀, u₁, ⟨.exceptional 0, 2⟩],
    componentKey 1 curve [b₀, u₁, ⟨.exceptional 1, 2⟩],
    componentKey 1 curve [b₀, h₁, u₂],
    componentKey 1 curve [b₀, a₁, u₂],
    componentKey 1 curve [u₁, h₁, h₁],
    componentKey 1 curve [u₁, h₁, a₁],
    componentKey 1 curve [u₁, h₁, b₁],
    componentKey 1 curve [u₁, a₁, a₁],
    componentKey 1 curve [u₁, a₁, b₁],
    componentKey 1 curve [u₁, b₁, b₁]] :
    Array (SurfaceAncestorKey X))[j.val]'j.isLt

/-- Source values for these rational and elliptic vertices, in the same order. -/
def values (j : Fin 91) : ℚ :=
  (#[-1, -1, -1, -3, -1, -1, -3, -1, -3, 5/24, -1/24, -1/24, -1/24, -1/12, -1/12,
      -1/12, -1/12, -1/12, -1/12, -1/12, -1/12, -1/12, 5/12, 5/12, 5/12, 5/12, 5/12,
      5/12, 5/12, 5/12, 5/12, 1/12, 1/12, 1/12, 1/12, 1/12, 1/12, 1/12, 1/12, 1/12, 1/2,
      1/2, 1/2, 13/24, 13/24, 13/24, 1/24, 1/24, 3/4, 3/4, 3/4, 1/12, 1/12, 1/12, 1/12,
      1/12, 1/2, 1/2, 1/2, 13/24, 13/24, 13/24, 1/24, 3/4, 3/4, 3/4, 1/12, 1/12, 1/12,
      1/12, 1/12, 1/2, 1/2, 1/2, 13/24, 13/24, 13/24, 3/4, 3/4, 3/4, 1/12, 1/12, 1/12,
      1/12, 1/12, 1/12, 1/12, 1/12, 1/12, 1/12, 1/12] : Array ℚ)[j.val]'j.isLt

/-- Original cotangent equation at the indicated position in the ordered vertex array. -/
abbrev equationAt (j : ℕ) : Prop :=
  let i := Fin.ofNat 91 j
  values i = stagedValue previous.value (key i)

end Third

end AxiomaticGW.BlowupTwoDoubleLinePairComponents
