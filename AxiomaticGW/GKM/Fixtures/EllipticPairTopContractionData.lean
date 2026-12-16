/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphSum

/-! # Four contractions of the two-marked elliptic graph factors

The scale is 24 times integration throughout. Each term includes its
decorated symmetry divisor. No diagonal or semisimplicity hypothesis
is imposed on the supplied graph factors.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopContraction

open GiventalGraphAction

/-- Raw masses of the nineteen top columns before graph symmetries. -/
def mass : Fin 19 → ℚ :=
  ![1, 3, 2, 2, 1, 1, 1, 24, 24, 24, 24, 1, 1, 0, 0, 0, 0, 24, 24]

variable {K ι W : Type*} [CommRing K] (J : Factors 2 K ι W) (a : Fin 2 → W)

/-- Seven smooth terms at the elliptic vertex. -/
def smooth (i : ι) : K :=
  let x := fun k ↦ J.leg k i (a 0)
  let y := fun k ↦ J.leg k i (a 1)
  (J.vertex i 1 (Finsupp.single 2 1) + 3 * J.vertex i 1 (Finsupp.single 1 2)) * (x 0 * y 0) +
    2 * J.vertex i 1 (Finsupp.single 1 1) * (x 1 * y 0 + x 0 * y 1) +
    J.vertex i 1 0 * (x 2 * y 0 + x 0 * y 2 + x 1 * y 1)

/-- Decorating one loop flag breaks the flag interchange symmetry. -/
def loop (i : ι) : K :=
  let x := fun k ↦ J.leg k i (a 0)
  let y := fun k ↦ J.leg k i (a 1)
  12 * (J.vertex i 0 (Finsupp.single 1 1) * (x 0 * y 0) +
    J.vertex i 0 0 * (x 1 * y 0 + x 0 * y 1)) * J.edge 0 0 i i +
    24 * J.vertex i 0 0 * (x 0 * y 0) * J.edge 1 0 i i

/-- The elliptic end has color i. Both markings lie on the trivalent
rational vertex of color j, where all positive decorations integrate to zero. -/
def bridge (i j : ι) : K :=
  (J.vertex i 1 (Finsupp.single 1 1) * J.edge 0 0 i j + J.vertex i 1 0 * J.edge 1 0 i j) *
    J.vertex j 0 0 * (J.leg 0 j (a 0) * J.leg 0 j (a 1))

/-- A self-loop at i with a bridge to j, and two parallel edges with
the first mark at i and the second at j. Both have symmetry order two. -/
def nodes (i j : ι) : K :=
  12 * J.vertex i 0 0 * J.vertex j 0 0 *
    ((J.leg 0 j (a 0) * J.leg 0 j (a 1)) * J.edge 0 0 i i * J.edge 0 0 i j +
     (J.leg 0 i (a 0) * J.leg 0 j (a 1)) * J.edge 0 0 i j * J.edge 0 0 j i)

end AxiomaticGW.GKM.EllipticPairTopContraction
