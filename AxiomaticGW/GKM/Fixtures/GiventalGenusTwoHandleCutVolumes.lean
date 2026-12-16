/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleCut
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContraction

/-! # The geometric volume input for the equivariant genus-two handle -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleCut

open EquivariantCoefficients

/-- All nineteen top masses follow from the proper elliptic pushforwards,
the trivalent volume and the supplied elliptic geometric laws. -/
theorem volumes_of_geometry {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (R : EllipticPairTopVolumes.Operations G) : Volumes Z G.integration := by
  intro r
  rw [EllipticPairTopVolumes.integral G L R, EllipticPairTopContraction.mass_eq]

end AxiomaticGW.GKM.GiventalGenusTwoHandleCut
