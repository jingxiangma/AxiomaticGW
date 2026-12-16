/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing

/-! # Geometric data for the two-point elliptic tail

The separating normalization has a once-marked elliptic component and a
trivalent rational component. The extra realizations below account for
forgetting one mark and opening the ordered loop on the elliptic component.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTailGeometry

open GiventalEllipticTwoFrame TautologicalStratum
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K]
local notation "three" => StableArity.zero_option_fin_two

/-- Undo the labelling of the rational tail and restrict to its ordered
normalization, with the elliptic component in the first tensor factor. -/
def pull (C : StableCurveCohomology K) :
    C.H 1 (Fin 2) →ₐ[K] (C.H 1 (Option (Fin 0)) ⊗[K] C.H 0 (Option (Fin 2))) :=
  (C.separating 1 0 (Fin 0) (Fin 2) handleStable three).comp
    (C.rename 1 _ _ (handleStable.separating three) stable finSumFinEquiv).symm.toAlgHom

variable {C : StableCurveCohomology K} {Z : StrataRealization C 1 (Fin 2)}
    {V : StrataRealization C 0 (Fin 4)} (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)

/-- Elementary operations realizing the three divisors on the one-marked component. -/
structure Operations where
  /-- Add a marking to represent the kappa class by a forgotten cotangent. -/
  handleNew : StrataRealization C 1 (Option (Option (Fin 0)))
  /-- The rational normalization of the one-marked elliptic component. -/
  handleCut : StrataRealization C 0 (Option (Option (Option (Fin 0))))
  /-- Forget the extra marking after decorating it. -/
  handle_kappa : G.ellipticComponent.KappaForgetfulCompatible handleNew G.forget handleStable 1
  /-- Cotangent decoration at the original node flag. -/
  handle_psi : G.ellipticComponent.LegPsiCompatible G.psi handleStable
  /-- Cotangent decoration on the universal curve. -/
  handle_new_psi : handleNew.LegPsiCompatible G.psi handleStable.option
  /-- Normalization of the universal curve's fundamental stratum. -/
  handle_new_one : handleNew.map (StrataModule.basis (fundamental 1 _ handleStable.option)) = 1
  /-- Normalization of the rational three-point fundamental stratum. -/
  handle_cut_one : handleCut.map (StrataModule.basis (fundamental 0 _
    (StableArity.double_option_iff.mpr handleStable))) = 1
  /-- Gluing the ordered branches realizes the nonseparating Gysin map. -/
  handle_irr : handleCut.NonseparatingCompatible G.ellipticComponent G.irr handleStable

end AxiomaticGW.GKM.GiventalEllipticTailGeometry
