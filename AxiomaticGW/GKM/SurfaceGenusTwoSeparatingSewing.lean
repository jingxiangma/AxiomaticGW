/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceFlatFourPoint
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingElliptic
public import AxiomaticGW.GKM.GiventalGenusTwoBridgeSewing

/-! # Unmarked genus-two separating gluing in the submitted flat frame

The two sets of external labels are empty. Each normalization component
still receives its node insertion, and the sum over curve splittings
uses the inverse pairing on the submitted states.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients GiventalNovikovGraphAction GiventalGenusTwoSeparating
open GiventalNovikovJet (split_bounded)
open GiventalEllipticTwoFrame (handleStable)
open GiventalGenusTwoHandle (stable)
open GiventalGenusTwoBoundary (Relations)
open TautologicalStratum
open StrataModule (basis)
open GiventalNodeFactorization (loop)

variable {B ι : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D Coefficient} {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)}
    {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {ψ : PsiClasses C}
    (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D))
    (β : B) (hb : β ∈ D.bounded E)

local notation "t" => handleStable
local notation "ξ" => ψ.psi 1 (Option (Fin 0)) handleStable none

include hη in
/-- The ordered separating axiom on the unmarked genus-two space, contracted
over all retained curve-class splittings with the inverse flat pairing. -/
theorem flatTensor_separating_genusTwo (hn : 2 ≤ n)
    {Z : StrataRealization C 2 (Fin 0)} (G : Geometry U F N ψ Z)
    (hz : Relations Z) (hfund : Z.map (basis GiventalGenusTwoBoundary.unit) = 1)
    (Z' : StrataRealization C 2 (Fin 0 ⊕ Fin 0))
    (hZ : Z.RelabelCompatible Z' (stable _) (handleStable.separating t)
      (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0).symm)
    (V : StrataRealization C 1 (Option (Fin 0)))
    (hV : V.map (basis (fundamental 1 _ t)) = 1)
    (hκ : V.map (basis (kappaGenerator 1 _ t 1)) = ξ)
    (hψ : V.map (basis (oneVertex 1 _ t 0 (Pi.single none 1))) = ξ)
    (hloop : V.map (basis (loop (StableArity.double_option_iff.mpr t)).stratum) = (24 : ℕ) • ξ) :
    (∑ s : ↥(D.splittings β), π.pairContractTarget
      (frame.flatTensor c s.val.1 (split_bounded hb s.val s.property).1 1 V)
      (frame.flatTensor c s.val.2 (split_bounded hb s.val s.property).2 1 V)) =
    (C.separating 1 1 _ _ t t).toLinearMap.compMultilinearMap
      (frame.flatTensor c β hb 2 Z') := by
  apply MultilinearMap.ext
  intro a
  rw [frame.flatTensor_separating_cut c π hη β hb, LinearMap.compMultilinearMap_apply,
    AlgHom.toLinearMap_apply, flatTensor_apply, surfaceClass, pull_graphClass c β hb Z Z' hZ]
  rw [← GiventalGenusTwoBoundary.separating_sewing c hn β hb G hz hfund V hV hκ hψ hloop]
  exact congrArg (fun z ↦ pull C (graphClass c β hb 2 Z z)) (Subsingleton.elim _ _)

include hη in
/-- Reuse the elliptic component of the marked elliptic tail and its
primitive geometric operations for both factors of the genus-two split. -/
theorem flatTensor_separating_genusTwo_of_operations (hn : 2 ≤ n)
    {X : StrataRealization C 1 (Fin 2)} {Y : StrataRealization C 0 (Fin 4)}
    (A : GiventalEllipticTwoGeometricSewing.Geometry X Y)
    (H : GiventalEllipticTailGeometry.Operations A)
    {Z : StrataRealization C 2 (Fin 0)} (G : Geometry A.forget A.sep A.irr A.psi Z)
    (hz : Relations Z) (hfund : Z.map (basis GiventalGenusTwoBoundary.unit) = 1)
    (Z' : StrataRealization C 2 (Fin 0 ⊕ Fin 0))
    (hZ : Z.RelabelCompatible Z' (stable _) (handleStable.separating t)
      (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0).symm) :
    (∑ s : ↥(D.splittings β), π.pairContractTarget
      (frame.flatTensor c s.val.1 (split_bounded hb s.val s.property).1 1 A.ellipticComponent)
      (frame.flatTensor c s.val.2 (split_bounded hb s.val s.property).2 1 A.ellipticComponent)) =
    (C.separating 1 1 _ _ t t).toLinearMap.compMultilinearMap
      (frame.flatTensor c β hb 2 Z') := by
  obtain ⟨hκ, hψ, hloop⟩ := elliptic_realization A H G.laws
  exact frame.flatTensor_separating_genusTwo c π hη β hb hn G hz hfund Z' hZ
    A.ellipticComponent A.elliptic_component_one hκ hψ hloop

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
