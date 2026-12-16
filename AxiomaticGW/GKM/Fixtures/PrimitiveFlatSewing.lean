/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticWindow
public import AxiomaticGW.GKM.SurfaceFlatFourPoint
public import AxiomaticGW.GKM.SurfaceFlatHandle
public import AxiomaticGW.GKM.SurfaceFlatPairing

/-! # Sewing of the primitive quadratic packet in the accepted state space

Use the actual surface tables on both branches, with their checked Euler
pairing and unit. The ordered four-point split and the elliptic handle
are identities of cohomology-valued multilinear maps.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay TautologicalStratum Matrix
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (split_bounded)
open GiventalEllipticDivisorShapes GiventalEllipticSelfPullback
open StableArity (zero_option_fin_two)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {S : Type} [Fintype S]

/-- The native metric is the constant lift of the accepted pairing. -/
theorem surfaceMetric_flat :
    (surfaceMetric X : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)) =
    (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Index X))
      (accepted X).flatPairing.form).map (NovikovSeries.C X.effective) := by
  rw [(accepted X).flatPairing_gram]
  rfl

/-- The native unit has no curve correction in the requested basis. -/
theorem surfaceUnit_flat :
    surfaceUnit X = fun i ↦ NovikovSeries.C X.effective
      ((Pi.single (request X).unitIndex 1 : Index X → Coefficient) i) := by
  funext i
  rw [Pi.single_apply]
  rfl

variable (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))

/-- The coefficient of the quadratic packet on flat inputs, before integration. -/
def quadraticTensor (g : ℕ) (Z : StrataRealization C g S) :
    MultilinearMap Coefficient (fun _ : S ↦ Index X → Coefficient) (C.H g S) :=
  (frame X).flatTensor (certified_two X) β hb g Z

/-- The two-component convolution for the original four labels. -/
theorem quadraticTensor_fourPoint
    (Z : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis (fundamental 0 _ (StableArity.separating
      zero_option_fin_two zero_option_fin_two))) = 1)
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1) :
    (∑ s : ↥(X.effective.splittings β), (accepted X).flatPairing.pairContractTarget
      (quadraticTensor X s.val.1 (split_bounded hb s.val s.property).1 0 V)
      (quadraticTensor X s.val.2 (split_bounded hb s.val s.property).2 0 V)) =
    (C.separating 0 0 (Fin 2) (Fin 2) zero_option_fin_two
      zero_option_fin_two).toLinearMap.compMultilinearMap (quadraticTensor X β hb 0 Z) :=
  (frame X).flatTensor_fourPoint (certified_two X) (accepted X).flatPairing
    (surfaceMetric_flat X) β hb Z hz V hv

/-- The handle contraction at the same curve class, for one or two old markings.
Only first-order terms can survive on the rational normalization. -/
theorem quadraticTensor_handle [DecidableEq S] (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N ψ Z s)
    (n : ℕ) (e : Old n ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N ψ Z s n e)
    (hs : Fintype.card S ≤ 2) :
    (accepted X).flatPairing.selfContractTarget
        ((quadraticTensor X β hb 0 (Z 0 (Option (Option S)))).domDomCongr (doubleOptionEquiv S)) =
      (C.nonseparating 0 S s).toLinearMap.compMultilinearMap (quadraticTensor X β hb 1 (Z 1 S)) :=
  (frame X).flatTensor_nonseparating_of_card_le_two (certified_two X) (accepted X).flatPairing
    (surfaceMetric_flat X) β hb U F N ψ Z s geom n e cutGeom (by decide) hs

end AxiomaticGW.GKM.PrimitiveNovikovWindow
