/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassWindowCongr
public import AxiomaticGW.GKM.Fixtures.PrimitiveCohFTWindow
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint
public import AxiomaticGW.GKM.Fixtures.PrimitiveSmallSplits
public import AxiomaticGW.GKM.SurfaceFlatUnit

/-! # Normalization and ordered sewing in the accepted quadratic surface packet

The same arbitrary pair of surface states gives the accepted metric at
curve zero and vanishes on every retained primitive direction.
The separating test puts the rational factor first and renames both sets of labels.
The insertion tests use arbitrary states at both top arities on noncanonical labels.
-/

@[expose] public section
namespace AxiomaticGWTest.GKM.PrimitiveFlatSewing

open AxiomaticGW AxiomaticGW.GKM
open EquivariantCoefficients EquivariantCalibrationReplay PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open StableArity (zero_option_fin_two)
open TautologicalStratum

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1)
    (a : Fin 2 → Index X → Coefficient)

include hv in
example :
    quadraticTensor X 0 (by rw [bounded_frame]; exact Finset.mem_insert_self ..) 0 V
      (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) =
    algebraMap Coefficient (C.H 0 (Option (Fin 2))) ((accepted X).flatPairing.form (a 0) (a 1)) :=
  (frame X).flatTensor_normalization_zero (certified_two X) (accepted X).flatPairing
    (surfaceMetric_flat X) _ (surfaceUnit_flat X) _ V hv a

include hv in
example (d : Fin (count X)) :
    quadraticTensor X (curve X d) (curve_mem X d) 0 V
      (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) = 0 :=
  (frame X).flatTensor_normalization_nonzero (certified_two X) (accepted X).flatPairing
    (surfaceMetric_flat X) _ (surfaceUnit_flat X) _ _ (curve_ne_zero X d) V hv a

example :
    (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Index X))
      (accepted X).flatPairing.form)⁻¹ = (tables X).inverseMetric :=
  (accepted X).flatPairing_inverse

open GiventalNovikovJet (split_bounded)

example (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))
    {Z : ∀ g S, [Fintype S] → StrataRealization C g S} (G : GiventalSmallSplits.Geometry Z) :
    (∑ q : ↥(X.effective.splittings β), (accepted X).flatPairing.pairContractTarget
      (quadraticTensor X q.val.1 (split_bounded hb q.val q.property).1 0 (Z 0 (Option Bool)))
      (quadraticTensor X q.val.2 (split_bounded hb q.val q.property).2 1 (Z 1 (Option Empty)))) =
    (C.separating 0 1 Bool Empty PsiBoundaryExpansion.tailStable (by
      norm_num [StableArity])).toLinearMap.compMultilinearMap
        (quadraticTensor X β hb 1 (Z 1 (Bool ⊕ Empty))) :=
  quadraticTensor_separating_of_dimension_le_two X β hb G _ _ (by
    norm_num [StableArity.dimension])

section UnitInsertion

variable {Z : ∀ g S, [Fintype S] → StrataRealization C g S}
    (G : GiventalSmallSplits.Geometry Z) (H : UnitGeometry G)
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))

include H in
example (b : Bool ⊕ Bool → Index X → Coefficient) :
    quadraticTensor X β hb 0 (Z 0 (Option (Bool ⊕ Bool)))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => b i) =
      C.forget 0 (Bool ⊕ Bool) (by norm_num [StableArity])
        (quadraticTensor X β hb 0 (Z 0 (Bool ⊕ Bool)) b) := by
  refine Eq.trans ?_ (quadraticTensor_unit_of_dimension_le_two (g := 0) X β hb G H
    (by norm_num [StableArity]) (by norm_num [StableArity.dimension]) b)
  apply congrArg (quadraticTensor X β hb 0 (Z 0 _))
  funext i
  cases i <;> rfl

include H in
example (K : HandleGeometry G) (b : Unit → Index X → Coefficient) :
    quadraticTensor X β hb 1 (Z 1 (Option Unit))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => b i) =
      C.forget 1 Unit (by norm_num [StableArity]) (quadraticTensor X β hb 1 (Z 1 Unit) b) := by
  refine Eq.trans ?_ ((quadraticTensor_laws X G H K).unit_insert 1 Unit
    (by norm_num [StableArity]) β hb (by norm_num [StableArity.dimension]) b)
  apply congrArg (quadraticTensor X β hb 1 (Z 1 _))
  funext i
  cases i <;> rfl

end UnitInsertion

example (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C) :
    CurveClassWindow.ofWindows (D := X.effective) (C := C) F.pairing F.unit F.omega
      (CurveClassWindow.restrict F) = F := rfl

end AxiomaticGWTest.GKM.PrimitiveFlatSewing
