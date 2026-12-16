/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairDescendant
public import AxiomaticGW.GKM.PacketBasisComparison
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Finite classical comparisons for two elliptic insertions

The two-point column can have arbitrary character-field coordinates.
Agreement on the finite set of ordered basis pairs determines the class
on those columns by multilinearity of the checked moving-frame action.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index)
open HodgeCohFT (HodgeChernPolynomial)
open Matrix

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (H : HodgeChernPolynomial C)

/-- Compare any classical two-point tensor on the finite toric basis first. -/
theorem classical_of_basis
    (W : MultilinearMap Coefficient (fun _ : Fin 2 ↦ Index X → Coefficient) (C.H 1 (Fin 2)))
    (hb : ∀ i : Fin 2 → Index X, W (fun s ↦ Pi.single (i s) 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun s ↦ (request X).restrictions.col (i s)))
    (v : Fin 2 → Index X → Coefficient) :
    W v = (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
      (fun s ↦ (request X).restrictions *ᵥ v s) := by
  have eq : W = ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable).compLinearMap
      (fun _ ↦ (request X).restrictions.mulVecLin) := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Index X))
    intro i
    simp only [Pi.basisFun_apply, hb, MultilinearMap.compLinearMap_apply, mulVecLin_apply,
      mulVec_single_one]
  rw [eq]
  rfl

variable {E n : ℕ}
    {g h unit : Index X → NovikovSeries X.effective Coefficient}
    {forward inverse eta : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (frame : GiventalNovikovFrame.Certified X.effective E g forward inverse eta unit)
    (jet : GiventalNovikovJet.Certified X.effective E n g h R T)
    (Z : StrataRealization C 1 (Fin 2))
    (h0 : 0 ∈ X.effective.bounded E)

/-- The input is held constant in the toric basis before the moving change of frame. -/
def packetClass (β : X.Curve) (hβ : β ∈ X.effective.bounded E)
    (v : Fin 2 → Index X → Coefficient) : C.H 1 (Fin 2) :=
  frame.surfaceClass jet β hβ 1 Z (fun s i ↦ NovikovSeries.C X.effective (v s i))

/-- All calibrated states at curve zero follow from the ordered basis comparison. -/
theorem packet_zero
    (hb : ∀ i : Fin 2 → Index X, packetClass X frame jet Z 0 h0 (fun s ↦ Pi.single (i s) 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun s ↦ (request X).restrictions.col (i s)))
    (u v : Index X → Coefficient) :
    packetClass X frame jet Z 0 h0 ![u, v] = (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
      ![(request X).restrictions *ᵥ u, (request X).restrictions *ᵥ v] := by
  let W := (GiventalNovikovGraphAction.graphTensor jet 0 h0 1 Z).compLinearMap
    (fun _ ↦ PacketDescendant.flatRestriction forward)
  have eq (a : Fin 2 → Index X → Coefficient) : packetClass X frame jet Z 0 h0 a = W a := by
    simp only [W, MultilinearMap.compLinearMap_apply, GiventalNovikovGraphAction.graphTensor_apply,
      packetClass, GiventalNovikovFrame.Certified.surfaceClass,
      show ∀ x, PacketDescendant.flatRestriction forward x =
        forward *ᵥ (fun j ↦ NovikovSeries.C X.effective (x j)) from
          fun x ↦ funext (PacketDescendant.flatRestriction_apply x)]
  rw [eq, classical_of_basis X H W (by intro i; rw [← eq, hb])]
  congr 1
  funext i
  fin_cases i <;> rfl

end AxiomaticGW.GKM.EllipticPairHodge
