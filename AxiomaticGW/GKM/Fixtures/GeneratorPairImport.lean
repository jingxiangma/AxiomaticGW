/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassAdapter
public import AxiomaticGW.GKM.Fixtures.GeneratorClassImport
public import AxiomaticGW.GKM.Fixtures.GeneratorPairClass

/-! # Two elliptic markings from an imported fixed-point class family

The external hypotheses test the two relevant primary tensors on the
ordered restriction columns, and the imported tail operators through the
requested powers. The comparison takes place over the localized field
without imposing a grading on equivariant coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open Matrix
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open EllipticPairStabilization (stable)
open EllipticPairHodge (classValue)

variable (X : SurfaceTarget) (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)

include native L hL

variable (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (F : FixedPointClassInput (accepted X) X.effective C)
    (h₀ : ∀ i : Fin 2 → Index X, F.family.omega 1 _ stable 0
        (fun s ↦ (request X).restrictions.col (i s)) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable (fun s ↦ (request X).restrictions.col (i s)))
    (hβ : ∀ j l : Index X, F.family.omega 1 _ stable (generator X d)
        ![(request X).restrictions.col j, (request X).restrictions.col l] =
      classValue X G.forget G.sep G.psi H d j l 0 0)

include ops detect h₀ hβ

/-- A finite basis comparison with the two localization formulas suffices
for the class-valued input in the flat basis at both curves. -/
theorem imported_tensors :
    F.inBasis.omega 1 _ stable 0 = f.flatTensor jet 0 (zero_mem_window X) 1 Z ∧
    F.inBasis.omega 1 _ stable (generator X d) = f.flatTensor jet (generator X d) hb 1 Z := by
  have flat (β : X.Curve) (i : Fin 2 → Index X) :
      F.inBasis.omega 1 _ stable β (fun s ↦ Pi.single (i s) 1) =
        F.family.omega 1 _ stable β (fun s ↦ (request X).restrictions.col (i s)) := by
    change F.family.omega 1 _ stable β
      (fun s ↦ (tables X).restrictions *ᵥ Pi.single (i s) 1) = _
    simp only [(accepted X).restrictions_eq, Matrix.mulVec_single_one]
  constructor
  · apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Index X))
    intro i
    simp only [Pi.basisFun_apply, flat, h₀, GiventalNovikovFrame.Certified.flatTensor_apply]
    symm
    simpa only [EllipticPairHodge.packetClass, Matrix.mulVec_single_one] using
      packet_zero_class X d hb f jet native G L H hL ops detect (zero_mem_window X)
        (fun s ↦ Pi.single (i s) 1)
  · apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Index X))
    intro i
    have inputs : (fun s ↦ (request X).restrictions.col (i s)) =
        ![(request X).restrictions.col (i 0), (request X).restrictions.col (i 1)] := by
      funext s; fin_cases s <;> rfl
    have states : (fun s ↦ (Pi.single (i s) 1 : Index X → Coefficient)) =
        ![Pi.single (i 0) 1, Pi.single (i 1) 1] := by funext s; fin_cases s <;> rfl
    simp only [Pi.basisFun_apply, flat]
    rw [inputs, hβ, states, GiventalNovikovFrame.Certified.flatTensor_apply]
    exact (packet_fan_class X d hb f jet native G L H hL ops detect (i 0) (i 1)).symm

/-- Transfer the computed packet descendant to reduction of an imported
CohFT. Only the requested generator's positive two-point operators through
the larger power have to be identified. -/
theorem imported_reduce
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (j l : Index X) (a b : ℕ)
    (hc : ∀ k, 0 < k → k ≤ max a b →
      cal k (generator X d) = calibration X k (generator X d)) :
    CurveClassCohFT.reduce X.effective F.inBasis cal G.psi G.integration 1 stable
        Finset.univ.toList (generator X d) ![a, b] 0 ![Pi.single j 1, Pi.single l 1] =
      PacketDescendant.descendant f jet stable Z G.psi G.integration (calibration X)
        (by decide) (generator X d) hb ![a, b] ![Pi.single j 1, Pi.single l 1] := by
  obtain ⟨hz, hg⟩ := imported_tensors X d hb f jet native G L H hL ops detect F h₀ hβ
  refine reduce_eq X d hb f jet stable Z G.psi G.integration (by decide) F.inBasis cal hz hg
    (max a b) hc _ _ ?_
  intro s
  fin_cases s
  · exact le_max_left a b
  · exact le_max_right a b

end AxiomaticGW.GKM.GeneratorProjection
