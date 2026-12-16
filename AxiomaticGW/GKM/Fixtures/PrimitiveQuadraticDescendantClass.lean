/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalEquality
public import AxiomaticGW.GKM.Fixtures.EllipticPairPacketClass
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassComparison

/-! # Class comparison for every ordered pair of elliptic powers

The primary and the two possible calibrated tails agree in cohomology.
This calculation uses the same primitive calibration and curve class as
the integrated comparison. Agreement of input graph tensors is sufficient
to transfer it to an imported packet.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)
open EllipticPairHodge (packetClass packetDescendantClass classValue)
open BlowupQuantumIdempotents (Index)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (R : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)

include L hL R detect

/-- At curve zero the two flat states restrict to the fixed-point inputs of
the Hodge theory, with equality of the full class. -/
theorem packet_zero_class (h₀ : 0 ∈ X.effective.bounded (bound X))
    (v : Fin 2 → Index X → Coefficient) :
    packetClass X (frame X) (certified_two X) Z 0 h₀ v =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun t ↦ (request X).restrictions *ᵥ v t) := by
  rw [packetClass, surfaceClass_zero_eq_bernoulli_two X stable (by decide)]
  simp only [NovikovSeries.coeff_C_zero]
  exact EllipticPairClassicalComparison.equality X G L H hL R detect _

variable {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {A : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {B : ℕ → Index X → NovikovSeries X.effective Coefficient}

/-- The complete labelled descendant class equals the stabilized localization
fan. The agreement argument compares two finite graph actions and is
discharged by the coefficient checks on the submitted packet. -/
theorem elliptic_pair_class
    (F : GiventalNovikovFrame.Certified X.effective (bound X) g P Q η u)
    (J : GiventalNovikovJet.Certified X.effective (bound X) 2 g h A B)
    (agree : ∀ (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))
      (v : Fin 2 → Index X → Coefficient),
      packetClass X F J Z β hb v = packetClass X (frame X) (certified_two X) Z β hb v)
    (h₀ : 0 ∈ X.effective.bounded (bound X)) (d : Fin (count X)) (j l : Index X) (a b : ℕ) :
    packetDescendantClass X F J Z G.psi h₀ (by decide) (curve X d) (curve_mem X d)
        (PrimitivePacketTails.calibration X) a b (Pi.single j 1) (Pi.single l 1) =
      classValue X G.forget G.sep G.psi H (direction X d) j l a b := by
  refine EllipticPairHodge.packet_class X G.forget G.sep G.irr G.psi H L (direction X d)
    j l a b F J Z h₀ (by decide) (curve_mem X d) (PrimitivePacketTails.calibration X) ?_ ?_
    (fun k _ _ ↦ PrimitivePacketTails.calibration_column X k d j)
    (fun k _ _ ↦ PrimitivePacketTails.calibration_column X k d l)
  · intro _
    exact (agree _ (curve_mem X d) _).trans (packet_fan_class X G L H hL R detect d j l)
  · intro _ i
    rw [agree, packet_zero_class X G L H hL R detect]
    simp only [mulVec_single_one]

end AxiomaticGW.GKM.PrimitiveNovikovWindow
