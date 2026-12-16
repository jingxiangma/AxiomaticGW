/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairPacket
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassical

/-! # Two-marked elliptic descendants in the first positive window

The order-two jet supplies the full stable-curve precision on the two-marked
elliptic moduli space. Its zero-curve graph on the ordered surface basis is
the Bernoulli graph. The native two-point operators then supply both families
of attaching states for arbitrary powers of the two original cotangents.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow
open EquivariantCoefficients EllipticPairStabilization
open BlowupQuantumIdempotents (Index)
open EquivariantCalibrationReplay (request)
open HodgeCohFT (HodgeChernPolynomial)
open EllipticPairHodge (packetClass classValue)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : EllipticPairVolumes.Geometry U F N P)
    (Z : StrataRealization C 1 (Fin 2))

/-- The classical basis comparison needs only the equivariant Bernoulli graph
on each ordered pair of restriction columns, with no moving-frame data. -/
theorem packet_zero_on_basis
    (hclassical : ∀ i : Fin 2 → Index X,
      GiventalGraphAction.graphClass (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z
        (fun s ↦ (request X).restrictions.col (i s)) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun s ↦ (request X).restrictions.col (i s)))
    (i : Fin 2 → Index X) :
    packetClass X (frame X) (certified_two X) Z 0
      (by rw [bounded_frame]; exact Finset.mem_insert_self ..) (fun s ↦ Pi.single (i s) 1) =
    (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
      (fun s ↦ (request X).restrictions.col (i s)) := by
  rw [packetClass, surfaceClass_zero_eq_bernoulli_two X stable (by decide)]
  simp only [NovikovSeries.coeff_C_zero, Matrix.mulVec_single_one]
  exact hclassical i

include L in
/-- The concrete quadratic jet and native calibration give the two-marked
fan integral. The primitive primary comparison drops out above dimension
two. The classical comparison is used only for positive total power. -/
theorem elliptic_pair_packet (d : Fin (count X)) (j l : Index X) (a b : ℕ)
    (hprimary : a + b ≤ 2 →
      packetClass X (frame X) (certified_two X) Z (curve X d) (curve_mem X d)
        ![Pi.single j 1, Pi.single l 1] = classValue X U F P H (direction X d) j l 0 0)
    (hclassical : 0 < a + b → ∀ i : Fin 2 → Index X,
      GiventalGraphAction.graphClass (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z
        (fun s ↦ (request X).restrictions.col (i s)) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun s ↦ (request X).restrictions.col (i s))) :
    PacketDescendant.descendant (frame X) (certified_two X) stable Z P I
      (PrimitivePacketTails.calibration X) (by decide) (curve X d) (curve_mem X d)
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    I.integrate 1 _ stable (classValue X U F P H (direction X d) j l a b) :=
  EllipticPairHodge.packet X U F N P H L (direction X d) j l a b (frame X) (certified_two X) Z
    (by rw [bounded_frame]; exact Finset.mem_insert_self ..) (by decide) (curve_mem X d)
    (PrimitivePacketTails.calibration X) hprimary
    (fun h ↦ packet_zero_on_basis X H Z (hclassical h))
    (fun k _ _ ↦ PrimitivePacketTails.calibration_column X k d j)
    (fun k _ _ ↦ PrimitivePacketTails.calibration_column X k d l)

end AxiomaticGW.GKM.PrimitiveNovikovWindow
