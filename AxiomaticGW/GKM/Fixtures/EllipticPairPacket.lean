/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairPacketMoments

/-! # Comparing a certified moving-frame packet with the two-marked fan

An order-two or higher jet can be tested using the primary fan, a finite
classical basis table and at most three two-point columns per marking.
All comparisons are made before ordinary specialization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization EllipticPairVolumes
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open HodgeCohFT (HodgeChernPolynomial)
open PrimitiveEllipticAllPowers (column)
open Matrix

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)
    (d : Direction X) (j l : Index X) (a b : ℕ)

open SmallQuantumGeneratorComparison (generator)

variable {E n : ℕ}
    {g h unit : Index X → NovikovSeries X.effective Coefficient}
    {forward inverse eta : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (frame : GiventalNovikovFrame.Certified X.effective E g forward inverse eta unit)
    (jet : GiventalNovikovJet.Certified X.effective E n g h R T)
    (Z : StrataRealization C 1 (Fin 2))
    (h0 : 0 ∈ X.effective.bounded E)

include L in
/-- Once the primary and classical class comparisons are supplied, the
certified packet and the native fan have the same descendant at any powers.
Only columns surviving the stable-curve dimension test need to agree. -/
theorem packet
    (hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (hβ : generator X d ∈ X.effective.bounded E)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (hprimary : a + b ≤ 2 →
      packetClass X frame jet Z (generator X d) hβ ![Pi.single j 1, Pi.single l 1] =
        classValue X U F P H d j l 0 0)
    (hzero : 0 < a + b → ∀ i : Fin 2 → Index X,
      packetClass X frame jet Z 0 h0 (fun s ↦ Pi.single (i s) 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun s ↦ (request X).restrictions.col (i s)))
    (hleft : ∀ k < a, a - 1 - k + b ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single j 1) = column X d k j)
    (hright : ∀ k < b, a + (b - 1 - k) ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single l 1) = column X d k l) :
    PacketDescendant.descendant frame jet stable Z P I cal hd (generator X d) hβ
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    I.integrate 1 (Fin 2) stable (classValue X U F P H d j l a b) :=
  packet_moments X U F N P H L d j l a b frame jet Z h0 hd hβ cal hprimary
    (fun hp i _ _ _ _ ↦ by rw [hzero hp i]) hleft hright

end AxiomaticGW.GKM.EllipticPairHodge
