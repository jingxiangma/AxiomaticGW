/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticPair

/-! # Finite comparisons for the actual quadratic packet

Only a correction leaving the other marking unpowered can use the
degree-two part of the zero-curve graph. All other classical comparisons
follow from the six elementary strata and elliptic realization laws.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EllipticPairStabilization Matrix
open BlowupQuantumIdempotents (Index)
open EquivariantCalibrationReplay (request)
open HodgeCohFT (HodgeChernPolynomial)
open EllipticPairHodge (packetClass classValue)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : EllipticPairVolumes.Geometry U F N P)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (Z : StrataRealization C 1 (Fin 2))

include L hL in
/-- Compare an arbitrary two-marked descendant with the native fan.
Only its cotangent pairing is needed for the primitive primary class.
The bare classical integral is used only when exactly one power is positive. -/
theorem elliptic_pair_tested (d : Fin (count X)) (j l : Index X) (a b : ℕ)
    (hprimary : a + b ≤ 2 →
      I.integrate 1 _ stable (packetClass X (frame X) (certified_two X) Z (curve X d)
        (curve_mem X d) ![Pi.single j 1, Pi.single l 1] * P.monomial 1 _ stable ![a, b]) =
      I.integrate 1 _ stable (classValue X U F P H (direction X d) j l 0 0 *
        P.monomial 1 _ stable ![a, b]))
    (hreal : 0 < a + b → min a b ≤ 2 → EllipticPairClassicalComparison.Realization U F N P Z)
    (hbare : 0 < a + b → min a b = 0 → ∀ i : Fin 2 → Index X,
      I.integrate 1 _ stable (GiventalGraphAction.graphClass
        (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z
        (fun t ↦ (request X).restrictions.col (i t))) = 0) :
    PacketDescendant.descendant (frame X) (certified_two X) stable Z P I
      (PrimitivePacketTails.calibration X) (by decide) (curve X d) (curve_mem X d)
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    I.integrate 1 _ stable (classValue X U F P H (direction X d) j l a b) := by
  refine EllipticPairHodge.packet_tested X U F N P H L (direction X d) j l a b
    (frame X) (certified_two X) Z (by rw [bounded_frame]; exact Finset.mem_insert_self ..)
    (by decide) (curve_mem X d) (PrimitivePacketTails.calibration X) hprimary ?_
    (fun k _ _ ↦ PrimitivePacketTails.calibration_column X k d j)
    (fun k _ _ ↦ PrimitivePacketTails.calibration_column X k d l)
  intro hp i r s hm hd
  rw [packetClass, surfaceClass_zero_eq_bernoulli_two X stable (by decide)]
  simp only [NovikovSeries.coeff_C_zero, mulVec_single_one]
  by_cases ht : 0 < r + s
  · exact EllipticPairClassicalComparison.positive L Z X H hL (hreal hp (by omega)) _ r s ht hd
  obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
  rw [EllipticPairClassicalMoments.basis X L H hL i,
    show (![0, 0] : Fin 2 → ℕ) = (fun _ ↦ 0) by decide, P.monomial_zero, mul_one]
  exact hbare hp (by omega) i

include L hL in
/-- Compare an arbitrary two-marked descendant with the native fan.
The primitive primary class is used only through total power two.
The bare classical integral is used only when exactly one power is positive. -/
theorem elliptic_pair_moments (d : Fin (count X)) (j l : Index X) (a b : ℕ)
    (hprimary : a + b ≤ 2 →
      packetClass X (frame X) (certified_two X) Z (curve X d) (curve_mem X d)
        ![Pi.single j 1, Pi.single l 1] = classValue X U F P H (direction X d) j l 0 0)
    (hreal : 0 < a + b → min a b ≤ 2 → EllipticPairClassicalComparison.Realization U F N P Z)
    (hbare : 0 < a + b → min a b = 0 → ∀ i : Fin 2 → Index X,
      I.integrate 1 _ stable (GiventalGraphAction.graphClass
        (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z
        (fun t ↦ (request X).restrictions.col (i t))) = 0) :
    PacketDescendant.descendant (frame X) (certified_two X) stable Z P I
      (PrimitivePacketTails.calibration X) (by decide) (curve X d) (curve_mem X d)
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    I.integrate 1 _ stable (classValue X U F P H (direction X d) j l a b) := by
  refine elliptic_pair_tested X U F N P H L hL Z d j l a b ?_ hreal hbare
  intro h
  rw [hprimary h]

end AxiomaticGW.GKM.PrimitiveNovikovWindow
