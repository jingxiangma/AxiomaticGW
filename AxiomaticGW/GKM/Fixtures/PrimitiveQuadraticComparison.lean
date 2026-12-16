/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearWalls
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryDivisor
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryIntegral
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryTop
public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticWalls
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopIntegral
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticDivisor
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticIntegral
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticMoments
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTop

/-! # Two ordered elliptic descendants in the primitive window

Against two cotangent degrees the fan and the packet give the same
variation of the trace before integration. Against a single cotangent
they give the same oriented wall sum. At zero powers, compare the
quadratic trace from all nineteen top strata to the integrated fan.
Classical graph moments account for both rational-tail corrections.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticPairStabilization (stable)
open BlowupQuantumIdempotents (Index)
open EllipticPairHodge (packetClass classValue)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {P : PsiClasses C} (H : HodgeCohFT.HodgeChernPolynomial C)
    (L : EllipticPairVolumes.Geometry U F N P)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (Z : StrataRealization C 1 (Fin 2))
    (d : Fin (count X)) (j l : Index X)

include L in
/-- The top cotangent tests agree in the cohomology ring itself. -/
theorem packet_fan_top
    (hf : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ stable)) = 1)
    (a b : ℕ) (ht : a + b = 2) :
    packetClass X (frame X) (certified_two X) Z (curve X d) (curve_mem X d)
        ![Pi.single j 1, Pi.single l 1] * P.monomial 1 _ stable ![a, b] =
      classValue X U F P H (direction X d) j l 0 0 * P.monomial 1 _ stable ![a, b] := by
  have hd := P.monomial_degree 1 _ stable ![a, b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ht] at hd
  rw [packet_pair_mul_top X Z hf d j l _ hd,
    EllipticPairPrimaryTop.classValue_mul_top X U F N P H L _ _ _ _ _ ht]

include L hL in
/-- The primitive primary test with one cotangent at either labelled marking. -/
theorem packet_fan_psi (D : EllipticPairClassicalComparison.Realization U F N P Z)
    (i : Fin 2) :
    I.integrate 1 _ stable (packetClass X (frame X) (certified_two X) Z (curve X d)
      (curve_mem X d) ![Pi.single j 1, Pi.single l 1] * P.psi 1 _ stable i) =
    I.integrate 1 _ stable (classValue X U F P H (direction X d) j l 0 0 *
      P.psi 1 _ stable i) := by
  rw [packet_pair_divisor X L Z D d j l i,
    EllipticPairPrimaryDivisor.integral X U F N P H L hL _ _ _ i,
    EllipticPairLinearTrace.walls]

include L hL in
/-- A class-level comparison suffices at zero powers without top operations.
All powered primary tests reduce to the moving trace and oriented walls. -/
theorem elliptic_pair_comparison (a b : ℕ)
    (hprimary : a + b = 0 →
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
  intro hd
  by_cases hz : a + b = 0
  · rw [hprimary hz]
  have D := hreal (by omega) (by omega)
  by_cases ht : a + b = 2
  · rw [packet_fan_top X H L Z d j l D.fundamental a b ht]
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ![a, b] = Pi.single i 1 := by
    rcases show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  rw [hi, P.monomial_single, pow_one]
  exact packet_fan_psi X H L hL Z d j l D i

/-- Every positive total power in the first energy window compares under
geometric operations, with no equality assumption on a class or a graph integral.
Only a lone powered marking can need the codimension-two operations. -/
theorem elliptic_pair_positive {Z : StrataRealization C 1 (Fin 2)}
    {V : StrataRealization C 0 (Fin 4)} (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (geom : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (hodge : (H.total 1 (Fin 1) stableArity).coeff 1 = G.psi.psi 1 _ stableArity 0)
    (a b : ℕ) (hp : 0 < a + b) (R : min a b = 0 → EllipticPairTopVolumes.Operations G) :
    PacketDescendant.descendant (frame X) (certified_two X) stable Z G.psi G.integration
      (PrimitivePacketTails.calibration X) (by decide) (curve X d) (curve_mem X d)
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    G.integration.integrate 1 _ stable
      (classValue X G.forget G.sep G.psi H (direction X d) j l a b) :=
  elliptic_pair_comparison X H geom hodge Z d j l a b (by omega)
    (fun _ _ ↦ .of_operations G)
    (fun _ hz _ ↦ EllipticPairTopIntegral.bernoulli G geom (R hz) X _)

/-- Every ordered pair of powers, including the unweighted primary.
This is an equality of integrals. No untested class identity is required. -/
theorem elliptic_pair_all {Z : StrataRealization C 1 (Fin 2)}
    {V : StrataRealization C 0 (Fin 4)} (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (geom : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (hodge : (H.total 1 (Fin 1) stableArity).coeff 1 = G.psi.psi 1 _ stableArity 0)
    (a b : ℕ) (R : min a b = 0 → EllipticPairTopVolumes.Operations G) :
    PacketDescendant.descendant (frame X) (certified_two X) stable Z G.psi G.integration
      (PrimitivePacketTails.calibration X) (by decide) (curve X d) (curve_mem X d)
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    G.integration.integrate 1 _ stable
      (classValue X G.forget G.sep G.psi H (direction X d) j l a b) := by
  by_cases hp : 0 < a + b
  · exact elliptic_pair_positive X H d j l G geom hodge a b hp R
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
  refine elliptic_pair_tested X _ _ _ _ H geom hodge Z d j l 0 0 ?_
    (by intro h; omega) (by intro h; omega)
  intro _
  rw [show (![0, 0] : Fin 2 → ℕ) = (fun _ ↦ 0) by decide, G.psi.monomial_zero, mul_one, mul_one,
    packet_pair_integral X G geom (R rfl), EllipticPairPrimaryIntegral.integral X _ _ _ _ H
      geom hodge, EllipticPairQuadraticTrace.walls]

end AxiomaticGW.GKM.PrimitiveNovikovWindow
