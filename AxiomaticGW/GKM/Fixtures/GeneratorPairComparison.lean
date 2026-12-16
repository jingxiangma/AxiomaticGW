/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearWalls
public import AxiomaticGW.GKM.Fixtures.EllipticPairPacketMoments
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryDivisor
public import AxiomaticGW.GKM.Fixtures.EllipticPairPrimaryIntegral
public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticWalls
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibrationTails
public import AxiomaticGW.GKM.Fixtures.GeneratorClassical
public import AxiomaticGW.GKM.Fixtures.GeneratorDivisor
public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticIntegral
public import AxiomaticGW.GKM.Fixtures.GeneratorTop

/-! # Two ordered elliptic descendants at a retained generator

Only powered primary tests and two calibrated tails enter the integral.
When one power vanishes, the comparison also uses the bare degree-two
integrals. No detection assumption on top cohomology is needed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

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

/-- At either labelled cotangent the two first-order traces give the same
wall sum. The packet may retain other positive curve classes. -/
theorem packet_fan_psi (j l : Index X) (i : Fin 2) :
    G.integration.integrate 1 _ stable
        (EllipticPairHodge.packetClass X f jet Z (generator X d) hb
          ![Pi.single j 1, Pi.single l 1] *
          G.psi.psi 1 _ stable i) =
      G.integration.integrate 1 _ stable
        (classValue X G.forget G.sep G.psi H d j l 0 0 * G.psi.psi 1 _ stable i) := by
  rw [packet_pair_divisor X d hb f jet native L Z (.of_operations G) j l i,
    EllipticPairPrimaryDivisor.integral X _ _ _ _ H L hL d j l i,
    EllipticPairLinearTrace.walls]

/-- The unweighted primary integral agrees by the quadratic trace over
the nineteen top strata. -/
theorem packet_fan_integral (ops : EllipticPairTopVolumes.Operations G) (j l : Index X) :
    G.integration.integrate 1 _ stable
        (EllipticPairHodge.packetClass X f jet Z (generator X d) hb
          ![Pi.single j 1, Pi.single l 1]) =
      G.integration.integrate 1 _ stable (classValue X G.forget G.sep G.psi H d j l 0 0) := by
  rw [packet_pair_integral X d hb f jet native G L ops j l,
    EllipticPairPrimaryIntegral.integral X _ _ _ _ H L hL, EllipticPairQuadraticTrace.walls]

/-- The finite descendant evaluator on a native quadratic extension agrees
with the integrated fan at all nonnegative powers of the two markings. -/
theorem elliptic_pair_all (j l : Index X) (a b : ℕ)
    (ops : min a b = 0 → EllipticPairTopVolumes.Operations G) :
    PacketDescendant.descendant f jet stable Z G.psi G.integration (calibration X)
        (by decide) (generator X d) hb ![a, b] ![Pi.single j 1, Pi.single l 1] =
      G.integration.integrate 1 _ stable (classValue X G.forget G.sep G.psi H d j l a b) := by
  refine EllipticPairHodge.packet_tested X _ _ _ _ H L d j l a b f jet Z (zero_mem_window X)
    (by decide) hb (calibration X) ?_ ?_
    (fun k _ _ ↦ calibration_column X k d j) (fun k _ _ ↦ calibration_column X k d l)
  · intro hd
    by_cases ht : a + b = 2
    · rw [packet_fan_top X d hb f jet native H L Z G.elliptic_one j l a b ht]
    by_cases hz : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rw [show (![0, 0] : Fin 2 → ℕ) = (fun _ ↦ 0) by decide, G.psi.monomial_zero, mul_one, mul_one]
      exact packet_fan_integral X d hb f jet native G L H hL (ops rfl) j l
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, ![a, b] = Pi.single i 1 := by
      rcases show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    rw [hi, G.psi.monomial_single, pow_one]
    exact packet_fan_psi X d hb f jet native G L H hL j l i
  · intro _ i r s hm hd
    rw [packet_zero_bernoulli X d hb f jet native Z]
    simp only [Matrix.mulVec_single_one]
    by_cases hp : 0 < r + s
    · exact EllipticPairClassicalComparison.positive L Z X H hL (.of_operations G) _ r s hp hd
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
    rw [EllipticPairClassicalMoments.basis X L H hL i,
      show (![0, 0] : Fin 2 → ℕ) = (fun _ ↦ 0) by decide, G.psi.monomial_zero, mul_one]
    exact EllipticPairTopIntegral.bernoulli G L (ops (by omega)) X _

end AxiomaticGW.GKM.GeneratorProjection
