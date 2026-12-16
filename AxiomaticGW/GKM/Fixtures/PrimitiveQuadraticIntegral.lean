/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTopIntegral
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContraction
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContraction
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticExtraction
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticPair
public import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # Integrating the primitive two-marked graph action

Only the nineteen top strata survive the dimension cut. Rational masses
commute with extraction of a fixed Novikov coefficient. This permits the
entire contraction, including the inverse legs, to run in the quotient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalNovikovGraphAction GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)
open EllipticPairStabilization (stable)
open EllipticPairHodge (packetClass)
open EllipticPairTopFrame (columns)
open EllipticPairTopContraction (mass mass_eq)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (R : EllipticPairTopVolumes.Operations G)
    (d : Fin (count X)) (j l : Index X)

/-- The rational masses lift to the energy quotient before curve extraction. -/
local instance primitiveQuadraticIntegralRat : Algebra ℚ (Window X Coefficient) :=
  rationalAlgebra X.effective Coefficient (bound X)

private theorem coefficient_curve (x : Window X Coefficient) :
    (equiv X Coefficient x).snd d = coeffAt ⟨curve X d, curve_mem X d⟩ x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (coeffAt_project ⟨curve X d, curve_mem X d⟩ f).symm

private theorem extract_masses (f : Fin 19 → Window X Coefficient) :
    (∑ r, coeffAt ⟨curve X d, curve_mem X d⟩ (f r) * EllipticPairTopVolumes.volume r) =
    (equiv X Coefficient (∑ r, algebraMap ℚ (Window X Coefficient) (mass r) * f r)).snd d /
      24 := by
  rw [coefficient_curve, eq_div_iff (by norm_num : (24 : Coefficient) ≠ 0), Finset.sum_mul]
  change _ = coeffAtLinear ⟨curve X d, curve_mem X d⟩ (∑ r, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change _ = coeffAt ⟨curve X d, curve_mem X d⟩
    (algebraMap ℚ (Window X Coefficient) (mass r) * f r)
  rw [mul_comm _ (f r), GiventalRefinementPacket.coeffAt_rational_mul, mass_eq]
  ring

private theorem transported :
    (fun s ↦ forwardSeries X *ᵥ fun i ↦ NovikovSeries.C X.effective
      ((![Pi.single j 1, Pi.single l 1] : Fin 2 → Index X → Coefficient) s i)) =
      ![Matrix.col (forwardSeries X) j, Matrix.col (forwardSeries X) l] := by
  have hs (k : Index X) :
      (fun i ↦ NovikovSeries.C X.effective ((Pi.single k 1 : Index X → Coefficient) i)) =
        Pi.single k (1 : NovikovSeries X.effective Coefficient) := by
    funext i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C X.effective), map_one, map_zero]
  funext s
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
    hs, mulVec_single_one]

include L R in
private theorem integrated_packet :
    G.integration.integrate 1 _ stable (packetClass X (frame X) (certified_two X) Z (curve X d)
      (curve_mem X d) ![Pi.single j 1, Pi.single l 1]) =
    (equiv X Coefficient (∑ r, algebraMap ℚ (Window X Coefficient) (mass r) *
      (factors (certified_two X)).stratumCoefficient (columns r)
        ![Matrix.col (forwardSeries X) j, Matrix.col (forwardSeries X) l])).snd d / 24 := by
  rw [packetClass, GiventalNovikovFrame.Certified.surfaceClass, transported,
    GiventalNovikovGraphAction.graphClass, EllipticPairTopIntegral.integrate_graph_map G L R]
  exact extract_masses X d _

include L R in
/-- All graph contributions to the unweighted integral, including both
two-node strata, reduce to one explicit sum over oriented edges. -/
theorem packet_pair_integral :
    G.integration.integrate 1 _ stable (packetClass X (frame X) (certified_two X) Z (curve X d)
      (curve_mem X d) ![Pi.single j 1, Pi.single l 1]) =
    EllipticPairQuadraticTrace.value X (direction X d)
      ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  rw [integrated_packet X G L R, quadratic_contraction]
  exact contraction_curve X d j l

end AxiomaticGW.GKM.PrimitiveNovikovWindow
