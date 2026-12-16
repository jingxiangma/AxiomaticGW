/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTopIntegral
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContraction
public import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # The twice-marked elliptic integral with one unit

At a unit insertion the smooth terms cancel against the separating terms.
Exchanging the two indices of the parallel-edge contribution leaves only
the diagonal symplectic identity. This cancellation takes place in the
Novikov quotient, before any particular curve coefficient is extracted.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

namespace EllipticPairQuadraticTrace

/-- With the first input equal to the unit, the trace only needs the diagonal
relation between the linear loop and the negative quadratic inverse coefficient. -/
theorem contraction_unit {K ι : Type*} [CommRing K] [Fintype ι] (L C : Matrix ι ι K)
    (B : ι → K) (hdiag : ∀ i, 2 * C i i + (L * L) i i = 0) :
    contraction L C 1 B = 0 := by
  have group (i : ι) (t : K) :
      (∑ j, ((t * L i j + C i j) * B j +
        12 * (L i i * L i j * B j + L i j * L j i * B j))) =
      (t + 12 * L i i) * (∑ j, L i j * B j) + (∑ j, C i j * B j) +
        12 * ∑ j, L i j * L j i * B j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    contraction L C 1 B =
        ∑ i, (24 * C i i * B i + 12 * ∑ j, L i j * L j i * B j) := by
      unfold contraction
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.one_apply, mul_one, group]
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h : ∑ j, L j i * L i j * B i = (L * L) i i * B i := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (L i j)]
      rw [h]
      linear_combination 12 * B i * hdiag i

end EllipticPairQuadraticTrace

open EquivariantCoefficients GiventalNovikovGraphAction GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)
open EllipticPairStabilization (stable)
open EllipticPairTopFrame (columns)
open EllipticPairTopContraction (mass mass_eq)

namespace SurfaceQuadratic

variable (X : SurfaceTarget) {E : ℕ}
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)

/-- The graph masses act as rational constants in the retained Novikov quotient. -/
local instance surfaceQuadraticUnitAlgebra : Algebra ℚ (Coefficients X.effective Coefficient E) :=
  rationalAlgebra X.effective Coefficient E

include jet in
/-- At equal indices the signed adjoint in order two is the original diagonal.
Comparing with the inverse leg gives the required quadratic identity. -/
theorem projectedCorrection_diagonal (i : Index X) :
    2 * projectedCorrection X E R i i +
      (projectedLoop X E R * projectedLoop X E R) i i = 0 := by
  have hs := QuadraticContraction.leg_two X jet i (Pi.single i 1)
  simp only [factors, Pi.single_apply, apply_ite (project X.effective E), map_zero,
    map_one, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    inverseLeg] at hs
  rw [mul_right_comm, QuadraticContraction.reciprocal X jet, one_mul] at hs
  rw [projectedCorrection, Matrix.sub_apply, Matrix.map_apply] at hs ⊢
  linear_combination hs

variable {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (ops : EllipticPairTopVolumes.Operations G)

include L ops in
/-- The nineteen top contributions commute with extraction at any retained
curve. Clearing the common cotangent volume gives the quadratic contraction. -/
theorem elliptic_integral (β : X.Curve) (hb : β ∈ X.effective.bounded E)
    (A B : Index X → NovikovSeries X.effective Coefficient) :
    G.integration.integrate 1 _ stable (graphClass jet β hb 1 Z ![A, B]) * 24 =
      coeffAt ⟨β, hb⟩ (EllipticPairQuadraticTrace.contraction
        (projectedLoop X E R) (projectedCorrection X E R)
        (fun i ↦ project X.effective E (A i)) (fun i ↦ project X.effective E (B i))) := by
  rw [graphClass, EllipticPairTopIntegral.integrate_graph_map G L ops, Finset.sum_mul]
  let f := fun j ↦ (factors jet).stratumCoefficient (columns j) ![A, B]
  let out := coeffAtLinear (K := Coefficient) (D := X.effective) ⟨β, hb⟩
  calc
    _ = out (∑ j, algebraMap ℚ (Coefficients X.effective Coefficient E) (mass j) * f j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change coeffAt ⟨β, hb⟩ (f j) * EllipticPairTopVolumes.volume j * 24 =
        coeffAt ⟨β, hb⟩ (algebraMap ℚ (Coefficients X.effective Coefficient E) (mass j) * f j)
      rw [mul_comm _ (f j), GiventalRefinementPacket.coeffAt_rational_mul, mass_eq]
      ring
    _ = _ := by unfold f; rw [quadratic_contraction]; rfl

include L ops in
/-- At every retained curve, including zero, the integrated two-marked class
vanishes when its first idempotent-coordinate input is the flat unit. -/
theorem elliptic_unit_integral (β : X.Curve) (hb : β ∈ X.effective.bounded E)
    (A : Index X → NovikovSeries X.effective Coefficient) :
    G.integration.integrate 1 _ stable
      (graphClass jet β hb 1 Z ![1, A]) = 0 := by
  apply mul_right_cancel₀ (by norm_num : (24 : Coefficient) ≠ 0)
  rw [zero_mul, elliptic_integral X jet G L ops]
  simp only [Pi.one_apply, map_one, ← Pi.one_def,
    EllipticPairQuadraticTrace.contraction_unit _ _ _ (projectedCorrection_diagonal X jet)]
  exact map_zero (coeffAtLinear (K := Coefficient) (D := X.effective) ⟨β, hb⟩)

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

variable (X : SurfaceTarget)

/-- Rational graph masses in the first positive energy window. -/
local instance quadraticUnitAlgebra : Algebra ℚ (Window X Coefficient) :=
  SurfaceQuadratic.surfaceQuadraticUnitAlgebra X

/-- Diagonal correction for the certified first-window jet. -/
theorem projectedCorrection_diagonal (i : Index X) :
    2 * projectedCorrection X i i + (projectedLoop X * projectedLoop X) i i = 0 :=
  SurfaceQuadratic.projectedCorrection_diagonal X (certified_two X) i

variable {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (R : EllipticPairTopVolumes.Operations G)

include L R in
/-- At every retained curve, including zero, the integrated two-marked class
vanishes when its first idempotent-coordinate input is the flat unit. -/
theorem elliptic_unit_integral (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))
    (A : Index X → NovikovSeries X.effective Coefficient) :
    G.integration.integrate 1 _ stable
      (graphClass (certified_two X) β hb 1 Z ![1, A]) = 0 :=
  SurfaceQuadratic.elliptic_unit_integral X (certified_two X) G L R β hb A

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
