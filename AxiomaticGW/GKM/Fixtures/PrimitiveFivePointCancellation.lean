/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFivePointBoundary
public import AxiomaticGW.GKM.Fixtures.PrimitiveFivePointSmooth
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticAdjoint
public import AxiomaticGW.GKM.GiventalFivePointTopExtraction
public import AxiomaticGW.GKM.GiventalFivePointUnitContraction

/-! # The weighted five-point graph with a flat unit

The ten decorated edges and fifteen trees combine with the smooth
contribution in the moving basis. The cancellation holds before extracting
any curve coefficient, including the constant term.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients GiventalNovikovGraphAction GiventalNovikovEdge
open GiventalFivePointTopIntegral GiventalFivePointUnitAlgebra
open BlowupQuantumIdempotents (Index)

namespace SurfaceQuadratic

variable (X : SurfaceTarget) {E : ℕ}
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient)

/-- The coefficient of a labelled stratum includes its rational graph weight. -/
local instance fivePointUnitRat : Algebra ℚ (Coefficients X.effective Coefficient E) :=
  rationalAlgebra X.effective Coefficient E

local notation "π" => project X.effective E
local notation "J" => factors jet

/-- With the first insertion equal to the unit in idempotent coordinates the
five-point weighted graph sum vanishes over the entire Novikov quotient. -/
theorem fivePoint_unit_weight (ha : a 0 = 1) :
    weight (fun x ↦ (J).stratumCoefficient x a) = 0 := by
  rw [weight, fivePoint_smooth]
  simp only [fivePoint_branch, fivePoint_fork]
  apply sum_unit (fun i ↦ π (g i)) (projectedLoop X E R) (projectedCorrection X E R)
    (projectedCorrection_adjoint X jet) (fun i d k ↦ (J).leg d i (a k))
  · intro i
    rw [ha, leg_zero, Pi.one_apply, map_one]
  · intro i k
    simp only [leg_zero]
    exact GiventalUnitBoundary.leg_one jet (by decide) i (a k)
  · intro i k
    simp only [leg_zero]
    exact QuadraticContraction.leg_two X jet i (a k)

/-- The weighted coefficient vanishes at the specified curve, without
assuming that coefficient extraction preserves products. -/
theorem fivePoint_unit_coefficient (ha : a 0 = 1)
    (β : X.Curve) (hb : β ∈ X.effective.bounded E) :
    weight (fun x ↦ coeffAt ⟨β, hb⟩ ((J).stratumCoefficient x a)) = 0 := by
  let out := (coeffAtLinear (K := Coefficient) (D := X.effective) (E := E)
    ⟨β, hb⟩).toAddMonoidHom
  change weight (fun x ↦ out ((J).stratumCoefficient x a)) = 0
  rw [← map_weight, fivePoint_unit_weight X jet a ha, map_zero]

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

/-! ## Specialization to the first positive window -/

variable (X : SurfaceTarget) (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient)

/-- The coefficient of a labelled stratum includes its rational graph weight. -/
local instance fivePointUnitAlgebra : Algebra ℚ (Window X Coefficient) :=
  rationalAlgebra X.effective Coefficient (bound X)

local notation "J" => factors (certified_two X)

/-- With the first insertion equal to the unit in idempotent coordinates the
five-point weighted graph sum vanishes over the entire Novikov quotient. -/
theorem fivePoint_unit_weight (ha : a 0 = 1) :
    weight (fun x ↦ (J).stratumCoefficient x a) = 0 :=
  SurfaceQuadratic.fivePoint_unit_weight X (certified_two X) a ha

/-- The weighted coefficient vanishes at the specified curve, without
assuming that coefficient extraction preserves products. -/
theorem fivePoint_unit_coefficient (ha : a 0 = 1)
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X)) :
    weight (fun x ↦ coeffAt ⟨β, hb⟩ ((J).stratumCoefficient x a)) = 0 :=
  SurfaceQuadratic.fivePoint_unit_coefficient X (certified_two X) a ha β hb

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
