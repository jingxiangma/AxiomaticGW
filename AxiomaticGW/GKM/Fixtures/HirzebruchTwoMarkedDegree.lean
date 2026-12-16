/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.StableCurve

/-! # Extracting one codimension of a one-marked genus-two class -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedDegree

variable {R : Type} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}

local notation "M" => C.H 2 (Fin 1)

/-- The homogeneous projection in the original cohomology algebra. -/
def part (n : ℕ) : M →ₗ[R] M :=
  GradedAlgebra.proj (M).degree n

theorem part_eq (n : ℕ) {k : ℕ} {z : M} (hz : z ∈ (M).degree k) :
    part n z = if k = n then z else 0 := by
  split
  · next h => subst k; exact DirectSum.decompose_of_mem_same _ hz
  · next h => exact DirectSum.decompose_of_mem_ne _ hz h

theorem part_mem (n : ℕ) (z : M) : part n z ∈ (M).degree n :=
  (DirectSum.decompose (M).degree z n).property

end AxiomaticGW.GKM.HirzebruchTwoMarkedDegree
