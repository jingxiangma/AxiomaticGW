/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairHodge

/-! # Contracting the genus-one fixed-point projectors

The inverse Euler factor in the two-marking contraction cancels the Euler
normalization of the elliptic projector. The remaining sum evaluates the
diagonal Hodge CohFT before integration, with either label order.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticPairStabilization (stable)
open BlowupQuantumIdempotents (Index)
open HodgeCohFT (HodgeChernPolynomial tangentTwist)
open SurfaceHodgeCohFT (tangentUnit)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (H : HodgeChernPolynomial C) (p : Index X)

/-- The Euler-normalized elliptic vertex with the same fixed-point
idempotent at every flag. -/
def projector {S : Type} [Fintype S] (s : StableArity 1 S) : C.H 1 S :=
  (request X).euler p •
    (SurfaceHodgeCohFT.theory X H).omega 1 S s (fun _ ↦ Pi.single p 1)

/-- The normalized projector pulls back to the projector with one more flag. -/
theorem forget_projector :
    C.forget 1 _ stable (projector X H p stable) = projector X H p stable.option := by
  simp only [projector, map_smul, EllipticCoverHodge.projector,
    (tangentTwist H (tangentUnit X p)).forget]

variable (A B : Index X → Coefficient) (y : C.H 1 (Fin 2))

/-- Contract a first-slot state with the inverse-Euler-weighted second slot,
leaving the common stable-curve decoration untouched. -/
theorem contract_first :
    ∑ i, (A i * (B i / (request X).euler i)) • (projector X H i stable * y) =
      (SurfaceHodgeCohFT.theory X H).omega 1 (Fin 2) stable ![A, B] * y := by
  rw [SurfaceHodgeCohFT.theory, HodgeCohFT.theory, DiagonalCohFT.theory_omega, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  simp only [projector, EllipticCoverHodge.projector, smul_mul_assoc, smul_smul,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, mul_assoc,
    div_mul_cancel₀ _ he, Units.inv_mul, mul_one]

/-- The same diagonal contraction with the ordered states reversed. -/
theorem contract_second :
    ∑ i, (A i * (B i / (request X).euler i)) • (projector X H i stable * y) =
      (SurfaceHodgeCohFT.theory X H).omega 1 (Fin 2) stable ![B, A] * y := by
  rw [← contract_first X H B A y]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (A i) (B i)]

end AxiomaticGW.GKM.EllipticPairHodge
