/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Transporting the inverse metric at two ordered node flags

The columns of `P` are the submitted basis vectors in idempotent coordinates.
A diagonal inverse metric with entries `h` therefore has submitted-basis
matrix `Q * diagonal h * Qᵀ`, where `P * Q = 1`. Applying any bilinear
observable to the ordered flags gives equal contractions in these two bases.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNodeBasisTransport
open Matrix
variable {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]

/-- Entries of the inverse change of basis express each idempotent as a
linear combination of the submitted columns. -/
theorem column_expansion (P Q : Matrix ι ι A) (pq : P * Q = 1) (i : ι) :
    ∑ j, Q j i • (P *ᵥ Pi.single j 1) = Pi.single i 1 := by
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, mulVec_single_one, col_apply, smul_eq_mul]
  calc ∑ j, Q j i * P k j = (P * Q) k i := by
         simp only [mul_apply]
         apply Finset.sum_congr rfl
         intro j _
         exact mul_comm _ _
       _ = (Pi.single i 1 : ι → A) k := by rw [pq, one_apply, Pi.single_apply]

/-- Contraction of any bilinear observable on the two ordered flags is invariant
under the submitted change of basis. Other insertions may have already been
fixed when constructing the bilinear map. -/
theorem contract (P Q : Matrix ι ι A) (pq : P * Q = 1) (h : ι → A)
    (B : (ι → A) →ₗ[A] (ι → A) →ₗ[A] A) :
    ∑ i, h i * B (Pi.single i 1) (Pi.single i 1) =
      ∑ j, ∑ k, (Q * diagonal h * Qᵀ) j k *
        B (P *ᵥ Pi.single j 1) (P *ᵥ Pi.single k 1) := by
  let summand (i j k : ι) :=
    (Q j i * h i * Q k i) * B (P *ᵥ Pi.single j 1) (P *ᵥ Pi.single k 1)
  have expand (i : ι) : h i * B (Pi.single i 1) (Pi.single i 1) =
      ∑ j, ∑ k, summand i j k := by
    conv_lhs => rw [← column_expansion P Q pq i]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [summand]
    ring
  rw [Finset.sum_congr rfl (fun i _ ↦ expand i), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_apply]
  simp only [summand, mul_diagonal, transpose_apply, Finset.sum_mul]

end AxiomaticGW.GKM.GiventalNodeBasisTransport
