/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointFrame
public import AxiomaticGW.GKM.GiventalFivePointGeometry
public import AxiomaticGW.GKM.GiventalDimensionOneSewing
import AxiomaticGW.GKM.GiventalBoundaryPrecision

/-! # Restriction of the five-point rational graph sum

Only terms through divisor degree survive on the normalization. Keeping
the coefficient map additive lets the node sign pass through extraction
of an individual curve coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointGeometry

open TautologicalStratum GiventalGraphAction GiventalFivePointLabels
open StableArity (zero_option_fin_two)
open scoped TensorProduct

variable {A ι W K : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K} {n : ℕ}
    {Z : StrataRealization C 0 Marks} {V : StrataRealization C 0 (Option (Fin 3))}
    {U : StrataRealization C 0 (Option (Fin 2))}

local notation "cutMap" => C.separating 0 0 (Fin 3) (Fin 2) main zero_option_fin_two

private theorem cut (d : ℕ) (hd : 1 < d) (x : C.H 0 Marks)
    (hx : x ∈ (C.H 0 Marks).degree d) : (cutMap).toLinearMap x = 0 := by
  apply GiventalDimensionOneSewing.tensor_zero_above_dimensions main zero_option_fin_two _
    (C.separating_degree 0 0 _ _ _ _ d x hx)
  simpa only [show StableArity.dimension 0 (Option (Fin 3)) = 1 by decide,
    show StableArity.dimension 0 (Option (Fin 2)) = 0 by decide, add_zero] using hd

/-- Class-valued restriction along the split of three and two marks.
The three old cotangents and the three nested divisors keep their labels. -/
theorem pull_eq (G : Geometry Z V U) (J : Factors n A ι W) (hn : 1 ≤ n) (out : A →+ K)
    (a : Marks → W) :
    cutMap (J.graphClass out 0 Z a) =
      out (J.stratumCoefficient (fundamental 0 _ total) a) •
        ((1 : C.H 0 (Option (Fin 3))) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))) +
      out (J.stratumCoefficient (kappaGenerator 0 _ total 1) a) •
        (V.map (StrataModule.basis (kappaGenerator 0 _ main 1)) ⊗ₜ[K] 1) +
      (∑ i : Fin 3, out (J.stratumCoefficient (psi (.inl i)) a) •
        (V.map (StrataModule.basis (mainPsi (some i))) ⊗ₜ[K] 1)) +
      out (-J.stratumCoefficient tail a) •
        (V.map (StrataModule.basis (mainPsi none)) ⊗ₜ[K] 1) +
      ∑ i, out (J.stratumCoefficient (nested i) a) •
        (V.map (StrataModule.basis (GiventalFivePointLabels.inner i)) ⊗ₜ[K] 1) := by
  change (cutMap).toLinearMap (J.graphClass out 0 Z a) = _
  rw [GiventalBoundaryPrecision.map_sum_at J hn out Z a _ cut, GiventalFivePointFrame.sum_frame]
  simp only [AlgHom.toLinearMap_apply, fundamental_pull G, kappa_pull G, psi_left_pull G,
    psi_right_pull G, tail_pull G, nested_pull G, crossed_pull G, smul_zero, Finset.sum_const_zero,
    add_zero, smul_neg, map_neg, neg_smul, ← Algebra.TensorProduct.one_def]

end AxiomaticGW.GKM.GiventalFivePointGeometry
