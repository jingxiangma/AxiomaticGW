/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceSeparatingConvolution
public import AxiomaticGW.GKM.GiventalDimensionOneSewing

/-! # The four-point restriction as a separating cut

On both three-point components the grading eliminates every decorated
stratum except the fundamental class. The remaining coefficients use the
moving Frobenius theory with a single shared colour at the node.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open TautologicalStratum GiventalNovikovEdge GiventalNovikovJet GiventalGraphAction
open GiventalNodeFactorization (insertFlag)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}

/-- Rational vertex weights in the quotient used on both three-point components. -/
local instance surfaceFourPointCutRat : Algebra ℚ (Coefficients D K E) :=
  rationalAlgebra D K E

/-- The ordered two-plus-two boundary of the fixed-curve graph class agrees
with the cut formed before extracting the curve coefficient. -/
theorem fourPoint_cut (c : Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (Z : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis (fundamental 0 _ (StableArity.separating
      StableArity.zero_option_fin_two StableArity.zero_option_fin_two))) = 1)
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ StableArity.zero_option_fin_two)) = 1)
    (a : Fin 2 ⊕ Fin 2 → ι → NovikovSeries D K) :
    C.separating 0 0 (Fin 2) (Fin 2) StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two (graphClass c β hb 0 Z a) =
      separatingCut c β hb V V (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  classical
  let f := fundamental 0 _ StableArity.zero_option_fin_two
  have hf {dec : DecidableEq (Option (Fin 2))} : f ∈ boundedStrata (Option (Fin 2)) 0 n :=
    (mem_boundedStrata ..).mpr ((fundamental_codimension ..).trans_le (Nat.zero_le _))
  have vanish (x : TautologicalStratum 0 (Option (Fin 2))) (hx : x ≠ f) :
      V.map (StrataModule.basis x) = 0 := by
    apply C.eq_zero_of_dimension_lt 0 _ StableArity.zero_option_fin_two _ _ (V.map_basis_degree x)
    norm_num only [StableArity.dimension, Fintype.card_option, Fintype.card_fin]
    exact lt_of_not_ge fun h ↦ hx (Factors.eq_fundamental_of_codimension_zero _ x h)
  rw [GiventalDimensionOneSewing.fourPoint c β hb Z hz, separatingCut,
    Finset.sum_eq_single_of_mem f hf, Finset.sum_eq_single_of_mem f hf]
  · have flag (i : ι) (b : Fin 2 → ι → NovikovSeries D K) :
        (fun s j ↦ project D E (insertFlag i b s j)) =
          insertFlag i (fun s j ↦ project D E (b s j)) := by
      funext s j
      cases s with
      | none =>
        simp only [insertFlag, Option.elim'_none, Pi.single_apply]
        split <;> simp only [map_one, map_zero]
      | some s => rfl
    simp only [f, hv, fundamental_eq_topological, flag, Function.comp_apply, mul_assoc,
      ← Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
  · intro y _ hy
    rw [vanish y hy, TensorProduct.tmul_zero, smul_zero]
  · intro x _ hx
    simp only [vanish x hx, TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]

end AxiomaticGW.GKM.GiventalNovikovGraphAction
