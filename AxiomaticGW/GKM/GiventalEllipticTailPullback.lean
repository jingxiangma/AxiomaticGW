/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTailGeometryData
public import AxiomaticGW.GKM.GiventalDimensionOneSewing
public import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # The separating boundary of the twice-marked elliptic graph sum

The ordered normalization is the product of a one-dimensional elliptic
factor and the three-point rational curve. Only the fundamental stratum
and five divisor strata can survive the restriction. The two old legs lie
on the rational factor, while the node contributes a negative cotangent.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTailGeometry

open TautologicalStratum GiventalGraphAction GiventalEllipticTwoFrame
open GiventalNodeFactorization (loop)
open StableArity (zero_option_fin_two)
open scoped TensorProduct

variable {A ι W K : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K} {n : ℕ}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)

local notation "pair" => (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
local notation "split" => handleStable.separating zero_option_fin_two
local notation "kappa" => kappaGenerator 1 _ handleStable 1
local notation "node" => oneVertex 1 _ handleStable 0 (Pi.single none 1)
local notation "cutLoop" => loop (StableArity.double_option_iff.mpr handleStable)

private theorem cut (d : ℕ) (hd : 1 < d) (x : C.H 1 (Fin 2))
    (hx : x ∈ (C.H 1 (Fin 2)).degree d) : (pull C).toLinearMap x = 0 := by
  have h : (C.rename 1 _ _ split stable pair).symm x =
      C.rename 1 _ _ stable split (pair).symm x := by
    apply (C.rename 1 _ _ split stable pair).injective
    rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.trans_apply, ← C.rename_trans,
      Equiv.symm_trans_self, C.rename_refl]
    rfl
  simp only [pull, AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, h]
  apply GiventalDimensionOneSewing.tensor_zero_above_dimensions handleStable zero_option_fin_two _
    (C.separating_degree 1 0 _ _ _ _ d _ (C.rename_degree 1 _ _ _ _ (pair).symm d x hx))
  simpa only [show StableArity.dimension 1 (Option (Fin 0)) = 1 by decide,
    show StableArity.dimension 0 (Option (Fin 2)) = 0 by decide, add_zero] using hd

/-- Relabelling the two external states and then restricting the graph
class gives the pullback in the component order of the CohFT law. -/
theorem split_graph (J : Factors n A ι W) (out : A → K) (a : Fin 0 ⊕ Fin 2 → W) :
    C.separating 1 0 _ _ handleStable zero_option_fin_two
      (J.graphClass out 1 G.ellipticSplit a) =
    pull C (J.graphClass out 1 Z (a ∘ (pair).symm)) := by
  rw [← J.graphClass_relabel out G.ellipticSplit Z split stable pair G.elliptic_relabel,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  simp only [pull, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]

/-- Divisor expansion for a graph action with any additive output. The
coefficients are in the order fundamental, kappa, node cotangent and loop. -/
theorem pull_eq (J : Factors n A ι W) (hn : 1 ≤ n) (out : A →+ K) (a : Fin 2 → W)
    (hk : pull C (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) =
      G.ellipticComponent.map (StrataModule.basis kappa) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2))))
    (hp : ∀ i, pull C (Z.map (StrataModule.basis (psi i))) = 0)
    (ht : pull C (Z.map (StrataModule.basis tail)) =
      -(G.ellipticComponent.map (StrataModule.basis node) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))))
    (hi : pull C (Z.map (StrataModule.basis irreducible)) =
      G.ellipticComponent.map (StrataModule.basis (cutLoop).stratum) ⊗ₜ[K]
        (1 : C.H 0 (Option (Fin 2)))) :
    pull C (J.graphClass out 1 Z a) =
      out (J.stratumCoefficient (fundamental 1 _ stable) a) •
        ((1 : C.H 1 (Option (Fin 0))) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))) +
      out (J.stratumCoefficient (kappaGenerator 1 _ stable 1) a) •
        (G.ellipticComponent.map (StrataModule.basis kappa) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))) +
      out (-J.stratumCoefficient tail a) •
        (G.ellipticComponent.map (StrataModule.basis node) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))) +
      out (J.stratumCoefficient irreducible a) •
        (G.ellipticComponent.map (StrataModule.basis (cutLoop).stratum) ⊗ₜ[K]
        (1 : C.H 0 (Option (Fin 2)))) := by
  change (pull C).toLinearMap (J.graphClass out 1 Z a) = _
  rw [GiventalBoundaryPrecision.map_sum_at J hn out Z a _ cut,
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2)) from Subsingleton.elim _ _,
    sum_frame]
  simp only [AlgHom.toLinearMap_apply, G.elliptic_one, map_one, hk, hp, ht, hi, smul_zero,
    add_zero, smul_neg, map_neg, neg_smul, ← Algebra.TensorProduct.one_def]
  abel

end AxiomaticGW.GKM.GiventalEllipticTailGeometry
