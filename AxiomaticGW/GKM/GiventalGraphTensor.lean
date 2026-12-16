/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphNaturality
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Multilinearity of the complete Givental graph expression

Every external leg acts linearly in its own insertion. Vertex and edge
weights act by scalars on the tensor product of the leg functionals.
The colour and graph sums, coefficient extraction and realization
therefore produce an actual multilinear cohomology-valued map.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction.Factors

variable {K L ι W : Type*} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
  [Algebra L K] [AddCommMonoid W] [Module L W] [Fintype ι]
variable {N g : ℕ} {S : Type} [Fintype S] {C : StableCurveCohomology L}

/-- The normalized tensor of a decorated graph, summed over every assignment of colours. -/
def coefficientTensor (J : Factors N K ι W) (ℓ : ℕ → ι → W →ₗ[L] K) (G : DecoratedStableGraph S) :
    MultilinearMap L (fun _ : S ↦ W) K :=
  algebraMap ℚ K (G.automorphismCount : ℚ)⁻¹ • ∑ c : Fin G.graph.vertexCount → ι,
    ((∏ v, J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
      ∏ j, J.edge (G.halfEdgePsiPower j 0) (G.halfEdgePsiPower j 1)
        (c (G.graph.endpoint j 0)) (c (G.graph.endpoint j 1))) •
      (MultilinearMap.mkPiAlgebra L S K).compLinearMap
        (fun s ↦ ℓ (G.legPsiPower s) (c (G.graph.legVertex s)))

omit [Algebra ℚ L] in
theorem coefficientTensor_apply (J : Factors N K ι W) (ℓ : ℕ → ι → W →ₗ[L] K)
    (hℓ : ∀ p i w, J.leg p i w = ℓ p i w) (G : DecoratedStableGraph S) (a : S → W) :
    J.coefficientTensor ℓ G a = J.coefficient G a := by
  simp only [coefficientTensor, smul_apply, sum_apply, smul_eq_mul,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, coefficient, colored, hℓ]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_right_comm]

/-- The multilinear graph coefficient on a decorated isomorphism class. -/
def stratumTensor (J : Factors N K ι W) (ℓ : ℕ → ι → W →ₗ[L] K)
    (hℓ : ∀ p i w, J.leg p i w = ℓ p i w) (x : TautologicalStratum g S) :
    MultilinearMap L (fun _ : S ↦ W) K :=
  Quotient.liftOn x (fun G ↦ if G.1.codimension ≤ N then J.coefficientTensor ℓ G.1 else 0)
    fun G H h ↦ by
      obtain ⟨φ⟩ := h
      by_cases hd : G.1.codimension ≤ N
      · simp only [← φ.codimension_eq, if_pos hd]
        ext a
        rw [J.coefficientTensor_apply ℓ hℓ, J.coefficientTensor_apply ℓ hℓ, J.coefficient_iso φ hd]
      · simp only [← φ.codimension_eq, if_neg hd]

omit [Algebra ℚ L] in
theorem stratumTensor_apply (J : Factors N K ι W) (ℓ : ℕ → ι → W →ₗ[L] K)
    (hℓ : ∀ p i w, J.leg p i w = ℓ p i w) (x : TautologicalStratum g S) (a : S → W) :
    J.stratumTensor ℓ hℓ x a = J.stratumCoefficient x a := by
  induction x using Quotient.inductionOn with
  | h G =>
    change (if G.1.codimension ≤ N then _ else (0 : MultilinearMap L (fun _ : S ↦ W) K)) a =
      if G.1.codimension ≤ N then _ else _
    split <;> first | exact J.coefficientTensor_apply ℓ hℓ G.1 a | rfl

/-- The complete cohomology-valued multilinear graph sum, with one state at each marking. -/
def graphTensor (J : Factors N K ι W) (ℓ : ℕ → ι → W →ₗ[L] K)
    (hℓ : ∀ p i w, J.leg p i w = ℓ p i w) (out : K →ₗ[L] L)
    (g : ℕ) (Z : StrataRealization C g S) : MultilinearMap L (fun _ : S ↦ W) (C.H g S) := by
  classical
  exact ∑ x ∈ TautologicalStratum.boundedStrata S g N,
    (out.compMultilinearMap (J.stratumTensor ℓ hℓ x)).smulRight (Z.map (StrataModule.basis x))

/-- Evaluating the tensor recovers the original graph expression at the supplied states. -/
theorem graphTensor_apply (J : Factors N K ι W) (ℓ : ℕ → ι → W →ₗ[L] K)
    (hℓ : ∀ p i w, J.leg p i w = ℓ p i w) (out : K →ₗ[L] L)
    (g : ℕ) (Z : StrataRealization C g S) (a : S → W) :
    J.graphTensor ℓ hℓ out g Z a = J.graphClass out g Z a := by
  classical
  simp only [graphTensor, graphClass, sum_apply, MultilinearMap.smulRight_apply,
    LinearMap.compMultilinearMap_apply, stratumTensor_apply]

/-- Transport of the input tensor labels agrees with renaming the cohomology-valued output. -/
theorem graphTensor_relabel {T : Type} [Fintype T] (J : Factors N K ι W)
    (ℓ : ℕ → ι → W →ₗ[L] K) (hℓ : ∀ p i w, J.leg p i w = ℓ p i w) (out : K →ₗ[L] L)
    (Z : StrataRealization C g S) (Z' : StrataRealization C g T)
    (hS : StableArity g S) (hT : StableArity g T) (e : S ≃ T)
    (hZ : Z.RelabelCompatible Z' hS hT e) :
    (C.rename g S T hS hT e).toLinearMap.compMultilinearMap
      ((J.graphTensor ℓ hℓ out g Z).domDomCongr e) = J.graphTensor ℓ hℓ out g Z' := by
  ext a
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    graphTensor_apply]
  exact J.graphClass_relabel out Z Z' hS hT e hZ a

end AxiomaticGW.GKM.GiventalGraphAction.Factors
