/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphSum

/-! # Connected graph sums with diagonal edge factors

In a fixed-point frame where each retained edge coefficient is diagonal,
each connected graph has a single idempotent index. The decorated
automorphism order remains the one for the original labelled graph.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction.Factors

variable {K ι W : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι]
    {S : Type} [Fintype S] {N : ℕ}

/-- A nonconstant colouring crosses an off-diagonal edge and contributes zero. -/
theorem coefficient_of_diagonal (J : Factors N K ι W)
    (hedge : ∀ p q, p + q + 1 ≤ N → ∀ i j, i ≠ j → J.edge p q i j = 0)
    (G : DecoratedStableGraph S) (hd : G.codimension ≤ N) (a : S → W) :
    J.coefficient G a = algebraMap ℚ K (G.automorphismCount : ℚ)⁻¹ *
      ∑ i, J.colored G (fun _ ↦ i) a := by
  classical
  unfold coefficient
  congr 1
  symm
  let v : Fin G.graph.vertexCount := ⟨0, G.graph.vertexCount_pos⟩
  apply Fintype.sum_of_injective (fun i (_ : Fin G.graph.vertexCount) ↦ i)
  · exact fun _ _ h ↦ congrFun h v
  · intro c hc
    by_contra h
    have he (j : Fin G.graph.edgeCount) :
        c (G.graph.endpoint j 0) = c (G.graph.endpoint j 1) := by
      by_contra hj
      apply h
      rw [colored, Finset.prod_eq_zero (Finset.mem_univ j)
        (hedge _ _ (((jet_bounds G).2.2 j).trans hd) _ _ hj), mul_zero]
    apply hc
    refine ⟨c v, ?_⟩
    funext w
    change c v = c w
    induction G.graph.connected v w with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := step
      · exact ih.trans (he j)
      · exact ih.trans (he j).symm
  · intro i
    rfl

end AxiomaticGW.GKM.GiventalGraphAction.Factors
