/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveBridge
public import AxiomaticGW.GKM.GiventalDiagonalGraph

/-! # Primitive splitting on decorated isomorphism classes

First isolate constant colorings by retaining only diagonal edge entries.
Then the primitive product rule identifies the complementary sum with
the ordered changes of color across a separating edge. Both sums descend
through the original decorated graph quotient with its symmetry divisor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveOrbit

open GiventalNovikovEdge (Coefficients rationalAlgebra)
open GiventalNovikovGraphAction (coeffAt)
open GiventalPrimitiveBridge (Diagonal colors bridge colors_at_edge)
open GiventalGraphAction (Factors)

variable {B K ι W : Type*} [AddCancelCommMonoid B] [CommRing K]
    [Fintype ι] [DecidableEq ι]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {β : B} (hb : β ∈ D.bounded E)
    (J : Factors N (Coefficients D K E) ι W)
    {S : Type} [Fintype S] (G : DecoratedStableGraph S) (a : S → W)

/-- Restrict a graph weight to equal colors at both ends of every edge.
This is a device for summation, with no assertion about the CohFT axioms. -/
def diagonal : Factors N (Coefficients D K E) ι W where
  vertex := J.vertex
  leg := J.leg
  edge p q i j := if i = j then J.edge p q i j else 0
  swap p q h i j := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, if_pos rfl, J.swap p q h]
    · rw [if_neg hij, if_neg (Ne.symm hij)]

variable [Algebra ℚ K]

/-- Use the original graph action’s rational algebra on the energy quotient. -/
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- One primitive coefficient per constant coloring. -/
def constantColors : K :=
  algebraMap ℚ K (G.automorphismCount : ℚ)⁻¹ *
    ∑ i, coeffAt ⟨β, hb⟩ (J.colored G (fun _ ↦ i) a)

/-- Distinguish an edge before dividing by the order of the original
automorphism group. Symmetric choices thus carry their correct multiplicity. -/
def bridges : K :=
  algebraMap ℚ K (G.automorphismCount : ℚ)⁻¹ * ∑ e, bridge hb J G a e

/-- Connectedness leaves one sum over the state-space basis. -/
theorem constant_eq (hd : G.codimension ≤ N) :
    coeffAt ⟨β, hb⟩ ((diagonal J).coefficient G a) = constantColors hb J G a := by
  rw [Factors.coefficient_of_diagonal (diagonal J) (by
      intro p q _ i j hij
      simp only [diagonal, if_neg hij]) G hd, GiventalPrimitiveCoefficient.rat_mul,
    GiventalPrimitiveCoefficient.sum]
  simp only [constantColors, Factors.colored, diagonal, if_true]

variable [DecidableEq B] (hJ : Diagonal J) (hne : β ≠ 0)
    (hs : D.splittings β = {(0, β), (β, 0)})

include hJ hne hs in
/-- The split is exact on each graph, including graphs with loops. -/
theorem coefficient (hd : G.codimension ≤ N) :
    coeffAt ⟨β, hb⟩ (J.coefficient G a) = constantColors hb J G a + bridges hb J G a := by
  rw [Factors.coefficient, GiventalPrimitiveCoefficient.rat_mul, GiventalPrimitiveCoefficient.sum,
    colors hb J G a hJ hd hne hs, mul_add]
  simp only [constantColors, bridges, colors_at_edge hb J G a hJ hd]

include hJ hne hs in
/-- The bridge sum respects permutations of edges and reversals of flags. -/
theorem bridges_iso {H : DecoratedStableGraph S} (φ : G.Iso H) (hd : G.codimension ≤ N) :
    bridges hb J G a = bridges hb J H a := by
  have hd' : H.codimension ≤ N := φ.codimension_eq ▸ hd
  have h := congrArg (coeffAt ⟨β, hb⟩) (J.coefficient_iso φ hd a)
  rw [coefficient hb J G a hJ hne hs hd, coefficient hb J H a hJ hne hs hd',
    ← constant_eq hb J G a hd, ← constant_eq hb J H a hd',
    (diagonal J).coefficient_iso φ hd a] at h
  exact add_left_cancel h

/-- Sum over actual separating edges on any representative, extended by zero
above the packet order. -/
def bridgeCoefficient {g : ℕ} (x : TautologicalStratum g S) : K :=
  Quotient.liftOn x (fun G ↦ if G.1.codimension ≤ N then bridges hb J G.1 a else 0)
    fun G H h ↦ by
      obtain ⟨φ⟩ := h
      by_cases hd : G.1.codimension ≤ N
      · simp only [← φ.codimension_eq, if_pos hd, bridges_iso hb J G.1 a hJ hne hs φ hd]
      · simp only [← φ.codimension_eq, if_neg hd]

variable {C : StableCurveCohomology K} (g : ℕ) (Z : StrataRealization C g S)

/-- Realize the color-changing part on the same bounded strata. -/
def bridgeClass : C.H g S := by
  classical
  exact ∑ x ∈ TautologicalStratum.boundedStrata S g N,
    bridgeCoefficient hb J a hJ hne hs x • Z.map (StrataModule.basis x)

/-- Decomposition after the original isomorphism quotient and realization.
The truncation can be strictly below the dimension of the moduli space. -/
theorem graphClass :
    J.graphClass (coeffAt ⟨β, hb⟩) g Z a =
      (diagonal J).graphClass (coeffAt ⟨β, hb⟩) g Z a + bridgeClass hb J a hJ hne hs g Z := by
  classical
  rw [Factors.graphClass, Factors.graphClass, bridgeClass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hd := (TautologicalStratum.mem_boundedStrata _ _ _ _).mp hx
  rw [← add_smul]
  apply congrArg (fun k : K ↦ k • Z.map (StrataModule.basis x))
  induction x using Quotient.inductionOn with
  | h G =>
    change G.1.codimension ≤ N at hd
    change coeffAt ⟨β, hb⟩ (if G.1.codimension ≤ N then _ else _) =
      coeffAt ⟨β, hb⟩ (if G.1.codimension ≤ N then _ else _) +
        (if G.1.codimension ≤ N then bridges hb J G.1 a else 0)
    rw [if_pos hd, if_pos hd, if_pos hd, coefficient hb J G.1 a hJ hne hs hd,
      constant_eq hb J G.1 a hd]

end AxiomaticGW.GKM.GiventalPrimitiveOrbit
