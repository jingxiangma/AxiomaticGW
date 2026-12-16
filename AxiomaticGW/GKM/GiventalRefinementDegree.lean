/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementTerms
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Codimension of every term of a decorated common refinement

Each kappa generator has its positive index as weight. The common-edge excess raises
the decoration degree by one precisely when the refinement does not add an edge.
Consequently each decoded graph has codimension one more than the input stratum, and
cutting on the ordered boundary gives back the original codimension.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementDegree
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalRefinementDecoration GiventalRefinementTerms
open MvPolynomial
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- Variables are graded by complex codimension. -/
def degree {Γ : StableGraphCode S} : Variable Γ → ℕ
  | .leg _ => 1
  | .flag _ => 1
  | .kappa _ i => i.val

/-- Weighted degree of all the decorations, before counting the edges. -/
def decorationDegree (G : DecoratedStableGraph S) : ℕ :=
  G.legPsiCodimension + G.halfEdgePsiCodimension + G.kappaCodimension

theorem weight_indices (G : DecoratedStableGraph S) :
    Finsupp.weight degree (indices G) = decorationDegree G := by
  classical
  simp only [indices, Finsupp.sum, map_add, map_sum, Finsupp.weight_single, degree,
    smul_eq_mul, mul_one, Fintype.sum_prod_type, decorationDegree,
    DecoratedStableGraph.legPsiCodimension, DecoratedStableGraph.halfEdgePsiCodimension,
    DecoratedStableGraph.kappaCodimension, Finsupp.sum, Nat.mul_comm]

theorem weight_decorate (G : DecoratedStableGraph S) (u : Symbol G →₀ ℕ) :
    decorationDegree (decorate G u) = Finsupp.weight degree u := by
  rw [← weight_indices, indices_decorate]
  rfl

theorem homogeneous_generator (m : Maps G H) (f : VertexMap m) (z : Symbol H) :
    IsWeightedHomogeneous degree (generator m f (X : Symbol G → MvPolynomial (Symbol G) ℚ) z)
      (degree z) := by
  cases z with
  | leg s => exact isWeightedHomogeneous_X _ _ _
  | flag t => exact isWeightedHomogeneous_X _ _ _
  | kappa w i =>
    apply IsWeightedHomogeneous.sum
    exact fun _ _ ↦ isWeightedHomogeneous_X _ _ _

theorem homogeneous_monomial (m : Maps G H) (f : VertexMap m) :
    IsWeightedHomogeneous degree (monomial H (generator m f (X : Symbol G → MvPolynomial _ ℚ)))
      (decorationDegree H) := by
  classical
  unfold GiventalRefinementDecoration.monomial decorationDegree
  apply IsWeightedHomogeneous.mul
  · apply IsWeightedHomogeneous.mul
    · apply IsWeightedHomogeneous.prod
      intro s _
      simpa only [degree, smul_eq_mul, mul_one] using
        (homogeneous_generator m f (.leg s)).pow (H.legPsiPower s)
    · unfold DecoratedStableGraph.halfEdgePsiCodimension
      rw [← Fintype.sum_prod_type']
      apply IsWeightedHomogeneous.prod
      intro t _
      simpa only [degree, smul_eq_mul, mul_one] using
        (homogeneous_generator m f (.flag t)).pow (H.halfEdgePsiPower t.1 t.2)
  · apply IsWeightedHomogeneous.prod
    intro v _
    apply IsWeightedHomogeneous.prod
    intro i _
    simpa only [degree, smul_eq_mul, Nat.mul_comm] using
      (homogeneous_generator m f (.kappa v i)).pow (H.kappaPower v i)

open Classical in
/-- The polynomial excess is linear on the overlap and constant on the transverse locus. -/
theorem homogeneous_polynomial (m : Maps G H) (f : VertexMap m) :
    IsWeightedHomogeneous degree (polynomial m f)
      (decorationDegree H + if m.boundary.1 ∈ Set.range m.inputEdges then 1 else 0) := by
  classical
  apply (homogeneous_monomial m f).mul
  unfold excess
  split_ifs
  · have h := (isWeightedHomogeneous_X ℚ degree (.flag m.boundary)).add
        (isWeightedHomogeneous_X ℚ degree (.flag (mate m.boundary)))
    simpa only [degree, map_neg, map_one, neg_one_mul] using h.C_mul (-1 : ℚ)
  · exact isWeightedHomogeneous_one ℚ degree

/-- Every nonzero monomial of the transfer gives the correct total codimension,
including the graph edges and every independent output decoration. -/
theorem codimension (m : Maps G H) (f : VertexMap m) (u : Symbol G →₀ ℕ)
    (hu : u ∈ (polynomial m f).support) :
    (decorate G u).codimension = H.codimension + 1 := by
  classical
  have h := homogeneous_polynomial m f (MvPolynomial.mem_support_iff.mp hu)
  have he := m.edgeCount
  have formula (D : DecoratedStableGraph S) : D.codimension = D.graph.edgeCount +
      decorationDegree D := by
    unfold DecoratedStableGraph.codimension decorationDegree
    omega
  rw [formula, formula, weight_decorate, h]
  change G.graph.edgeCount + _ = _
  split_ifs at he ⊢ <;> omega

theorem connected_codimension (m : Maps G H) (f : VertexMap m)
    (h : G.graph.ConnectedAway m.boundary.1) (u : Symbol G →₀ ℕ)
    (hu : u ∈ (polynomial m f).support) : (connectedStratum m h u).codimension = H.codimension := by
  have hc := (decorate G u).cutNonseparating_codimension m.boundary.1 h
  rw [codimension m f u hu] at hc
  exact Nat.add_right_cancel hc

theorem separating_codimension (m : Maps G H) (f : VertexMap m)
    (P : G.graph.BridgePartition m.boundary.1) (u : Symbol G →₀ ℕ)
    (hu : u ∈ (polynomial m f).support) :
    (separatingStratum m P 0 u).codimension + (separatingStratum m P 1 u).codimension =
      H.codimension := by
  have hc := (decorate G u).cutSeparating_codimension P
  rw [codimension m f u hu] at hc
  exact Nat.add_right_cancel hc.symm

end AxiomaticGW.GKM.GiventalRefinementDegree
