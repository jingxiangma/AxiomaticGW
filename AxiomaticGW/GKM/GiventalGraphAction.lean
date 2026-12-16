/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEdge
public import AxiomaticGW.GKM.GiventalGraphSum

/-! # Finite stable-graph coefficients of a semisimple Givental action

Vertices carry fixed-point idempotents, external legs carry the inverse loop,
and an edge consumes its two cotangent powers and one boundary codimension.
The flat-unit translation acts by forgetting extra markings. Repeated kappa
products in the pushforward contribute with their actual multiplicities.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction
open GiventalJet Matrix
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {S : Type} [Fintype S]

/-- Coefficient of the inverse-loop leg acting on an arbitrary state in the fixed basis. -/
def leg (e : ι → K) (R : ℕ → Matrix ι ι K) (p : ℕ) (i : ι) (a : ι → K) : K :=
  ∑ k, e i * ((-1 : K)^p * R p k i) * (e k)⁻¹ * a k

/-- On a checked jet the leg uses the actual inverse of every extension of its positive loop. -/
theorem leg_eq_inverse {N : ℕ} {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K}
    (h : Certified N e R T) (F : Matrix ι ι (PowerSeries K))
    (hF : ∀ a ≤ N, matrixCoeff F a = R a) (p : ℕ) (hp : p ≤ N) (i : ι) (a : ι → K) :
    leg e R p i a = (matrixCoeff F⁻¹ p *ᵥ a) i := by
  unfold leg Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro k _
  rw [← GiventalEdge.inverseCoeff_of_jet h F hF p hp i k]
  rfl

variable [Algebra ℚ K]

/-- The field-valued graph factors for an accepted semisimple jet. -/
def factors {N : ℕ} {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K}
    (J : Certified N e R T) : Factors N K ι (ι → K) where
  vertex i g κ := (e i)⁻¹ * e i ^ g * translation T i κ
  leg := leg e R
  edge := GiventalEdge.edge e R
  swap := GiventalEdge.flag_symmetry J

/-- Raw graph coefficients agree across all extensions of the two finite input jets. -/
theorem coefficient_congr {N M d : ℕ} {e : ι → K} {R R' : ℕ → Matrix ι ι K}
    {T T' : ℕ → ι → K} (J : Certified N e R T) (J' : Certified M e R' T')
    (hR : ∀ k ≤ d, R k = R' k) (hT : ∀ k ≤ d + 1, T k = T' k)
    (G : DecoratedStableGraph S) (hd : G.codimension ≤ d) (a : S → ι → K) :
    (factors J).coefficient G a = (factors J').coefficient G a := by
  obtain ⟨hv, hs, hj⟩ := jet_bounds G
  unfold Factors.coefficient
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro c _
  have hvertex (v) := translation_congr (T := T) (U := T') (c v) (G.kappaPower v)
    (fun k hk ↦ hT k (by have := hv v; omega))
  have hleg (s) : leg e R (G.legPsiPower s) (c (G.graph.legVertex s)) (a s) =
      leg e R' (G.legPsiPower s) (c (G.graph.legVertex s)) (a s) := by
    simp only [leg, hR _ ((hs s).trans hd)]
  have hedge (j) := GiventalEdge.of_agree (e := e) (G.halfEdgePsiPower j 0)
    (G.halfEdgePsiPower j 1) (fun k hk ↦ hR k (hk.trans ((hj j).trans hd)))
    (c (G.graph.endpoint j 0)) (c (G.graph.endpoint j 1))
  simp only [Factors.colored, factors, hvertex, hleg, hedge]

variable {C : StableCurveCohomology K}

/-- Realize the graph expression with exact localized field coefficients. -/
def graphClass {N : ℕ} {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K}
    (J : Certified N e R T) (g : ℕ) (Z : StrataRealization C g S) (a : S → ι → K) : C.H g S :=
  (factors J).graphClass id g Z a

/-- Two jets of the same order with the same retained coefficients give the same
truncated graph class, also when the stable dimension exceeds the supplied order. -/
theorem graphClass_at_order {n : ℕ} {e : ι → K} {R R' : ℕ → Matrix ι ι K}
    {T T' : ℕ → ι → K} (J : Certified n e R T) (J' : Certified n e R' T')
    (hR : ∀ k ≤ n, R k = R' k) (hT : ∀ k ≤ n + 1, T k = T' k)
    (g : ℕ) (Z : StrataRealization C g S) (a : S → ι → K) :
    graphClass J g Z a = graphClass J' g Z a := by
  classical
  unfold graphClass Factors.graphClass
  apply Finset.sum_congr rfl
  intro x hx
  have hd := (TautologicalStratum.mem_boundedStrata _ _ _ _).mp hx
  apply congrArg (fun c : K ↦ c • Z.map (StrataModule.basis x))
  induction x using Quotient.inductionOn with
  | h G =>
    change G.1.codimension ≤ n at hd
    change (if G.1.codimension ≤ n then _ else _) = (if G.1.codimension ≤ n then _ else _)
    simp only [if_pos hd]
    exact coefficient_congr J J' hR hT _ hd a

/-- A jet through the dimension of the stable-curve space determines the whole
graph expression. This includes the extra inverse-loop order at an edge and
the extra translation order lost on forgetting a marking. -/
theorem graphClass_independent {N M : ℕ} {e : ι → K} {R R' : ℕ → Matrix ι ι K}
    {T T' : ℕ → ι → K} (J : Certified N e R T) (J' : Certified M e R' T')
    {g : ℕ} (h : StableArity g S) (hN : StableArity.dimension g S ≤ N)
    (hM : StableArity.dimension g S ≤ M)
    (hR : ∀ k ≤ StableArity.dimension g S, R k = R' k)
    (hT : ∀ k ≤ StableArity.dimension g S + 1, T k = T' k)
    (Z : StrataRealization C g S) (a : S → ι → K) :
    graphClass J g Z a = graphClass J' g Z a := by
  exact Factors.graphClass_congr _ _ id id h hN hM Z a
    (fun G hd ↦ coefficient_congr J J' hR hT G hd a)

end AxiomaticGW.GKM.GiventalGraphAction
