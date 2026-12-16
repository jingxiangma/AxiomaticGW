/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeExcess
public import AxiomaticGW.Tautological.NonseparatingCut
public import AxiomaticGW.Tautological.SeparatingGluing

/-!
# A distinguished edge in an arbitrary decorated Givental graph

Keep the factors at every vertex, old external leg and old edge fixed while
turning the two distinguished legs into an edge. The saved factors may carry
positive Novikov degree. Both edge insertion and cut-leg contraction take
place in the finite-energy coefficient ring before extracting any curve
coefficient. A glued graph is normalized by its own decorated automorphisms.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphNode
open GiventalGraphAction

variable {A ι W : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    {S U V : Type} [Fintype S] [Fintype U] [Fintype V] {N : ℕ}

/-- Product of the vertex tensors, the indicated old external legs, and every old edge.
The two cut flags will be accounted for separately. -/
def retained (J : Factors N A ι W) (G : DecoratedStableGraph V) (old : S → V)
    (c : Fin G.graph.vertexCount → ι) (a : S → W) : A :=
  (∏ v, J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
    (∏ s, J.leg (G.legPsiPower (old s)) (c (G.graph.legVertex (old s))) (a s)) *
    ∏ t, J.edge (G.halfEdgePsiPower t 0) (G.halfEdgePsiPower t 1)
      (c (G.graph.endpoint t 0)) (c (G.graph.endpoint t 1))

omit [Algebra ℚ A] [Fintype ι] in
/-- The new edge has precisely the powers and colours of the two ordered old flags. -/
theorem nonseparating_colored (J : Factors N A ι W) (G : DecoratedStableGraph (Option (Option S)))
    (c : Fin G.graph.vertexCount → ι) (a : S → W) :
    J.colored G.nonseparating c a =
      retained J G (some ∘ some) c a * J.edge (G.legPsiPower none) (G.legPsiPower (some none))
        (c (G.graph.legVertex none)) (c (G.graph.legVertex (some none))) := by
  simp only [Factors.colored, retained, DecoratedStableGraph.nonseparating,
    StableGraphCode.nonseparating, Function.comp_apply]
  erw [Fin.prod_univ_castSucc]
  simp only [StableGraphCode.nonseparatingEndpoint, Fin.lastCases_castSucc, Fin.lastCases_last]
  simp only [mul_assoc]
  rfl

/-- Sum over all colourings with the automorphism divisor of the glued decorated graph. -/
theorem nonseparating_coefficient (J : Factors N A ι W)
    (G : DecoratedStableGraph (Option (Option S)))
    (a : S → W) :
    J.coefficient G.nonseparating a =
      algebraMap ℚ A (G.nonseparating.automorphismCount : ℚ)⁻¹ * ∑ c : Fin G.graph.vertexCount → ι,
        retained J G (some ∘ some) c a * J.edge (G.legPsiPower none) (G.legPsiPower (some none))
          (c (G.graph.legVertex none)) (c (G.graph.legVertex (some none))) := by
  simp only [Factors.coefficient, nonseparating_colored]
  rfl

/-- At an edge picked in the original imported numbering, normalization leaves precisely
the old-graph weight and the mixed factor at its two distinguished flags. The inverse
automorphism order is that of the original decorated graph. -/
theorem nonseparating_at (J : Factors N A ι W) (G : DecoratedStableGraph S)
    (e : Fin G.graph.edgeCount) (h : G.graph.ConnectedAway e) (hd : G.codimension ≤ N)
    (a : S → W) :
    J.coefficient G a = algebraMap ℚ A (G.automorphismCount : ℚ)⁻¹ *
      ∑ c : Fin G.graph.vertexCount → ι, retained J (G.cutNonseparating e h) (some ∘ some) c a *
        J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
          (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1)) := by
  let φ := G.reglueCut e h
  rw [← J.coefficient_iso φ (φ.codimension_eq.trans_le hd) a, nonseparating_coefficient,
    φ.automorphismCount_eq]
  rfl

/-- Reinsert the two possibly different endpoint states into the normalization. -/
def nodeInputs (a : S → W) (x y : W) : Option (Option S) → W
  | none => x
  | some none => y
  | some (some s) => a s

omit [Algebra ℚ A] [Fintype ι] in
/-- The unsewn graph uses its two leg tensors at the node, with precisely the same other factors. -/
theorem nonseparating_cut_colored (J : Factors N A ι W)
    (G : DecoratedStableGraph (Option (Option S)))
    (c : Fin G.graph.vertexCount → ι) (a : S → W) (x y : W) :
    J.colored G c (nodeInputs a x y) =
      retained J G (some ∘ some) c a *
        J.leg (G.legPsiPower none) (c (G.graph.legVertex none)) x *
        J.leg (G.legPsiPower (some none)) (c (G.graph.legVertex (some none))) y := by
  simp only [Factors.colored, retained, Fintype.prod_option, nodeInputs, Function.comp_apply]
  ac_rfl

omit [Algebra ℚ A] in
private theorem blockProduct {m n : ℕ} (f : Fin (m + n) → A) :
    ∏ x, f x = (∏ i : Fin m, f (finSumFinEquiv (.inl i))) *
      ∏ j : Fin n, f (finSumFinEquiv (.inr j)) := by
  calc
    _ = ∏ x : Fin m ⊕ Fin n, f (finSumFinEquiv x) :=
      (Fintype.prod_equiv finSumFinEquiv _ _ (fun _ ↦ rfl)).symm
    _ = _ := Fintype.prod_sum_type _

omit [Algebra ℚ A] [Fintype ι] in
/-- The new separating edge joins the two old marks, leaving both connected components'
full products of other decorations unchanged. -/
theorem separating_colored (J : Factors N A ι W) (G : DecoratedStableGraph (Option S))
    (H : DecoratedStableGraph (Option U)) (c : Fin (G.graph.vertexCount + H.graph.vertexCount) → ι)
    (a : S → W) (b : U → W) :
    J.colored (G.separating H) c (Sum.elim a b) =
      retained J G some (fun v ↦ c (finSumFinEquiv (.inl v))) a *
      retained J H some (fun v ↦ c (finSumFinEquiv (.inr v))) b *
      J.edge (G.legPsiPower none) (H.legPsiPower none)
        (c (finSumFinEquiv (.inl (G.graph.legVertex none))))
        (c (finSumFinEquiv (.inr (H.graph.legVertex none)))) := by
  simp only [Factors.colored, retained, DecoratedStableGraph.separating, StableGraphCode.separating]
  erw [blockProduct (m := G.graph.vertexCount) (n := H.graph.vertexCount), Fintype.prod_sum_type,
    Fin.prod_univ_castSucc, blockProduct (m := G.graph.edgeCount) (n := H.graph.edgeCount)]
  simp only [StableGraphCode.separatingEndpoint, Fin.lastCases_castSucc, Fin.lastCases_last,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero]
  ac_rfl

/-- The ordered cut components carry the automorphism normalization of their glued output. -/
theorem separating_coefficient (J : Factors N A ι W) (G : DecoratedStableGraph (Option S))
    (H : DecoratedStableGraph (Option U)) (a : S → W) (b : U → W) :
    J.coefficient (G.separating H) (Sum.elim a b) =
      algebraMap ℚ A ((G.separating H).automorphismCount : ℚ)⁻¹ *
      ∑ c : Fin (G.graph.vertexCount + H.graph.vertexCount) → ι,
      retained J G some (fun v ↦ c (finSumFinEquiv (.inl v))) a *
      retained J H some (fun v ↦ c (finSumFinEquiv (.inr v))) b *
      J.edge (G.legPsiPower none) (H.legPsiPower none)
        (c (finSumFinEquiv (.inl (G.graph.legVertex none))))
        (c (finSumFinEquiv (.inr (H.graph.legVertex none)))) := by
  simp only [Factors.coefficient, separating_colored]
  rfl

/-- Insert the projector state at the distinguished branch of one separating component. -/
def branchInputs (a : S → W) (x : W) : Option S → W
  | none => x
  | some s => a s

omit [Algebra ℚ A] [Fintype ι] in
theorem component_cut_colored (J : Factors N A ι W) (G : DecoratedStableGraph (Option S))
    (c : Fin G.graph.vertexCount → ι) (a : S → W) (x : W) :
    J.colored G c (branchInputs a x) =
      retained J G some c a * J.leg (G.legPsiPower none) (c (G.graph.legVertex none)) x := by
  simp only [Factors.colored, retained, Fintype.prod_option, branchInputs]
  ac_rfl

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction

variable {B K : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [DecidableEq ι] {D : EffectiveCurveMonoid B} {E : ℕ} {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- A primitive projector on a cut leg picks exactly the indicated inverse-loop column. -/
theorem leg_projector (J : Certified D E N g h R T) (p : ℕ) (i k : ι) :
    (GiventalNovikovGraphAction.factors J).leg p i (Pi.single k 1) =
      inverseLeg D E g h R p i k := by
  change (∑ j, inverseLeg D E g h R p i j *
    project D E ((Pi.single k 1 : ι → NovikovSeries D K) j)) = _
  rw [Finset.sum_eq_single k]
  · rw [Pi.single_eq_same, map_one, mul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ k)).elim

/-- Contract the actual two legs of the cut, coloured graph with the moving inverse metric. -/
theorem nonseparating_cut (J : Certified D E N g h R T)
    (G : DecoratedStableGraph (Option (Option S))) (c : Fin G.graph.vertexCount → ι)
    (a : S → ι → NovikovSeries D K) :
    (∑ k, project D E (h k) * (GiventalNovikovGraphAction.factors J).colored G c
      (nodeInputs a (Pi.single k 1) (Pi.single k 1))) =
    retained (GiventalNovikovGraphAction.factors J) G (some ∘ some) c a *
      GiventalNodeExcess.cutLegs D E g h R (c (G.graph.legVertex none))
        (c (G.graph.legVertex (some none))) (G.legPsiPower none) (G.legPsiPower (some none)) := by
  rw [GiventalNodeExcess.cutLegs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [nonseparating_cut_colored, leg_projector, leg_projector]
  ac_rfl

/-- Contraction of the cut separating pair in the moving metric, prior to curve extraction. -/
theorem separating_cut (J : Certified D E N g h R T) (G : DecoratedStableGraph (Option S))
    (H : DecoratedStableGraph (Option U)) (c : Fin G.graph.vertexCount → ι)
    (d : Fin H.graph.vertexCount → ι) (a : S → ι → NovikovSeries D K)
    (b : U → ι → NovikovSeries D K) :
    (∑ k, project D E (h k) * (GiventalNovikovGraphAction.factors J).colored G c
      (branchInputs a (Pi.single k 1)) * (GiventalNovikovGraphAction.factors J).colored H d
      (branchInputs b (Pi.single k 1))) =
    retained (GiventalNovikovGraphAction.factors J) G some c a *
      retained (GiventalNovikovGraphAction.factors J) H some d b *
      GiventalNodeExcess.cutLegs D E g h R (c (G.graph.legVertex none)) (d (H.graph.legVertex none))
        (G.legPsiPower none) (H.legPsiPower none) := by
  rw [GiventalNodeExcess.cutLegs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [component_cut_colored, component_cut_colored, leg_projector, leg_projector]
  ac_rfl

/-- Vary just the two ordered cotangent decorations of a nonseparating cut. -/
def flagPowers (G : DecoratedStableGraph (Option (Option S))) (p q : ℕ) :
    DecoratedStableGraph (Option (Option S)) :=
  { G with legPsiPower := nodeInputs (fun s ↦ G.legPsiPower (some (some s))) p q }

/-- Vary just the distinguished cotangent decoration of one separating component. -/
def branchPower (G : DecoratedStableGraph (Option S)) (p : ℕ) : DecoratedStableGraph (Option S) :=
  { G with legPsiPower := branchInputs (fun s ↦ G.legPsiPower (some s)) p }

variable {L : Type*} [CommRing L]

/-- The signed homogeneous excess relation for an actual marked occurrence on a possibly
multiedged graph. The arbitrary additive map is applied after all graph factors multiply. -/
theorem nonseparating_excess (J : Certified D E N g h R T)
    (G : DecoratedStableGraph (Option (Option S))) (c : Fin G.graph.vertexCount → ι)
    (a : S → ι → NovikovSeries D K) (w : Coefficients D K E →+ L)
    (x y : L) (d : ℕ) (hd : d + 1 ≤ N) :
    GiventalNodeExcess.flagPart w x y (fun p q ↦ ∑ k, project D E (h k) *
      (GiventalNovikovGraphAction.factors J).colored (flagPowers G p q) c
        (nodeInputs a (Pi.single k 1) (Pi.single k 1))) (d + 1) =
      -(x + y) * GiventalNodeExcess.flagPart w x y (fun p q ↦
        (GiventalNovikovGraphAction.factors J).colored (flagPowers G p q).nonseparating c a) d := by
  simp only [GiventalNodeExcess.flagPart, nonseparating_cut, nonseparating_colored]
  exact GiventalNodeExcess.cutLegs_succ J
    (w.comp (AddMonoidHom.mulLeft (retained (GiventalNovikovGraphAction.factors J) G
      (some ∘ some) c a))) x y (c (G.graph.legVertex none)) (c (G.graph.legVertex (some none))) d hd

/-- The signed homogeneous relation at the edge joining two decorated components, with their
original vertex colours and all other factors retained on each side. -/
theorem separating_excess (J : Certified D E N g h R T) (G : DecoratedStableGraph (Option S))
    (H : DecoratedStableGraph (Option U)) (c : Fin (G.graph.vertexCount + H.graph.vertexCount) → ι)
    (a : S → ι → NovikovSeries D K) (b : U → ι → NovikovSeries D K)
    (w : Coefficients D K E →+ L) (x y : L) (d : ℕ) (hd : d + 1 ≤ N) :
    let c₁ := fun v : Fin G.graph.vertexCount ↦ c (finSumFinEquiv (.inl v))
    let c₂ := fun v : Fin H.graph.vertexCount ↦ c (finSumFinEquiv (.inr v))
    GiventalNodeExcess.flagPart w x y (fun p q ↦ ∑ k, project D E (h k) *
      (GiventalNovikovGraphAction.factors J).colored (branchPower G p) c₁
        (branchInputs a (Pi.single k 1)) *
      (GiventalNovikovGraphAction.factors J).colored (branchPower H q) c₂
        (branchInputs b (Pi.single k 1))) (d + 1) =
      -(x + y) * GiventalNodeExcess.flagPart w x y (fun p q ↦
        (GiventalNovikovGraphAction.factors J).colored
          ((branchPower G p).separating (branchPower H q)) c (Sum.elim a b)) d := by
  dsimp only
  simp only [GiventalNodeExcess.flagPart, separating_cut, separating_colored]
  exact GiventalNodeExcess.cutLegs_succ J (w.comp (AddMonoidHom.mulLeft
    (retained (GiventalNovikovGraphAction.factors J) G some
      (fun v ↦ c (finSumFinEquiv (.inl v))) a *
     retained (GiventalNovikovGraphAction.factors J) H some
      (fun v ↦ c (finSumFinEquiv (.inr v))) b)))
    x y (c (finSumFinEquiv (.inl (G.graph.legVertex none))))
      (c (finSumFinEquiv (.inr (H.graph.legVertex none)))) d hd

end AxiomaticGW.GKM.GiventalGraphNode
