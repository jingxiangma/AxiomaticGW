/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCoincidentTransport
public import AxiomaticGW.GKM.GiventalCoincidentRegluing
public import AxiomaticGW.GKM.GiventalRationalTailDecorations

/-! # Self-restriction of a decorated rational separating boundary

The ordered geometric normal multiplies the original tensor of vertex classes.
A rational component may occur in either position, and its own marking or
attaching cotangent powers and all positive kappa powers are retained. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCoincidentRationalGeometry

open scoped TensorProduct
open GiventalRefinementGeometricComparison GiventalRefinementSeparatingRealization
open GiventalCorollaSeparatingRealization GiventalSharedEdgeRealization
open GiventalRationalTailDecorations PsiBoundaryExpansion

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (P : PsiClasses C) (B : GluingForgetfulCompatibility F N)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) {g j : ℕ} {S T : Type} [Fintype S] [Fintype T]

include B Q Kψ hK H in
private theorem left_self (s : StableArity 0 (Option S)) (t : StableArity j (Option T))
    (κ : ℕ+ →₀ ℕ) (d : Option S → ℕ) (y : C.H j (Option T)) :
    let x := smoothClass U P s κ d
    C.separating 0 j S T s t (F.push 0 j S T s t (x ⊗ₜ[K] y)) =
      -((x ⊗ₜ[K] y) * (P.psi 0 _ s none ⊗ₜ[K] (1 : C.H j (Option T)) +
        (1 : C.H 0 (Option S)) ⊗ₜ[K] P.psi j _ t none)) := by
  let w : MvPolynomial (Option S ⊕ ℕ+) K :=
    cotangents K d * κ.prod (fun i n ↦ MvPolynomial.X (.inr i) ^ n)
  have he : evaluate U P s w = smoothClass U P s κ d := by
    dsimp only [w]
    rw [map_mul, evaluate_cotangents]
    simp only [smoothClass, Finsupp.prod, map_prod, map_pow, evaluate, MvPolynomial.aeval_X,
      Sum.elim_inr]
  have hx := self_pullback U F P B Q Kψ hK H s t w y
  rw [he, neg_mul, mul_comm] at hx
  exact hx

include B Q Kψ hK H in
/-- For either placement of a rational side, the ordered self-restriction
of independently decorated vertex monomials is their tensor times the
negative sum of the two attaching cotangents. -/
theorem decorated_self (s : StableArity g (Option S)) (t : StableArity j (Option T))
    (κL κR : ℕ+ →₀ ℕ) (dL : Option S → ℕ) (dR : Option T → ℕ)
    (rat : g = 0 ∨ j = 0) :
    let x := smoothClass U P s κL dL
    let y := smoothClass U P t κR dR
    C.separating g j S T s t (F.push g j S T s t (x ⊗ₜ[K] y)) =
      -((x ⊗ₜ[K] y) * (P.psi g _ s none ⊗ₜ[K] (1 : C.H j (Option T)) +
        (1 : C.H g (Option S)) ⊗ₜ[K] P.psi j _ t none)) := by
  rcases rat with rfl | rfl
  · exact left_self U F P B Q Kψ hK H s t κL dL _
  · let x := smoothClass U P s κL dL
    let y := smoothClass U P t κR dR
    have hp := F.push_swap 0 g T S t s (y ⊗ₜ[K] x)
    rw [TensorProduct.comm_tmul] at hp
    have hn := DFunLike.congr_fun (C.separating_swap 0 g T S t s) (F.push 0 g T S t s (y ⊗ₜ[K] x))
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hn
    rw [← hp, left_self U F P B Q Kψ hK H, map_neg, map_mul, map_add,
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.comm_tmul, add_comm] at hn
    exact hn.symm

open GiventalBoundaryType GiventalNodeOrbits GiventalSharedEdgeExpansion
open GiventalRefinementPacket GiventalCoincidentSplit
variable (Z : (i : ℕ) → (V : Type) → [Fintype V] → StrataRealization C i V)

/-- Express the geometric pullback of a basis class on the canonical ordered
mark sets. The graph and its genus witness are transported together. -/
theorem geometricPullback_basis (D : DecoratedStableGraph S) (A : OrderedBoundary S)
    (sep : left A ≠ right A) (hg : D.graph.totalGenus = A.graph.totalGenus)
    (hl : (Z _ S).RelabelCompatible (Z _ _)
      ((StableArity.equiv (labels A sep)).mp ((firstStable A sep).separating (secondStable A sep)))
      ((firstStable A sep).separating (secondStable A sep)) (labels A sep).symm) :
    geometricPullback A C sep ((Z _ S).map (StrataModule.basis (TautologicalStratum.mk D hg))) =
      C.separating _ _ _ _ (firstStable A sep) (secondStable A sep)
        ((Z _ _).map (StrataModule.basis (TautologicalStratum.mk (D.relabel (labels A sep).symm)
          (hg.trans (genus_sum A sep).symm)))) := by
  have cast {i j : ℕ} (e : i = j) (hi : D.graph.totalGenus = i) :
      EvenGradedAlgebra.congr (congrArg (fun k ↦ C.H k S) e)
          ((Z i S).map (StrataModule.basis (TautologicalStratum.mk D hi))) =
        (Z j S).map (StrataModule.basis (TautologicalStratum.mk D (hi.trans e))) := by
    subst j
    rfl
  change C.separating _ _ _ _ _ _ (C.rename _ _ _ _ _ _
    (EvenGradedAlgebra.congr _ _)) = _
  rw [cast (genus_sum A sep).symm, ← hl]
  rfl

variable (hc : ∀ i (V : Type) [Fintype V] (v : StableArity i V),
      (Z i V).CorollaForgetfulCompatible (Z i (Option V)) U v)
    (hp : ∀ i (V : Type) [Fintype V] (v : StableArity i V), (Z i V).LegPsiCompatible P v)
    (h₁ : ∀ i (V : Type) [Fintype V] (v : StableArity i V),
      (Z i V).map (StrataModule.basis (TautologicalStratum.fundamental i V v)) = 1)

include B Q Kψ hK H hc hp h₁ in
private theorem cut_self (A : OrderedBoundary S) (sep : left A ≠ right A) (u : Exponent A)
    (rat : A.graph.genus (left A) = 0 ∨ A.graph.genus (right A) = 0) :
    let L := side A sep u A.first
    let R := side A sep u (Equiv.swap 0 1 A.first)
    let z := (Z _ _).map (StrataModule.basis L) ⊗ₜ[K] (Z _ _).map (StrataModule.basis R)
    C.separating _ _ _ _ (firstStable A sep) (secondStable A sep)
        (F.push _ _ _ _ (firstStable A sep) (secondStable A sep) z) =
      -(z * (inclL A (psiSide A sep P A.first none) +
        inclR A (psiSide A sep P (Equiv.swap 0 1 A.first) none))) := by
  dsimp only
  simp only [side, StrataRealization.map_decorated_corolla (Z _) U P
    (hc _) (hp _) (h₁ _) N Q Kψ hK H]
  exact decorated_self U F P B Q Kψ hK H _ _ _ _ _ _ rat

include B Q Kψ hK H hc hp h₁ in
/-- On a separating boundary with a rational component, the full refinement
of any isomorphic decorated one-edge input equals the geometric pullback of
its actual raw stratum. The input and the prescribed boundary may use independent
numberings. No external marking is required on the positive-genus component. -/
theorem pullback_eq_realize (D : DecoratedStableGraph S) (A : OrderedBoundary S)
    (i : D.graph.Iso A.graph) (sep : left A ≠ right A)
    (rat : A.graph.genus (left A) = 0 ∨ A.graph.genus (right A) = 0)
    (hl : (Z _ S).RelabelCompatible (Z _ _)
      ((StableArity.equiv (labels A sep)).mp ((firstStable A sep).separating (secondStable A sep)))
      ((firstStable A sep).separating (secondStable A sep)) (labels A sep).symm)
    (hs : (Z _ _).SeparatingCompatible (Z _ _) (Z _ _) F (firstStable A sep) (secondStable A sep)) :
    let x := TautologicalStratum.mk D i.totalGenus_eq
    geometricPullback A C sep ((Z _ S).map (StrataModule.basis x)) =
      realize A (Z _ _) (Z _ _) sep (extend K (rawBasis x A)) := by
  dsimp only
  have anchor : Anchored (GiventalRefinementOrbits.bare A.graph) := by
    rcases rat with l | r
    · exact anchored_of_rational _ (A.edge, A.first) A.only (left A) l
    · exact anchored_of_rational _ (A.edge, A.first) A.only (right A) r
  rw [geometricPullback_basis Z D A sep i.totalGenus_eq hl,
    GiventalCoincidentRegluing.reglue_input A sep D i, hs, rawBasis_self_iso D A i sep anchor,
    separating_psi A sep _ _ P (hp _ _ _) (hp _ _ _)]
  exact cut_self U F P B Q Kψ hK H Z hc hp h₁ A sep _ rat

end AxiomaticGW.GKM.GiventalCoincidentRationalGeometry
