/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.ForgetfulNonseparatingKappa
public import AxiomaticGW.CohFT.ForgetfulSeparatingKappa
public import AxiomaticGW.GKM.GiventalKappaInsertGluing
public import AxiomaticGW.Tautological.CorollaForgetfulUniqueness
public import AxiomaticGW.Tautological.NonseparatingRealization
public import AxiomaticGW.Tautological.RelabelRealization
public import AxiomaticGW.Tautological.SeparatingRealization
import AxiomaticGW.GKM.GiventalGraphInduction

/-! # Multiplication by a logarithmic kappa class on a decorated stratum

A positive kappa index can be inserted at every original vertex, once per
vertex even when the exponent there is already positive. The corolla case
follows from forgetting a marking. Compatibility of gluing and forgetting
moves the factor through each node, with two terms at a separating node.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalKappaRealization

open TautologicalStratum (mk oneVertex fundamental)
open StrataModule (basis)
open GiventalKappaInsert (raise sum_iso raise_oneVertex raise_separating_left
  raise_separating_right)
open PsiBoundaryExpansion (TailCompatible TailForgetCompatible)
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C}
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

attribute [local instance] strataRealizationModule

/-- The elementary graph maps and universal-curve laws used in the induction. -/
structure Laws where
  /-- The empty decoration gives the unit on a corolla. -/
  one : ∀ g S [Fintype S] (s : StableArity g S),
    (A g S).map (basis (fundamental g S s)) = 1
  /-- External powers act by the specified cotangent classes. -/
  leg : ∀ g S [Fintype S] (s : StableArity g S), (A g S).LegPsiCompatible P s
  /-- The corolla forgetful recurrence with all repeated factors retained. -/
  corolla : ∀ g S [Fintype S] (s : StableArity g S),
    (A g S).CorollaForgetfulCompatible (A g (Option S)) U s
  /-- Transport of the external labels. -/
  relabel : ∀ g S T [Fintype S] [Fintype T] (s : StableArity g S)
    (t : StableArity g T) (e : S ≃ T), (A g S).RelabelCompatible (A g T) s t e
  /-- Gluing a pair of ordered branches of a connected source. -/
  nonseparating : ∀ g S [Fintype S] (s : StableArity (g + 1) S),
    (A g (Option (Option S))).NonseparatingCompatible (A (g + 1) S) N s
  /-- Gluing two ordered components. -/
  separating : ∀ g l S T [Fintype S] [Fintype T] (s : StableArity g (Option S))
    (t : StableArity l (Option T)), (A g (Option S)).SeparatingCompatible
      (A l (Option T)) (A (g + l) (S ⊕ T)) F s t
  /-- Cotangent comparison under forgetting. -/
  psiForget : PsiForgetFormula P
  /-- The correction is the labelled rational-tail section. -/
  tail : TailCompatible psiForget F N
  /-- Composition of the section with forgetting. -/
  sectionLaw : TailForgetCompatible C
  /-- Two successive forgetful maps. -/
  square : ForgetfulSquareCompatibility U F
  /-- Pullback along forgetting through each type of node. -/
  baseChange : GluingForgetfulCompatibility F N
  /-- Compatibility of forgetting after gluing a handle. -/
  loopForget : ForgetfulNonseparatingComposition U N
  /-- Compatibility of forgetting after gluing two components. -/
  splitForget : ForgetfulSeparatingComposition U F

variable {A U F N P} (L : Laws A U F N P) (r : ℕ+)
    {g l : ℕ} {S T : Type} [Fintype S] [Fintype T]

/-- The vertex sum on the original graph class, without a symmetry divisor. -/
def insertion (Z : StrataRealization C g S) (r : ℕ+) (x : TautologicalStratum g S) : C.H g S :=
  Quotient.liftOn x (fun G ↦ ∑ v, Z.map (basis (mk (raise G.1 v r) G.2)))
    fun G H h ↦ sum_iso h.some G.2 H.2 r (fun y ↦ Z.map (basis y))

/-- Compute the intrinsic vertex sum on a chosen decorated presentation. -/
theorem insertion_mk (Z : StrataRealization C g S) (G : DecoratedStableGraph S)
    (hg : G.graph.totalGenus = g) :
    insertion Z r (mk G hg) = ∑ v, Z.map (basis (mk (raise G v r) hg)) := rfl

private theorem mk_congr {G H : DecoratedStableGraph S} (h : G = H)
    (hg : G.graph.totalGenus = g) (hh : H.graph.totalGenus = g) : mk G hg = mk H hh := by
  subst H
  rfl

include L

private theorem corolla (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    insertion (A g S) r (oneVertex g S s κ d) =
      P.kappa U g S s r.val * (A g S).map (basis (oneVertex g S s κ d)) := by
  have hu : insertion (A g S) r (oneVertex g S s κ d) =
      (A g S).map (basis (oneVertex g S s (κ + Finsupp.single r 1) d)) := by
    rw [oneVertex, insertion_mk]
    erw [Fin.sum_univ_one]
    exact congrArg (fun x ↦ (A g S).map (basis x)) (mk_congr (raise_oneVertex g S s κ d r) _ _)
  have hc := StrataRealization.map_decorated_corolla (A g) U P (L.corolla g)
    (L.leg g) (L.one g) N L.square L.psiForget L.tail L.sectionLaw s
  rw [hu, hc, hc, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _),
    Finsupp.prod_single_index (h := fun (j : ℕ+) (n : ℕ) ↦ P.kappa U g S s j.val ^ n)
      (pow_zero _), pow_one, ← mul_assoc, mul_comm _ (P.kappa U g S s r.val)]

private theorem relabel (s : StableArity g S) (t : StableArity g T) (e : S ≃ T)
    (x : TautologicalStratum g S) :
    insertion (A g T) r (x.relabel e) = C.rename g S T s t e (insertion (A g S) r x) := by
  refine Quotient.inductionOn x ?_
  rintro ⟨G, hg⟩
  change insertion _ _ ((mk G hg).relabel e) = C.rename g S T s t e (insertion _ _ (mk G hg))
  rw [TautologicalStratum.relabel_mk, insertion_mk, insertion_mk, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ L.relabel g S T s t e (mk (raise G v r) hg)

private theorem loop (s : StableArity (g + 1) S)
    (x : TautologicalStratum g (Option (Option S))) :
    insertion (A (g + 1) S) r x.nonseparating =
      N.push g S s (insertion (A g (Option (Option S))) r x) := by
  refine Quotient.inductionOn x ?_
  rintro ⟨G, hg⟩
  change insertion _ _ (mk G hg).nonseparating = N.push g S s (insertion _ _ (mk G hg))
  rw [TautologicalStratum.nonseparating_mk, insertion_mk, insertion_mk, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ L.nonseparating g S s (mk (raise G v r) hg)

private theorem split (s : StableArity g (Option S)) (t : StableArity l (Option T))
    (x : TautologicalStratum g (Option S)) (y : TautologicalStratum l (Option T)) :
    insertion (A (g + l) (S ⊕ T)) r (x.separating y) =
      F.push g l S T s t
        (insertion (A g (Option S)) r x ⊗ₜ[K] (A l (Option T)).map (basis y)) +
      F.push g l S T s t
        ((A g (Option S)).map (basis x) ⊗ₜ[K] insertion (A l (Option T)) r y) := by
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨G, hg⟩ ⟨H, hh⟩
  let z := fun w : TautologicalStratum (g + l) (S ⊕ T) ↦ (A (g + l) _).map (basis w)
  have hsum := G.graph.separating_totalGenus H.graph |>.trans (congrArg₂ (· + ·) hg hh)
  let f := fun v ↦ z (mk (raise (G.separating H) v r) hsum)
  have hs : insertion (A (g + l) (S ⊕ T)) r ((mk G hg).separating (mk H hh)) =
      (∑ v, f (finSumFinEquiv (.inl v))) + ∑ w, f (finSumFinEquiv (.inr w)) := by
    rw [← Fintype.sum_sum_type (fun v ↦ f (finSumFinEquiv v))]
    exact (finSumFinEquiv.sum_comp f).symm
  change insertion _ _ ((mk G hg).separating (mk H hh)) =
    F.push g l S T s t
      (insertion _ _ (mk G hg) ⊗ₜ[K] (A l (Option T)).map (basis (mk H hh))) +
    F.push g l S T s t
      ((A g (Option S)).map (basis (mk G hg)) ⊗ₜ[K] insertion _ _ (mk H hh))
  rw [hs, insertion_mk, insertion_mk, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_sum, map_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← L.separating g l S T s t]
    exact congrArg z (mk_congr (raise_separating_left G H v r) _ _)
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← L.separating g l S T s t]
    exact congrArg z (mk_congr (raise_separating_right G H v r) _ _)

/-- Inserting the positive kappa decoration over the original vertices
realizes multiplication by the corresponding logarithmic kappa class. -/
theorem insertion_eq (s : StableArity g S) (x : TautologicalStratum g S) :
    insertion (A g S) r x = P.kappa U g S s r.val * (A g S).map (basis x) := by
  refine GiventalGraphInduction.induction
    (fun a V _ h y ↦ insertion (A a V) r y = P.kappa U a V h r.val * (A a V).map (basis y))
    (fun _ _ _ h κ d ↦ corolla L r h κ d) ?_ ?_ ?_ g S s x
  · intro a V W _ _ h k e y ih
    rw [relabel L r h k e y, ih, map_mul, P.kappa_rename, L.relabel a V W h k e]
  · intro a V _ h y ih
    rw [loop L r h y, ih, L.nonseparating a V h, L.loopForget.kappa_mul_push P F L.baseChange]
  · intro a b V W _ _ h k y z ih ik
    rw [split L r h k y z, ih, ik, L.separating a b V W h k,
      L.splitForget.kappa_mul_push P N L.baseChange]

/-- The graph-level identity uses all vertices, before any symmetry division. -/
theorem realize (G : DecoratedStableGraph S) (hg : G.graph.totalGenus = g)
    (s : StableArity g S) :
    (∑ v, (A g S).map (basis (mk (raise G v r) hg))) =
      P.kappa U g S s r.val * (A g S).map (basis (mk G hg)) :=
  insertion_eq L r s (mk G hg)

end AxiomaticGW.GKM.GiventalKappaRealization
