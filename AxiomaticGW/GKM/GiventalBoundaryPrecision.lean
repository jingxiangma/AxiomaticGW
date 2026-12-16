/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDimensionOneSewing
public import AxiomaticGW.GKM.GiventalDivisorStrata

/-! # Loop precision on a boundary normalization

The dimension controlling a pulled-back graph sum is the dimension of the
normalization. On a one-dimensional source only the fundamental stratum and
the four kinds of divisor can contribute, even for a higher-order input jet.
The formula uses the actual graded gluing map before any integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBoundaryPrecision

open GiventalGraphAction TautologicalStratum

variable {A I W K : Type*} [CommRing A] [Algebra ℚ A] [Fintype I]
    [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {S T : Type} [Fintype S] [Fintype T] {N p l r : ℕ}

/-- Retain the original vertex, leg and node factors up to a smaller loop order. -/
def _root_.AxiomaticGW.GKM.GiventalGraphAction.Factors.truncate
    (J : Factors N A I W) (hp : p ≤ N) : Factors p A I W where
  vertex := J.vertex
  leg := J.leg
  edge := J.edge
  swap i j hij := J.swap i j (hij.trans hp)

/-- Truncation preserves each retained decorated graph coefficient. -/
theorem _root_.AxiomaticGW.GKM.GiventalGraphAction.Factors.truncate_stratumCoefficient
    (J : Factors N A I W) (hp : p ≤ N) (x : TautologicalStratum l S)
    (hd : x.codimension ≤ p) (a : S → W) :
    (J.truncate hp).stratumCoefficient x a = J.stratumCoefficient x a := by
  induction x using Quotient.inductionOn with
  | h G =>
    change G.1.codimension ≤ p at hd
    change (if G.1.codimension ≤ p then _ else _) = (if G.1.codimension ≤ N then _ else _)
    rw [if_pos hd, if_pos (hd.trans hp)]
    rfl

/-- Apply a graded restriction to the finite sum before evaluating any geometry of the strata. -/
theorem map_sum_at {V : Type*} [AddCommMonoid V] [Module K V]
    (J : Factors N A I W) (hp : p ≤ N) (out : A → K) (Z : StrataRealization C l S)
    (a : S → W) (f : C.H l S →ₗ[K] V)
    (hf : ∀ d > p, ∀ x ∈ (C.H l S).degree d, f x = 0) :
    f (J.graphClass out l Z a) =
      ∑ x ∈ @boundedStrata S _ (Classical.decEq S) l p,
        out (J.stratumCoefficient x a) • f (Z.map (StrataModule.basis x)) := by
  classical
  simp only [Factors.graphClass, map_sum, map_smul]
  symm
  apply Finset.sum_subset
  · intro x hx
    exact (mem_boundedStrata ..).mpr (((mem_boundedStrata ..).mp hx).trans hp)
  · intro x _ hx
    have hd := lt_of_not_ge (fun h ↦ hx ((mem_boundedStrata ..).mpr h))
    rw [hf _ hd _ (Z.map_basis_degree x), smul_zero]

/-- A linear restriction annihilating degrees above `p` can be computed from the smaller jet. -/
theorem map_truncate {V : Type*} [AddCommMonoid V] [Module K V]
    (J : Factors N A I W) (hp : p ≤ N) (out : A → K) (Z : StrataRealization C l S)
    (a : S → W) (f : C.H l S →ₗ[K] V)
    (hf : ∀ d > p, ∀ x ∈ (C.H l S).degree d, f x = 0) :
    f (J.graphClass out l Z a) = f ((J.truncate hp).graphClass out l Z a) := by
  classical
  rw [map_sum_at J hp out Z a f hf]
  simp only [Factors.graphClass, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [J.truncate_stratumCoefficient hp x ((mem_boundedStrata ..).mp hx)]

/-- On an ordered separating boundary, degrees above the sum of the component
dimensions vanish in the cohomological tensor product. -/
theorem separating (J : Factors N A I W) (out : A → K)
    (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (hd : StableArity.dimension l (Option S) + StableArity.dimension r (Option T) ≤ p)
    (hp : p ≤ N) (Z : StrataRealization C (l + r) (S ⊕ T)) (a : S ⊕ T → W) :
    C.separating l r S T s t (J.graphClass out (l + r) Z a) =
      C.separating l r S T s t ((J.truncate hp).graphClass out (l + r) Z a) := by
  apply map_truncate J hp out Z a (C.separating l r S T s t).toLinearMap
  intro d h x hx
  exact GiventalDimensionOneSewing.tensor_zero_above_dimensions s t (hd.trans_lt h)
    (C.separating_degree l r S T s t d x hx)

/-- On an ordered nonseparating boundary, it suffices to know the jet through
the dimension of the connected normalization with both branches marked. -/
theorem nonseparating (J : Factors N A I W) (out : A → K) (s : StableArity (l + 1) S)
    (hd : StableArity.dimension l (Option (Option S)) ≤ p) (hp : p ≤ N)
    (Z : StrataRealization C (l + 1) S) (a : S → W) :
    C.nonseparating l S s (J.graphClass out (l + 1) Z a) =
      C.nonseparating l S s ((J.truncate hp).graphClass out (l + 1) Z a) := by
  apply map_truncate J hp out Z a (C.nonseparating l S s).toLinearMap
  intro d h x hx
  exact C.eq_zero_of_dimension_lt l _ (StableArity.double_option_iff.mpr s) d _
    (C.nonseparating_degree l S s d x hx) (hd.trans_lt h)

/-- Complete separating restriction on a source of dimension at most one. Each
summand retains its original graph automorphism weight and full curve coefficient. -/
theorem separating_divisors (J : Factors N A I W) (out : A → K)
    (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (hd : StableArity.dimension l (Option S) + StableArity.dimension r (Option T) ≤ 1)
    (hn : 1 ≤ N) (Z : StrataRealization C (l + r) (S ⊕ T)) (a : S ⊕ T → W) :
    let f := C.separating l r S T s t
    let w := fun x ↦ out ((J.truncate hn).stratumCoefficient x a)
    let z := fun x ↦ f (Z.map (StrataModule.basis x))
    f (J.graphClass out (l + r) Z a) =
      w (fundamental _ _ (s.separating t)) • z (fundamental _ _ (s.separating t)) +
        ∑ x ∈ GiventalDivisorStrata.divisors (S ⊕ T) (l + r), w x • z x := by
  dsimp only
  rw [separating J out s t hd hn, GiventalDivisorStrata.graphClass_one _ _ _ (s.separating t)]
  simp only [map_add, map_smul, map_sum]

/-- Complete nonseparating restriction on a source of dimension at most one. -/
theorem nonseparating_divisors (J : Factors N A I W) (out : A → K) (s : StableArity (l + 1) S)
    (hd : StableArity.dimension l (Option (Option S)) ≤ 1) (hn : 1 ≤ N)
    (Z : StrataRealization C (l + 1) S) (a : S → W) :
    let f := C.nonseparating l S s
    let w := fun x ↦ out ((J.truncate hn).stratumCoefficient x a)
    let z := fun x ↦ f (Z.map (StrataModule.basis x))
    f (J.graphClass out (l + 1) Z a) =
      w (fundamental _ _ s) • z (fundamental _ _ s) +
        ∑ x ∈ GiventalDivisorStrata.divisors S (l + 1), w x • z x := by
  dsimp only
  rw [nonseparating J out s hd hn, GiventalDivisorStrata.graphClass_one _ _ _ s]
  simp only [map_add, map_smul, map_sum]

end AxiomaticGW.GKM.GiventalBoundaryPrecision
