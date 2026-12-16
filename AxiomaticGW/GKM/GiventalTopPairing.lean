/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovTopological

/-! # Pairing a reconstructed graph class with a top-degree test class

Only the undecorated one-vertex graph contributes. For an elliptic curve with
one marking this extracts the trace of the moving insertion at the selected
effective curve class, with the metric factors cancelling before extraction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction.Factors

open TautologicalStratum
variable {K L ι W : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι]
    [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L} {N genus : ℕ}
    {S : Type} [Fintype S]

/-- A linear functional annihilating higher codimensions selects the moving
fundamental coefficient. Its target may itself be a space of classes. -/
theorem map_graphClass_fundamental {V : Type*} [AddCommMonoid V] [Module L V]
    (J : Factors N K ι W) (out : K → L) (st : StableArity genus S)
    (Z : StrataRealization C genus S)
    (hfund : Z.map (StrataModule.basis (fundamental genus S st)) = 1)
    (a : S → W) (f : C.H genus S →ₗ[L] V)
    (hf : ∀ d > 0, ∀ y ∈ (C.H genus S).degree d, f y = 0) :
    f (J.graphClass out genus Z a) =
      out (J.stratumCoefficient (fundamental genus S st) a) • f 1 := by
  classical
  unfold graphClass
  rw [map_sum, Finset.sum_eq_single (fundamental genus S st)]
  · rw [map_smul, hfund]
  · intro y _ hy
    have hpos : 0 < y.codimension :=
      lt_of_not_ge (fun h ↦ hy (eq_fundamental_of_codimension_zero st y h))
    rw [map_smul, hf _ hpos _ (Z.map_basis_degree y), smul_zero]
  · intro h
    exact (h ((@mem_boundedStrata S _ (Classical.decEq _) _ _ _).mpr
      ((fundamental_codimension ..).trans_le (Nat.zero_le _)))).elim

/-- A top-degree test selects the fundamental coefficient of the whole graph sum. -/
theorem graphClass_mul_top (J : Factors N K ι W) (out : K → L) (st : StableArity genus S)
    (Z : StrataRealization C genus S)
    (hfund : Z.map (StrataModule.basis (fundamental genus S st)) = 1)
    (a : S → W) (x : C.H genus S) (hx : x ∈ (C.H genus S).degree (StableArity.dimension genus S)) :
    J.graphClass out genus Z a * x = out (J.stratumCoefficient (fundamental genus S st) a) • x := by
  have h := J.map_graphClass_fundamental out st Z hfund a (LinearMap.mulRight L x)
    (fun d hd y hy ↦ C.eq_zero_of_dimension_lt _ _ st _ _ (SetLike.mul_mem_graded hy hx) (by omega))
  simpa only [LinearMap.mulRight_apply, one_mul] using h

end AxiomaticGW.GKM.GiventalGraphAction.Factors

namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open GiventalNovikovJet GiventalNovikovEdge
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

variable {S : Type} [Fintype S] {genus : ℕ}

/-- In any stable genus and arity a top-degree class pairs with the moving
topological correlator. The coefficient is extracted after all state products. -/
theorem graphClass_mul_top (c : Certified D E N g h R T) (β : B) (hb : β ∈ D.bounded E)
    (st : StableArity genus S) (Z : StrataRealization C genus S)
    (hfund : Z.map (StrataModule.basis (TautologicalStratum.fundamental genus S st)) = 1)
    (a : S → ι → NovikovSeries D K) (x : C.H genus S)
    (hx : x ∈ (C.H genus S).degree (StableArity.dimension genus S)) :
    graphClass c β hb genus Z a * x =
      coeffAt ⟨β, hb⟩ ((topological c).omega genus S st (fun s i ↦ project D E (a s i))) • x := by
  rw [graphClass, GiventalGraphAction.Factors.graphClass_mul_top _ _ st Z hfund _ _ hx,
    fundamental_eq_topological]

/-- For surface-basis insertions, a top-degree cotangent ancestor factors as the
Novikov coefficient of the transported topological theory times the stable-curve ψ integral. -/
theorem integrate_surfaceClass_top_psi (c : Certified D E N g h R T)
    {P Q eta : Matrix ι ι (NovikovSeries D K)} {u : ι → NovikovSeries D K}
    (F : GiventalNovikovFrame.Certified D E g P Q eta u) (β : B) (hb : β ∈ D.bounded E)
    (st : StableArity genus S) (Z : StrataRealization C genus S)
    (hfund : Z.map (StrataModule.basis (TautologicalStratum.fundamental genus S st)) = 1)
    (psi : PsiClasses C) (I : StableCurveIntegration C) (a : S → ι → NovikovSeries D K)
    (k : S → ℕ) (hk : ∑ s, k s = StableArity.dimension genus S) :
    I.integrate genus S st (F.surfaceClass c β hb genus Z a * psi.monomial genus S st k) =
      coeffAt ⟨β, hb⟩ ((topological c).omega genus S st
        (fun s ↦ F.basisEquiv (fun i ↦ project D E (a s i)))) *
          I.integrate genus S st (psi.monomial genus S st k) := by
  have hx := psi.monomial_degree genus S st k
  rw [hk] at hx
  rw [GiventalNovikovFrame.Certified.surfaceClass, graphClass_mul_top c β hb st Z hfund _ _ hx,
    map_smul, smul_eq_mul]
  simp_rw [← F.restrict_project]

/-- Multiplication by the marked elliptic cotangent leaves only the actual trace of
the moving marking. The coefficient is taken in the full effective curve class. -/
theorem elliptic_graphClass_mul_psi (c : Certified D E N g h R T) (β : B) (hb : β ∈ D.bounded E)
    (st : StableArity 1 (Fin 1)) (Z : StrataRealization C 1 (Fin 1))
    (hfund : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 (Fin 1) st)) = 1)
    (psi : PsiClasses C) (a : Fin 1 → ι → NovikovSeries D K) :
    graphClass c β hb 1 Z a * psi.psi 1 (Fin 1) st 0 =
      (∑ i, a 0 i β) • psi.psi 1 (Fin 1) st 0 := by
  have hx := psi.psi_degree 1 (Fin 1) st 0
  change _ ∈ (C.H 1 (Fin 1)).degree (StableArity.dimension 1 (Fin 1)) at hx
  rw [graphClass_mul_top c β hb st Z hfund _ _ hx]
  apply congrArg (fun t : K ↦ t • psi.psi 1 (Fin 1) st 0)
  change coeffAt ⟨β, hb⟩
    ((FixedPointAlgebra.algebra c.inverseMetricUnit).correlator 1 (Fin 1) _) = _
  rw [FixedPointTFT.correlator_eq]
  simp only [pow_one, Units.inv_mul, one_mul, Fin.prod_univ_one]
  rw [← map_sum, coeffAt_project]
  exact map_sum (NovikovSeries.coeff D β) _ _

end AxiomaticGW.GKM.GiventalNovikovGraphAction
