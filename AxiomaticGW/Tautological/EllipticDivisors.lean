/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.Fixtures.GenusOnePsiReplay
public import AxiomaticGW.Tautological.KappaRealization
public import AxiomaticGW.Tautological.GluingForgetful

/-! # Divisors on the one-marked elliptic curve

The difference of the two original admcycles rows is 72 times kappa minus psi.
Together with the independently checked psi relation this realizes both
as one twenty-fourth of the raw nonseparating pushforward.
-/

@[expose] public section
namespace AxiomaticGW.GenusOnePsi
open RelationCertificate

/-- The first held column is the positive kappa generator of index one. -/
theorem kappa_column :
    columns 0 = TautologicalStratum.kappaGenerator 1 (Fin 1) stableArity 1 := by
  have hvector : DecoratedStableGraph.kappaVector 1 (fun _ ↦ 1) =
      (Finsupp.single 1 1 : ℕ+ →₀ ℕ) := by
    have hcoordinates : (fun i : Fin 1 ↦ (Finsupp.single 1 1 : ℕ+ →₀ ℕ)
        (DecoratedStableGraph.kappaIndex 1 i)) = fun _ ↦ 1 := by
      funext i
      fin_cases i
      exact Finsupp.single_eq_same
    rw [← hcoordinates]
    apply DecoratedStableGraph.kappaVector_truncate
    intro i hi
    apply Finsupp.single_eq_of_ne
    intro heq
    subst i
    norm_num at hi
  change columns 0 = TautologicalStratum.oneVertex 1 (Fin 1) stableArity
    (Finsupp.single 1 1) (fun _ ↦ 0)
  rw [← hvector]
  apply TautologicalStratum.mk_eq_mk_of_isomorphic?
  simp only [graph, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

/-- The row difference cancels the nonseparating column before realization. -/
theorem evaluated_kappa_eq_psi {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 1 (Fin 1) →ₗ[ℚ] V)
    (hrows : ∀ i, ev (interpret columns (rows i)) = 0) :
    ev (StrataModule.basis (columns 0)) = ev (StrataModule.basis (columns 1)) := by
  let claim : Coordinates 3 := ![1, -1, 0]
  let witness : Certificate 2 := ⟨![1 / 72, -(1 / 72)]⟩
  have h := evaluation_eq_zero columns rows claim witness (by decide +kernel) ev hrows
  rw [interpret_apply, Fin.sum_univ_three] at h
  change ev ((1 : ℚ) • _ + (-1 : ℚ) • _ + (0 : ℚ) • _) = 0 at h
  simpa only [one_smul, neg_one_smul, zero_smul, add_zero, ← sub_eq_add_neg, map_sub,
    sub_eq_zero] using h

attribute [local instance] strataRealizationModule

/-- The realized kappa, cotangent and nonseparating columns are identified by
the two held relation rows and the primitive marking, forgetful and gluing maps. -/
theorem realized_divisors {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (hbase : (A 1 (Fin 1)).LegPsiCompatible P stableArity)
    (hfund : (A 1 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 (Fin 1) stableArity)) = 1)
    (hnew : (A 1 (Option (Fin 1))).LegPsiCompatible P stableArity.option)
    (hvol : (A 1 (Option (Fin 1))).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 (Option (Fin 1)) stableArity.option)) = 1)
    (hk : (A 1 (Fin 1)).KappaForgetfulCompatible (A 1 (Option (Fin 1))) U stableArity 1)
    (hn : loopExpression.Compatible A F N)
    (hrows : ∀ i, (A 1 (Fin 1)).map (interpret columns (rows i)) = 0) :
    P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0 ∧
    P.psi 1 (Fin 1) stableArity 0 = (1 / 24 : ℚ) • N.push 0 (Fin 1) stableArity 1 := by
  constructor
  · have h := evaluated_kappa_eq_psi _ hrows
    rw [kappa_column, (A 1 (Fin 1)).map_kappaGenerator _ U P _ 1 hk hnew hvol,
      psi_column, (A 1 (Fin 1)).map_addLegPsi_one P _ hbase, hfund, one_mul] at h
    exact h
  · have h := realized_psi GenusOnePsiReplay.presentation GenusOnePsiReplay.accepted
      (A 1 (Fin 1)) P hbase hfund hrows
    rw [loopExpression.map_stratum_eq_classValue A F N hn] at h
    exact h

end AxiomaticGW.GenusOnePsi
