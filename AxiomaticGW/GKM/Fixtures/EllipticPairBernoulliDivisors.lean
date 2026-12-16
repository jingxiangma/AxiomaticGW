/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliJet
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalMoments
public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame
public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.GKM.GiventalUnitBoundary

/-! # Two-marked elliptic Bernoulli coefficients through codimension one

A single marked cotangent kills all strata of codimension at least two.
The two marked legs contribute with the opposite sign to the forgotten
marking, and the irreducible divisor uses the raw ordered loop divided by two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairBernoulliDivisors

open EquivariantCoefficients GiventalGraphAction GiventalEllipticTwoFrame
open TautologicalStratum GiventalNodeFactorization
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open ClassicalBernoulliLoop (certifiedJet)

variable (X : SurfaceTarget) (n : ℕ) (A B : Index X → Coefficient)

/-- The common contraction of the two inputs with the linear Bernoulli diagonal. -/
def weight : Coefficient := ∑ i, A i * B i * diagonal X i

private theorem linear_entry (i j : Index X) :
    GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) 1 i j =
      if i = j then diagonal X i else 0 := by
  simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, Matrix.diagonal_apply,
    apply_ite (PowerSeries.coeff _), ClassicalBernoulliLoop.linear_entry, map_zero]

private theorem leg_one (i : Index X) :
    (factors (certifiedJet X n)).leg 1 i A = -(A i * diagonal X i) := by
  simp only [factors, leg, linear_entry, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, pow_one, neg_one_mul]
  field_simp [(certifiedJet X n).euler_ne i]

/-- The fundamental coefficient is the genus-one trace. -/
theorem fundamental_weight :
    (factors (certifiedJet X n)).stratumCoefficient (fundamental 1 _ stable) ![A, B] =
      ∑ i, A i * B i := by
  rw [Factors.fundamental_coefficient]
  simp only [factors, translation_zero, pow_one, mul_one, leg_zero (certifiedJet X n),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    inv_mul_cancel₀ ((certifiedJet X n).euler_ne _), one_mul]

variable (hn : 1 ≤ n)
include hn

/-- The quadratic translation contributes one copy of the common weight. -/
theorem kappa_weight :
    (factors (certifiedJet X n)).stratumCoefficient (kappaGenerator 1 _ stable 1) ![A, B] =
      weight X A B := by
  have hd := (kappaGenerator_codimension 1 _ stable 1).le.trans hn
  rw [kappaGenerator, oneVertex_codimension] at hd
  rw [kappaGenerator, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  simp only [factors, GiventalUnitBoundary.translation_kappa_one, pow_one,
    inv_mul_cancel₀ ((certifiedJet X n).euler_ne _), one_mul, Fin.prod_univ_two,
    leg_zero (certifiedJet X n), GiventalJet.vectorCoeff, Matrix.cons_val_zero,
    Matrix.cons_val_one, (ClassicalBernoulliLoop.translation_coefficients X _).2.2, weight]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Each inverse-loop leg contributes the negative of the translation weight. -/
theorem psi_weight (j : Fin 2) :
    (factors (certifiedJet X n)).stratumCoefficient (psi j) ![A, B] = -weight X A B := by
  have h : kappaDegree 0 + ∑ s : Fin 2, (Pi.single j 1 : Fin 2 → ℕ) s ≤ n := by
    simpa only [kappaDegree, Finsupp.sum_zero_index, zero_add, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using hn
  rw [psi, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ h, weight,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases j <;>
    simp +decide only [Fin.prod_univ_two, Pi.single_apply, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, leg_one] <;>
    simp only [factors, translation_zero, pow_one, inv_mul_cancel₀ ((certifiedJet X n).euler_ne _),
      mul_one, one_mul, leg_zero (certifiedJet X n)] <;> ring

/-- The raw ordered self-gluing carries the order-two flag symmetry. -/
theorem loop_weight :
    (factors (certifiedJet X n)).stratumCoefficient irreducible ![A, B] = weight X A B / 2 := by
  rw [irreducible, loop_coefficient _ hn]
  simp only [factors, GiventalEdge.leading (certifiedJet X n), linear_entry, if_true,
    translation_zero, pow_zero, mul_one, Fin.prod_univ_two, leg_zero (certifiedJet X n),
    Matrix.cons_val_zero, Matrix.cons_val_one, map_inv₀, map_ofNat, div_eq_inv_mul, weight]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(certifiedJet X n).euler_ne i]

/-- The separating edge joins a genus-one vertex to the marked rational
tail. Its inverse metric cancels the trivalent rational vertex norm. -/
theorem tail_weight :
    (factors (certifiedJet X n)).stratumCoefficient tail ![A, B] = weight X A B := by
  rw [tail, Factors.stratumCoefficient_relabel, bridge_coefficient _ hn, bridge_automorphisms]
  simp only [one_ne_zero, false_and, if_false, Nat.cast_one, inv_one, map_one, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_two, Function.comp_apply,
    factors, translation_zero, pow_zero, pow_one, inv_mul_cancel₀ ((certifiedJet X n).euler_ne _),
    leg_zero (certifiedJet X n), GiventalEdge.leading (certifiedJet X n), linear_entry,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, weight]
  apply Finset.sum_congr rfl
  intro i _
  rw [show finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin 0 ⊕ Fin 2) = 0 by rfl,
    show finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin 0 ⊕ Fin 2) = 1 by rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp [(certifiedJet X n).euler_ne i]

variable {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 1 (Fin 2))

/-- All six contributions to a linear test supported through codimension one. -/
theorem map_graph {V : Type*} [AddCommMonoid V] [Module Coefficient V]
    (f : C.H 1 (Fin 2) →ₗ[Coefficient] V)
    (hf : ∀ d > 1, ∀ x ∈ (C.H 1 (Fin 2)).degree d, f x = 0) :
    f (graphClass (certifiedJet X n) 1 Z ![A, B]) =
      (∑ i, A i * B i) • f (Z.map (StrataModule.basis (fundamental 1 _ stable))) +
      weight X A B • f (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) +
      ((-weight X A B) • f (Z.map (StrataModule.basis (psi 0))) +
        (-weight X A B) • f (Z.map (StrataModule.basis (psi 1)))) +
      (weight X A B / 2) • f (Z.map (StrataModule.basis irreducible)) +
      weight X A B • f (Z.map (StrataModule.basis tail)) := by
  rw [graphClass, GiventalBoundaryPrecision.map_sum_at _ hn id Z _ f hf,
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2)) from Subsingleton.elim _ _,
    sum_frame]
  simp only [id_eq, fundamental_weight, kappa_weight X n A B hn, psi_weight X n A B hn,
    loop_weight X n A B hn, tail_weight X n A B hn]

/-- Testing at either marking cancels the two inverse-loop legs against
the translation. The raw loop accounts for the entire linear Hodge term. -/
theorem single_psi (P : PsiClasses C) (I : StableCurveIntegration C) (i : Fin 2)
    (hk : I.integrate 1 _ stable (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1)) *
      P.psi 1 _ stable i) = 2 / 24)
    (hp : ∀ j, I.integrate 1 _ stable (Z.map (StrataModule.basis (psi j)) *
      P.psi 1 _ stable i) = 1 / 24)
    (hl : I.integrate 1 _ stable (Z.map (StrataModule.basis irreducible) *
      P.psi 1 _ stable i) = 1)
    (ht : I.integrate 1 _ stable (Z.map (StrataModule.basis tail) * P.psi 1 _ stable i) = 0) :
    I.integrate 1 _ stable (graphClass (certifiedJet X n) 1 Z ![A, B] * P.psi 1 _ stable i) =
      EllipticPairClassicalMoments.value X A B 1 := by
  let test := (I.integrate 1 _ stable).comp (LinearMap.mulRight Coefficient (P.psi 1 _ stable i))
  have cut (d : ℕ) (hd : 1 < d) (x : C.H 1 (Fin 2)) (hx : x ∈ (C.H 1 (Fin 2)).degree d) :
      test x = 0 := by
    exact I.integrate_of_degree_ne 1 _ stable (d + 1) _
      (SetLike.mul_mem_graded hx (P.psi_degree 1 _ stable i))
      (by rw [show StableArity.dimension 1 (Fin 2) = 2 by decide]; omega)
  have hz : I.integrate 1 _ stable (Z.map (StrataModule.basis (fundamental 1 _ stable)) *
      P.psi 1 _ stable i) = 0 := by
    apply I.integrate_of_degree_ne 1 _ stable _ _
      (SetLike.mul_mem_graded (Z.map_basis_degree _) (P.psi_degree 1 _ stable i))
    rw [fundamental_codimension]
    decide
  have h := map_graph X n A B hn Z test cut
  simp only [test, LinearMap.comp_apply, LinearMap.mulRight_apply, hz, hk, hp, hl, ht,
    smul_eq_mul, mul_zero, zero_add, mul_one, add_zero] at h
  rw [h]
  calc
    _ = weight X A B / 2 := by ring
    _ = EllipticPairClassicalMoments.value X A B 1 := by
      simp only [weight, EllipticPairClassicalMoments.value, ↓reduceIte,
        EllipticClassicalReplay.primary, Pi.mul_apply, Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold diagonal
      ring

end AxiomaticGW.GKM.EllipticPairBernoulliDivisors
