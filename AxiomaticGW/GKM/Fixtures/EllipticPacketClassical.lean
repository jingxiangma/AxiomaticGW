/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveClassicalGraph
public import AxiomaticGW.GKM.GiventalNodeFactorization
public import AxiomaticGW.GKM.GiventalUnitBoundary

/-! # The classical packet on the one-marked elliptic curve

The four strata of codimension at most one exhaust the realized graph sum.
The raw self-gluing retains its order-two graph symmetry.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPacketClassical

open TautologicalStratum GenusOnePsi GiventalGraphAction Matrix
open EquivariantCoefficients (Coefficient)
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)

set_option maxRecDepth 10000 in
private theorem bounded_card : (boundedStrata (Fin 1) 1 1).card = 4 := by
  simp only [boundedStrata, strataAtSize_eq_semantic, StableGraphCode.validCandidates_eq_standard,
    StableGraphCode.standardCandidates, DecoratedStableGraph.decorations_eq_standard,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

private theorem fundamental_not_column :
    fundamental 1 (Fin 1) stableArity ∉ Finset.univ.image columns := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  have hc := congrArg codimension hi
  rw [columns_codimension, fundamental_codimension] at hc
  contradiction

private theorem frame : insert (fundamental 1 (Fin 1) stableArity) (Finset.univ.image columns) =
    boundedStrata (Fin 1) 1 1 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    apply (mem_boundedStrata ..).mpr
    rcases Finset.mem_insert.mp hx with rfl | h
    · rw [fundamental_codimension]
      decide
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (columns_codimension i).le
  · rw [bounded_card, Finset.card_insert_of_notMem fundamental_not_column,
      Finset.card_image_of_injective _ columns_injective, Finset.card_univ]
    decide

/-- The fundamental stratum followed by κ₁, the marked ψ and the raw loop. -/
theorem sum_frame {A : Type*} [AddCommMonoid A] (f : TautologicalStratum 1 (Fin 1) → A) :
    ∑ x ∈ boundedStrata (Fin 1) 1 1, f x =
      f (fundamental 1 _ stableArity) + f (columns 0) + f (columns 1) + f (columns 2) := by
  rw [← frame, Finset.sum_insert fundamental_not_column,
    Finset.sum_image (fun _ _ _ _ h ↦ columns_injective h), Fin.sum_univ_three]
  ac_rfl

variable (X : SurfaceTarget) (n : ℕ) (a : Index X → Coefficient)

private abbrev jet := ClassicalBernoulliLoop.certifiedJet

private theorem linear_matrix : GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) 1 =
    Matrix.diagonal (diagonal X) := by
  funext i j
  by_cases h : i = j
  · subst j
    simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, Matrix.diagonal_apply_eq,
      ClassicalBernoulliLoop.linear_entry]
  · simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix,
      Matrix.diagonal_apply_ne _ h, map_zero]

private theorem leg_one (i : Index X) :
    (factors (jet X n)).leg 1 i a = -(a i * diagonal X i) := by
  simp only [factors, leg, linear_matrix, Matrix.diagonal_apply, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, pow_one, neg_one_mul]
  field_simp [(jet X n).euler_ne i]

private theorem fundamental_weight : (factors (jet X n)).stratumCoefficient
    (fundamental 1 (Fin 1) stableArity) (fun _ ↦ a) = ∑ i, a i := by
  rw [Factors.fundamental_coefficient]
  simp only [factors, translation_zero, pow_one, mul_one, leg_zero (jet X n), Fin.prod_univ_one,
    inv_mul_cancel₀ ((jet X n).euler_ne _), one_mul]

private theorem kappa_weight (hn : 1 ≤ n) : (factors (jet X n)).stratumCoefficient
    (columns 0) (fun _ ↦ a) = ∑ i, a i * diagonal X i := by
  have hd := (columns_codimension 0).le.trans hn
  rw [kappa_column, kappaGenerator, oneVertex_codimension] at hd
  rw [kappa_column, kappaGenerator, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  simp only [factors, GiventalUnitBoundary.translation_kappa_one, pow_one,
    inv_mul_cancel₀ ((jet X n).euler_ne _), one_mul, Fin.prod_univ_one, leg_zero (jet X n),
    GiventalJet.vectorCoeff, (ClassicalBernoulliLoop.translation_coefficients X _).2.2]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem psi_weight (hn : 1 ≤ n) : (factors (jet X n)).stratumCoefficient
    (columns 1) (fun _ ↦ a) = -(∑ i, a i * diagonal X i) := by
  have hd := (columns_codimension 1).le.trans hn
  simp only [psi_column, fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add,
    oneVertex_codimension] at hd
  simp only [psi_column, fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add,
    GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd, Fin.prod_univ_one, Pi.single_eq_same,
    leg_one, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [factors, pow_one, translation_zero, mul_one, inv_mul_cancel₀ ((jet X n).euler_ne _),
    one_mul]

private theorem loop_weight (hn : 1 ≤ n) : (factors (jet X n)).stratumCoefficient
    (columns 2) (fun _ ↦ a) = EllipticClassicalDiagonal.loopWeight X (diagonal X) a := by
  rw [loop_column, EllipticClassicalDiagonal.loopWeight_eq]
  change (factors (jet X n)).stratumCoefficient
    (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr stableArity)).stratum
      (fun _ ↦ a) = _
  rw [GiventalNodeFactorization.loop_coefficient _ hn]
  simp only [factors, GiventalEdge.leading (jet X n), linear_matrix, Matrix.diagonal_apply_eq,
    translation_zero, pow_zero, mul_one, Fin.prod_univ_one, leg_zero (jet X n), map_inv₀,
    map_ofNat, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(jet X n).euler_ne i]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

attribute [local instance] strataRealizationModule

/-- The full finite graph equals the signed diagonal expression on every fixed-point
state as soon as the four elementary strata have their geometric realizations. -/
theorem graphClass_eq_classValue (hn : 1 ≤ n) (Z : StrataRealization C 1 (Fin 1))
    (hf : Z.map (StrataModule.basis (fundamental 1 _ stableArity)) = 1)
    (hk : Z.map (StrataModule.basis (columns 0)) = P.kappa U 1 (Fin 1) stableArity 1)
    (hp : Z.map (StrataModule.basis (columns 1)) = P.psi 1 (Fin 1) stableArity 0)
    (hl : Z.map (StrataModule.basis (columns 2)) = N.push 0 (Fin 1) stableArity 1) :
    graphClass (ClassicalBernoulliLoop.certifiedJet X n) 1 Z (fun _ ↦ a) =
      EllipticClassicalDiagonal.classValue X U N P (diagonal X) a := by
  have hd : StableArity.dimension 1 (Fin 1) ≤ n := hn
  rw [graphClass, Factors.class_at_dimension _ _ stableArity hd,
    show Classical.decEq (Fin 1) = (inferInstance : DecidableEq (Fin 1)) from Subsingleton.elim _ _]
  change ∑ x ∈ boundedStrata (Fin 1) 1 1,
    (factors (jet X n)).stratumCoefficient x (fun _ ↦ a) • Z.map (StrataModule.basis x) = _
  rw [sum_frame]
  simp only [fundamental_weight, kappa_weight X n a hn, psi_weight X n a hn, loop_weight X n a hn,
    hf, hk, hp, hl, neg_smul, sub_eq_add_neg, EllipticClassicalDiagonal.classValue]

/-- Forgetful pushforward of the κ marking, multiplication by the old ψ, and the ordered
self-gluing supply the elementary column realizations. -/
theorem graphClass_eq_classValue_of_operations (hn : 1 ≤ n)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S) (F : SeparatingPushforward C I)
    (hbase : (A 1 (Fin 1)).LegPsiCompatible P stableArity)
    (hf : (A 1 (Fin 1)).map (StrataModule.basis (fundamental 1 _ stableArity)) = 1)
    (hnew : (A 1 (Option (Fin 1))).LegPsiCompatible P stableArity.option)
    (hvol : (A 1 (Option (Fin 1))).map (StrataModule.basis
      (fundamental 1 _ stableArity.option)) = 1)
    (hk : (A 1 (Fin 1)).KappaForgetfulCompatible (A 1 (Option (Fin 1))) U stableArity 1)
    (hl : loopExpression.Compatible A F N) :
    graphClass (ClassicalBernoulliLoop.certifiedJet X n) 1 (A 1 (Fin 1)) (fun _ ↦ a) =
      EllipticClassicalDiagonal.classValue X U N P (diagonal X) a := by
  apply graphClass_eq_classValue X n a U N P hn _ hf
  · rw [kappa_column, (A 1 (Fin 1)).map_kappaGenerator _ U P _ 1 hk hnew hvol]
    rfl
  · rw [psi_column, (A 1 (Fin 1)).map_addLegPsi_one P _ hbase, hf, one_mul]
  · rw [loop_column, loopExpression.map_stratum_eq_classValue A F N hl]
    rfl

/-- The zero curve coefficient of the primitive Novikov packet acts on the constant
coefficient of the submitted surface state through the producer's restriction matrix. -/
theorem surfaceClass_zero_eq_classValue (v : Index X → NovikovSeries X.effective Coefficient)
    (Z : StrataRealization C 1 (Fin 1))
    (hf : Z.map (StrataModule.basis (fundamental 1 _ stableArity)) = 1)
    (hk : Z.map (StrataModule.basis (columns 0)) = P.kappa U 1 (Fin 1) stableArity 1)
    (hp : Z.map (StrataModule.basis (columns 1)) = P.psi 1 (Fin 1) stableArity 0)
    (hl : Z.map (StrataModule.basis (columns 2)) = N.push 0 (Fin 1) stableArity 1) :
    (PrimitiveNovikovWindow.frame X).surfaceClass (PrimitiveNovikovWindow.certified X) 0
      (by rw [PrimitiveNovikovWindow.bounded_frame]; exact Finset.mem_insert_self ..) 1 Z
      (fun _ ↦ v) = EllipticClassicalDiagonal.classValue X U N P (diagonal X)
        ((request X).restrictions *ᵥ fun j ↦ v j 0) := by
  rw [PrimitiveNovikovWindow.surfaceClass_zero_eq_bernoulli X stableArity (by decide)]
  exact graphClass_eq_classValue X 1 _ U N P (by decide) Z hf hk hp hl

end AxiomaticGW.GKM.EllipticPacketClassical
