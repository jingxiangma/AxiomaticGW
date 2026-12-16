/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.GeneratorQuadraticFactors
public import AxiomaticGW.GKM.Fixtures.EllipticPairLinearTrace
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailTrace
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame
public import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # Divisor terms at a retained Mori generator

Pair the translation with each leg and with the rational bridge before
extracting the coefficient. Each difference kills the classical diagonal.
At the self-node only the moving basis contributes in positive degree.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection.PairDivisor

open GiventalNodeFactorization PrimitiveBlowupPacket
open PrimitiveElliptic (moving)
open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalEllipticTwoFrame TautologicalStratum
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) {E : ℕ}
    (hb : generator X d ∈ X.effective.bounded E)
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {P : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    (j l : Index X)

/-- Keep the rational automorphism weights in the projected graph. -/
local instance : Algebra ℚ (DualNumber Coefficient) := dualAlgebra Coefficient

local notation "ε" => extract X Coefficient d
local notation "J" => factors X Coefficient d hb jet
local notation "A" => Matrix.col (Matrix.map P ε) j
local notation "B" => Matrix.col (Matrix.map P ε) l

/-- The coefficient of a single stratum with the two moving basis columns. -/
def weight (x : TautologicalStratum 1 (Fin 2)) : Coefficient :=
  ((J).stratumCoefficient x ![A, B]).snd

local notation "W" => weight X d hb (P := P) jet j l

include hb jet in
private theorem cancel (i : Index X) : ε (g i) * ε (h i) = 1 :=
  (mul_comm ..).trans ((laws X Coefficient d hb jet).reciprocal i)

private theorem kappa_weight :
    W (kappaGenerator 1 _ stable 1) =
      (∑ i, (∑ k, ε (R 1 i k)) * (A i * B i)).snd := by
  have hd := (kappaGenerator_codimension 1 _ stable 1).le.trans (by decide : 1 ≤ 2)
  rw [kappaGenerator, oneVertex_codimension] at hd
  rw [weight, kappaGenerator, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  simp only [vertex_kappa, pow_one, cancel X d hb jet, one_mul, Fin.prod_univ_two,
    leg_zero, cons_val_zero, cons_val_one]

private theorem leg_weight (s : Fin 2) :
    W (psi s) =
      (∑ i, ![A, B] (1 - s) i * -(∑ k, ε (R 1 i k) * ![A, B] s k)).snd := by
  have hd : GiventalGraphAction.kappaDegree 0 + ∑ t : Fin 2, (Pi.single s 1 : Fin 2 → ℕ) t ≤ 2 := by
    simpa only [GiventalGraphAction.kappaDegree, Finsupp.sum_zero_index, zero_add, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using (by decide : 1 ≤ 2)
  rw [weight, psi, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  apply congrArg TrivSqZeroExt.snd
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases s <;>
    simp +decide only [Fin.prod_univ_two, Pi.single_apply, ↓reduceIte, cons_val_zero, cons_val_one,
      vertex_empty, pow_one, cancel X d hb jet, one_mul, leg_one, leg_zero]
  · exact mul_comm _ _
  · rfl

private theorem tail_weight :
    W tail = (∑ i, ∑ k, ε (R 1 i k) * (A k * B k)).snd := by
  rw [weight, tail, GiventalGraphAction.Factors.stratumCoefficient_relabel,
    bridge_coefficient _ (by decide), bridge_automorphisms]
  simp only [one_ne_zero, false_and, if_false, Nat.cast_one, inv_one, map_one, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_two, Function.comp_apply,
    vertex_empty, pow_one, pow_zero, cancel X d hb jet, edge_zero, leg_zero]
  apply congrArg TrivSqZeroExt.snd
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change ε (R 1 i k) * ε (h k) * (ε (g k) * (A k * B k)) = _
  rw [mul_assoc, ← mul_assoc (ε (h k)), (laws X Coefficient d hb jet).reciprocal, one_mul]

include native

private theorem off_diagonal (i k : Index X) (x : DualNumber Coefficient)
    (hz : i = k → x = 0) :
    (ε (R 1 i k) * x).snd = PrimitiveLoopTranslation.offDiagonal X d i k * x.fst := by
  by_cases he : i = k
  · rw [hz he, mul_zero, TrivSqZeroExt.snd_zero, TrivSqZeroExt.fst_zero, mul_zero]
  have hr := congrFun (congrFun native.linear i) k
  simp only [Matrix.map_apply] at hr
  simp only [hr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map,
    LinearMap.proj_apply, op_smul_eq_smul, smul_eq_mul, PrimitiveElliptic.linear_constant,
    PrimitiveElliptic.linear_coefficient, PrimitiveElliptic.linear, Matrix.add_apply,
    diagonal_apply_ne _ he, zero_mul, zero_add, add_zero]
  exact mul_comm _ _

private theorem translation_leg (s : Fin 2) :
    W (kappaGenerator 1 _ stable 1) + W (psi s) =
      ∑ i, ∑ k, PrimitiveLoopTranslation.offDiagonal X d i k *
        (((request X).restrictions i (![j, l] s) - (request X).restrictions k (![j, l] s)) *
          (request X).restrictions i (![j, l] (1 - s))) := by
  rw [kappa_weight, leg_weight, ← TrivSqZeroExt.snd_add, ← Finset.sum_add_distrib,
    TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp (b c : Index X) := congrFun (congrFun native.basis b) c
  simp only [Matrix.map_apply] at hp
  have col (t : Fin 2) : ![A, B] t = (P.map ε).col (![j, l] t) := by fin_cases t <;> rfl
  have prod : A i * B i = ![A, B] s i * ![A, B] (1 - s) i := by
    fin_cases s
    · rfl
    · exact mul_comm _ _
  rw [prod, show ε (R 1 i k) * (![A, B] s i * ![A, B] (1 - s) i) +
      ![A, B] (1 - s) i * -(ε (R 1 i k) * ![A, B] s k) =
      ε (R 1 i k) * ((![A, B] s i - ![A, B] s k) * ![A, B] (1 - s) i) by ring,
    off_diagonal X d native i k _ (by intro h; rw [h, sub_self, zero_mul])]
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, col, col_apply, Matrix.map_apply, hp,
    TrivSqZeroExt.fst_map, forward_fst]

private theorem translation_tail :
    W (kappaGenerator 1 _ stable 1) - W tail =
      ∑ i, ∑ k, PrimitiveLoopTranslation.offDiagonal X d i k *
        ((request X).restrictions i j * (request X).restrictions i l -
         (request X).restrictions k j * (request X).restrictions k l) := by
  rw [kappa_weight, tail_weight]
  simp only [Finset.sum_mul, TrivSqZeroExt.snd_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← TrivSqZeroExt.snd_sub, ← mul_sub,
    off_diagonal X d native i k _ (by intro h; rw [h, sub_self])]
  have hp (b c : Index X) := congrFun (congrFun native.basis b) c
  simp only [Matrix.map_apply] at hp
  simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, col_apply, Matrix.map_apply, hp,
    TrivSqZeroExt.fst_map, forward_fst]

private theorem ordered_loop :
    W irreducible =
      (∑ i, EllipticClassicalDiagonal.diagonal X i *
        (moving X d ((request X).restrictions.col j) i * (request X).restrictions i l +
         moving X d ((request X).restrictions.col l) i * (request X).restrictions i j)) / 2 := by
  have half : algebraMap ℚ (DualNumber Coefficient) (2 : ℚ)⁻¹ =
      TrivSqZeroExt.inl (algebraMap ℚ Coefficient (2 : ℚ)⁻¹) := rfl
  rw [weight, irreducible, loop_coefficient _ (by decide), half, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, op_smul_eq_smul, smul_zero,
    add_zero, smul_eq_mul, map_inv₀, map_ofNat, div_eq_inv_mul, TrivSqZeroExt.snd_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [edge_zero, vertex_empty, pow_zero, mul_one, Fin.prod_univ_two, leg_zero,
    cons_val_zero, cons_val_one]
  rw [mul_assoc, ← mul_assoc (ε (h i)), (laws X Coefficient d hb jet).reciprocal, one_mul]
  have hr := congrFun (congrFun native.linear i) i
  have hp (b : Index X) := congrFun (congrFun native.basis i) b
  simp only [Matrix.map_apply] at hr hp
  simp only [col_apply, Matrix.map_apply, hp, hr, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, LinearMap.proj_apply, op_smul_eq_smul,
    smul_eq_mul, forward_fst, forward_snd, PrimitiveElliptic.linear_constant,
    PrimitiveElliptic.linear_coefficient, PrimitiveElliptic.linear_diagonal,
    diagonal_apply_eq, Pi.zero_apply, mul_zero, add_zero]
  ring

/-- Weight the kappa and leg terms by the single-cotangent pairings and
the ordered loop by its raw genus-zero volume. -/
theorem divisor_sum :
    W (kappaGenerator 1 _ stable 1) * (2 / 24) +
      (W (psi 0) * (1 / 24) + W (psi 1) * (1 / 24)) + W irreducible =
    EllipticPairLinearTrace.value X d
      ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  have h := congrArg₂ (· + ·) (translation_leg X d hb jet native j l 0)
    (translation_leg X d hb jet native j l 1)
  simp only [sub_zero, sub_self, cons_val_zero, cons_val_one, ← Finset.sum_add_distrib,
    ← mul_add] at h
  rw [ordered_loop X d hb jet native, EllipticPairLinearTrace.value]
  simp only [col_apply]
  rw [← h]
  ring

/-- Combining both inverse legs with the translation and rational bridge
leaves exactly the product of the two restriction differences. -/
theorem tail_sum :
    W (kappaGenerator 1 _ stable 1) + W (psi 0) + W (psi 1) + W tail =
      EllipticPairTailTrace.value X d
        ((request X).restrictions.col j) ((request X).restrictions.col l) := by
  have h := congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (translation_leg X d hb jet native j l 0)
      (translation_leg X d hb jet native j l 1))
    (translation_tail X d hb jet native j l)
  simp only [sub_zero, sub_self, cons_val_zero, cons_val_one, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib] at h
  rw [EllipticPairTailTrace.value]
  simp only [col_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end AxiomaticGW.GKM.GeneratorProjection.PairDivisor
