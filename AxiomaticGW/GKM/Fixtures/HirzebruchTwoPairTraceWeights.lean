/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTrace
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame

/-! # The four divisor contributions and the ordered loop at the exceptional double

The coefficient of a product of the linear loop and two marked columns
has six ordered placements. In particular both first-order contributions
must be kept when forming the translation, the legs and the bridge.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients GiventalNovikovGraphAction GiventalNovikovEdge Matrix
open GiventalNodeFactorization GiventalEllipticTwoFrame TautologicalStratum
open SurfaceQuadratic.QuadraticContraction

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "V" => NovikovSeries D₁ Coefficient
local notation "M" => Matrix (Fin 4) (Fin 4) V
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

/-- All distributions of twice the exceptional class in a threefold product. -/
def triple (a b c : V) : Coefficient :=
  a 0 * (b 0 * c β + b ε * c ε + b β * c 0) +
    a ε * (b 0 * c ε + b ε * c 0) + a β * (b 0 * c 0)

/-- A single cotangent tests the translation twice, each inverse leg once,
and the ordered self-node with its automorphism factor. -/
def pairDivisor (P : M) (R : ℕ → M) (j l : Fin 4) : Coefficient :=
  (∑ i, ∑ k, (2 * triple (R 1 i k) (P i j) (P i l) -
    triple (R 1 i k) (P k j) (P i l) - triple (R 1 i k) (P i j) (P k l))) / 24 +
      (∑ i, triple (R 1 i i) (P i j) (P i l)) / 2

/-- The two possible off-diagonal entries of the submitted linear loop at
twice the exceptional curve. Its diagonal drops out in the bridge test. -/
def DoubleOffDiagonal (R : ℕ → M) : Prop :=
  ∀ i k, i ≠ k → R 1 i k β =
    if i = 1 ∧ k = 3 then -(2*y^2+4*x*y)/(x-y)^5
    else if i = 3 ∧ k = 1 then (2*x^2+4*x*y)/(x-y)^5 else 0

/-- Rational scalars in the energy-two quotient for
the six ordered distributions in the triple product. -/
local instance : Algebra ℚ (Coefficients D₁ Coefficient 2) := rationalAlgebra D₁ Coefficient 2
local notation "π" => project D₁ 2
local notation "out" => coeffAtLinear (D := D₁) (K := Coefficient) (Subtype.mk β double_mem)

private theorem triple_project (a b c : V) : out (π a * (π b * π c)) = triple a b c := by
  have h₂ : (b * c) β = b 0 * c β + b ε * c ε + b β * c 0 := by
    change NovikovSeries.coeff D₁ β (b * c) = _
    rw [NovikovSeries.coeff_mul, double_splittings, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
    rfl
  have h₁ : (b * c) ε = b 0 * c ε + b ε * c 0 := by
    rw [← show SmallQuantumGeneratorComparison.generator X 0 = ε by decide +kernel,
      ← GeneratorProjection.snd_extract X Coefficient 0 (b * c), map_mul,
      TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
    rw [mul_comm (GeneratorProjection.extract X Coefficient 0 c).fst]
    rfl
  have h₀ : (b * c) 0 = b 0 * c 0 := by
    change NovikovSeries.coeff D₁ 0 (b * c) = _
    rw [NovikovSeries.coeff_mul, (D₁).splittings_zero, Finset.sum_singleton]
    rfl
  change coeffAt ⟨β, double_mem⟩ (π a * (π b * π c)) = _
  rw [← map_mul, ← map_mul, coeffAt_project]
  change NovikovSeries.coeff D₁ β (a * (b * c)) = _
  rw [NovikovSeries.coeff_mul, double_splittings, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, triple, add_assoc]
  simp only [NovikovSeries.coeff_apply, h₂, h₁, h₀]

/-- Direct coefficient form for the same six placements in a Novikov product. -/
theorem triple_coeff (a b c : V) : NovikovSeries.coeff D₁ β (a * b * c) = triple a b c := by
  rw [mul_assoc, ← triple_project]
  change _ = coeffAt ⟨β, double_mem⟩ (π a * (π b * π c))
  rw [← map_mul, ← map_mul, coeffAt_project]
  rfl

namespace PairWeights

variable {g h : Fin 4 → V} {P : M} {R : ℕ → M} {T : ℕ → Fin 4 → V}
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T) (j l : Fin 4)

/-- The exact coefficient at the ordered stratum, before realization. -/
def weight (P : M) (z : TautologicalStratum 1 (Fin 2)) : Coefficient :=
  out ((factors jet).stratumCoefficient z ![P.col j, P.col l])

local notation "W" => weight jet j l P

include jet in
private theorem cancel (i : Fin 4) : π (g i) * π (h i) = 1 :=
  (mul_comm ..).trans (reciprocal X jet i)

private theorem kappa_weight :
    W (kappaGenerator 1 _ stable 1) =
      ∑ i, ∑ k, triple (R 1 i k) (P i j) (P i l) := by
  have hd := (kappaGenerator_codimension 1 _ stable 1).le.trans (by decide : 1 ≤ 2)
  rw [kappaGenerator, oneVertex_codimension] at hd
  rw [weight, kappaGenerator, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  simp only [vertex_kappa X jet, pow_one, cancel jet, one_mul, Fin.prod_univ_two, leg_zero,
    cons_val_zero, cons_val_one, SurfaceQuadratic.projectedLoop, map_apply, col_apply,
    Finset.sum_mul, map_sum, triple_project]

private theorem leg_weight (s : Fin 2) :
    W (psi s) =
      -∑ i, ∑ k, triple (R 1 i k) (P (![k,i] s) j) (P (![i,k] s) l) := by
  have hd : GiventalGraphAction.kappaDegree 0 + ∑ t : Fin 2, (Pi.single s 1 : Fin 2 → ℕ) t ≤ 2 := by
    simpa only [GiventalGraphAction.kappaDegree, Finsupp.sum_zero_index, zero_add, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using (by decide : 1 ≤ 2)
  rw [weight, psi, GiventalUnitBoundary.corolla_coefficient _ _ _ _ _ hd]
  rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;>
    simp +decide only [Fin.prod_univ_two, Pi.single_apply, ↓reduceIte, cons_val_zero, cons_val_one,
      vertex_empty X jet, pow_one, cancel jet, one_mul,
      GiventalUnitBoundary.leg_one jet (by decide), leg_zero, col_apply, map_sum]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change out ((-(∑ k, π (R 1 i k) * π (P k j))) * π (P i l)) = _
    have hn (a b : Coefficients D₁ Coefficient 2) : -a * b = -(a * b) := by ring
    rw [hn, Finset.sum_mul, map_neg, map_sum]
    simp only [mul_assoc, triple_project]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change out (π (P i j) * (-(∑ k, π (R 1 i k) * π (P k l)))) = _
    have hn (a b : Coefficients D₁ Coefficient 2) : a * -b = -(a * b) := by ring
    rw [hn, Finset.mul_sum, map_neg, map_sum]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, triple_project]

private theorem tail_weight :
    W tail = ∑ i, ∑ k, triple (R 1 i k) (P k j) (P k l) := by
  rw [weight, tail, GiventalGraphAction.Factors.stratumCoefficient_relabel,
    bridge_coefficient _ (by decide), bridge_automorphisms]
  simp only [one_ne_zero, false_and, if_false, Nat.cast_one, inv_one, map_one, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_two, Function.comp_apply,
    vertex_empty X jet, pow_one, pow_zero, cancel jet, edge_zero X jet, leg_zero, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change out (π (R 1 i k) * π (h k) * (π (g k) * (π (P k j) * π (P k l)))) = _
  rw [mul_assoc, ← mul_assoc (π (h k)), reciprocal X jet, one_mul, triple_project]

private theorem ordered_loop :
    W irreducible = (∑ i, triple (R 1 i i) (P i j) (P i l)) / 2 := by
  change coeffAt ⟨β, double_mem⟩ ((factors jet).stratumCoefficient irreducible
    ![P.col j, P.col l]) = _
  rw [irreducible, loop_coefficient _ (by decide), mul_comm,
    GiventalRefinementPacket.coeffAt_rational_mul, map_inv₀, map_ofNat, ← div_eq_mul_inv]
  congr 1
  change out _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [edge_zero X jet, vertex_empty X jet, pow_zero, mul_one, Fin.prod_univ_two, leg_zero,
    cons_val_zero, cons_val_one, col_apply, SurfaceQuadratic.projectedLoop, map_apply]
  rw [mul_assoc, ← mul_assoc (π (h i)), reciprocal X jet, one_mul, triple_project]

/-- Before integrating, combine the four weights that agree modulo the
unit, the Hodge class and top degree as the product of two differences. -/
theorem tail_sum :
    W (kappaGenerator 1 _ stable 1) + W (psi 0) + W (psi 1) + W tail =
      ∑ i, ∑ k, triple (R 1 i k) (P i j - P k j) (P i l - P k l) := by
  rw [kappa_weight, leg_weight, leg_weight, tail_weight]
  simp only [cons_val_zero, cons_val_one, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have sub (a b : V) (v : (X).Curve) : (a - b) v = a v - b v := rfl
  simp only [triple, sub]
  ring

/-- The weights surviving either cotangent test, including the ordered loop. -/
theorem divisor_sum :
    W (kappaGenerator 1 _ stable 1) * (2 / 24) +
      (W (psi 0) * (1 / 24) + W (psi 1) * (1 / 24)) + W irreducible =
      pairDivisor P R j l := by
  rw [kappa_weight, leg_weight, leg_weight, ordered_loop, pairDivisor]
  simp only [cons_val_zero, cons_val_one, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end PairWeights
end AxiomaticGW.GKM.HirzebruchTwoWindow
