/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliJet
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalMoments
public import AxiomaticGW.GKM.GiventalTopPairing

/-! # Top cotangent tests of the two-marked elliptic Bernoulli graph

The sum of the two cotangent powers is two. Every decorated or nodal
term then vanishes by dimension. The surviving genus-one vertex gives
the trace of the pointwise product of the ordered inputs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairClassicalTop

open EquivariantCoefficients GiventalGraphAction TautologicalStratum
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop (certifiedJet)
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry moment)
open HodgeCohFT (HodgeChernPolynomial)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) (H : HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (Z : StrataRealization C 1 (Fin 2))
    (hf : Z.map (StrataModule.basis (fundamental 1 _ stable)) = 1)
    (v : Fin 2 → Index X → Coefficient)

/-- The genus-one vertex metric cancels at the fundamental stratum. -/
theorem fundamental_weight :
    (factors (certifiedJet X 2)).stratumCoefficient (fundamental 1 _ stable) v =
      ∑ i, v 0 i * v 1 i := by
  rw [Factors.fundamental_coefficient]
  simp only [factors, translation_zero, pow_one, mul_one, leg_zero (certifiedJet X 2),
    Fin.prod_univ_two, inv_mul_cancel₀ ((certifiedJet X 2).euler_ne _), one_mul]

include hf in
/-- Only the normalization of the fundamental stratum is needed for the graph. -/
theorem mul_top (x : C.H 1 (Fin 2)) (hx : x ∈ (C.H 1 (Fin 2)).degree 2) :
    graphClass (certifiedJet X 2) 1 Z v * x = (∑ i, v 0 i * v 1 i) • x := by
  rw [graphClass, Factors.graphClass_mul_top _ _ stable Z hf v x hx,
    fundamental_weight, id_eq]

include L hf

/-- Each of the three top cotangent tests gives the elliptic trace divided by 24. -/
theorem integral (r s : ℕ) (hsum : r + s = 2) :
    I.integrate 1 _ stable (graphClass (certifiedJet X 2) 1 Z v *
      P.monomial 1 _ stable ![r, s]) = EllipticClassicalReplay.cotangent X (v 0 * v 1) := by
  have hd := P.monomial_degree 1 _ stable ![r, s]
  have hv := EllipticPairVolumes.integral U F N P L stable ![r, s] 0 (by decide)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsum] at hd
  simp only [pow_zero, mul_one, moment, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hsum, Fintype.card_fin, add_zero, Nat.reduceLeDiff,
    Nat.reduceEqDiff, true_and, false_and, ↓reduceIte, Nat.cast_one] at hv
  rw [mul_top X Z hf v _ hd, map_smul, hv, smul_eq_mul, EllipticClassicalReplay.cotangent,
    ← mul_div_assoc, mul_one]
  rfl

include hL in
/-- The order-two graph and the Hodge theory agree under every top cotangent
test, with arbitrary fixed-point vectors supplied at the two ordered markings. -/
theorem comparison (r s : ℕ) (hsum : r + s = 2) :
    I.integrate 1 _ stable (graphClass (certifiedJet X 2) 1 Z v *
      P.monomial 1 _ stable ![r, s]) =
    I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable v *
      P.monomial 1 _ stable ![r, s]) := by
  rw [integral X L Z hf v r s hsum]
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  have h := EllipticPairClassicalMoments.integral X L H hL (v 0) (v 1) r s
  rw [hv, hsum] at h
  exact h.symm

end AxiomaticGW.GKM.EllipticPairClassicalTop
