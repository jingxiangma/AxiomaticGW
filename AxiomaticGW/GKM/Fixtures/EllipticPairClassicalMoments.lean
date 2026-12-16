/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticClassicalDegrees
public import AxiomaticGW.GKM.Fixtures.EllipticPairContraction

/-! # Two-marked moments of the classical surface Hodge theory

At curve degree zero the two states multiply pointwise in fixed-point
coordinates. Only the trace and the linear Hodge term remain. The six
cotangent tests through dimension two therefore reduce to the existing
one-marked functionals, and all higher powers integrate to zero.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairClassicalMoments

open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary moment)
open EllipticPairHodge (contract_first projector)
open BlowupQuantumIdempotents (Index)
open HodgeCohFT (HodgeChernPolynomial)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) (H : HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (A B : Index X → Coefficient)

/-- The total cotangent power selects one of the two one-marked functionals. -/
def value (m : ℕ) : Coefficient :=
  if m = 1 then EllipticClassicalReplay.primary X (A * B)
  else if m = 2 then EllipticClassicalReplay.cotangent X (A * B)
  else 0

include L hL

/-- The full two-marked class before integration. The Euler factor cancels
in the trace and divides the tangent sum in the Hodge term. -/
theorem omega :
    (SurfaceHodgeCohFT.theory X H).omega 1 _ stable ![A, B] =
      (∑ i, A i * B i) • (1 : C.H 1 (Fin 2)) -
      (∑ i, A i * B i * ((request X).tangentSum i / (request X).euler i)) •
        ellipticBoundary N stable := by
  have trace (i : Index X) :
      A i * (B i / (request X).euler i) * (request X).euler i = A i * B i := by
    have he := (accepted X).euler_ne_zero i
    rw [(accepted X).euler_eq] at he
    rw [mul_assoc, div_mul_cancel₀ _ he]
  have chern (i : Index X) :
      A i * (B i / (request X).euler i) * (request X).tangentSum i =
        A i * B i * ((request X).tangentSum i / (request X).euler i) := by ring
  rw [← mul_one ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable ![A, B]),
    ← contract_first X H A B 1]
  simp only [mul_one, projector, EllipticPairProjector.numerator X L H hL, smul_sub,
    smul_smul, trace, chern, Finset.sum_sub_distrib, Finset.sum_smul]

/-- The two tests of total power one agree, as do all three of total
power two. The primary and every power above the dimension vanish. -/
theorem integral (r s : ℕ) :
    I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable ![A, B] *
      P.monomial 1 _ stable ![r, s]) = value X A B (r + s) := by
  have h₀ := EllipticPairVolumes.integral U F N P L stable ![r, s] 0 (by decide)
  have h₁ := EllipticPairVolumes.integral U F N P L stable ![r, s] 1 (by decide)
  simp only [pow_zero, mul_one, pow_one, moment, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fintype.card_fin, add_zero, Nat.reduceLeDiff, Nat.reduceEqDiff,
    true_and, false_and, ↓reduceIte, show r + s + 1 = 2 ↔ r + s = 1 by omega] at h₀ h₁
  rw [omega X L H hL A B, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    mul_comm (ellipticBoundary N stable), map_sub, map_smul, map_smul, h₀, h₁]
  simp only [value, EllipticClassicalReplay.primary, EllipticClassicalReplay.cotangent,
    Pi.mul_apply, smul_eq_mul]
  split_ifs <;> first | omega | (simp only [Nat.cast_one, Nat.cast_zero]; ring)

/-- The ordered toric basis form, with columns indexed by the two original labels. -/
theorem basis (i : Fin 2 → Index X) (r s : ℕ) :
    I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable
      (fun t ↦ (request X).restrictions.col (i t)) * P.monomial 1 _ stable ![r, s]) =
      value X ((request X).restrictions.col (i 0))
        ((request X).restrictions.col (i 1)) (r + s) := by
  rw [show (fun t ↦ (request X).restrictions.col (i t)) =
    ![(request X).restrictions.col (i 0), (request X).restrictions.col (i 1)] by
      funext t
      fin_cases t <;> rfl]
  exact integral X L H hL _ _ r s

end AxiomaticGW.GKM.EllipticPairClassicalMoments
