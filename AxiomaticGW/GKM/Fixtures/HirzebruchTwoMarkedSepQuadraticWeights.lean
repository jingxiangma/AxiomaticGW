/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedNodeQuadraticHodge
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeQuadraticFrame
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeWeights

/-! # Six separating terms of the quadratic one-marked exceptional double

The marked elliptic component is first. The two empty leaves contribute
the section plus κ₀ at order zero and separate κ₁ and cotangent terms
at order one. The marked rational center in slot 11 already has two nodes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSepQuadraticWeights

open EquivariantCoefficients (Coefficient)
open EllipticPairVolumes (ellipticBoundary Geometry)
open EllipticClassicalDiagonal (diagonal)
open GenusOnePsi (stableArity)
open HirzebruchTwoWindow (wallWeight transverse)
open HirzebruchTwoMarkedDoubleCover (near)
open HirzebruchTwoMarkedTreeWeights (diagonal_near)
open HirzebruchTwoMarkedTreeQuadratic (single_sum)
open HirzebruchTwoMarkedBoundaryHigher (layers hodge times flag leaf)
open HirzebruchTwoMarkedNodeQuadratic
open LoopSeparatingGysin (markedStable unmarkedStable)
open HodgeBoundarySquareRows (columns)
open StrataModule (basis)
open scoped TensorProduct

local notation "X" => SurfaceTarget.hirzebruchOne

/-- The left and right Bernoulli factors p and q act on the two Hodge
divisors. The other arguments are the two κ coefficients, the original
cotangent, both node cotangents and the trivalent tail. -/
def row (p q k m a l r t : Coefficient) : Fin 17 → Coefficient :=
  Pi.single 4 (p + k) + Pi.single 5 (a - p) + Pi.single 6 (l - p) + Pi.single 7 (p + t) +
  Pi.single 8 (q + m) + Pi.single 9 (r - q) + Pi.single 14 (q / 2) + Pi.single 15 (p / 2)

/-- Columns of slots 7–12, before the scalar localization amplitudes. -/
def coeff (r : Bool) : Fin 6 → Fin 17 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let t := transverse r
  let u := transverse (!r)
  let v := w⁻¹
  let p := -(u / (w * t)) / 12
  let q := t / (w * u) / 12
  ![row p q 0 0 0 (2*v) (-2*v) 0,
    row (-2*v*p) (-2*v*q) 0 (v^2) 0 (-2*v^2) (2*v^2) 0,
    row (-3*v*q) (-3*v*p) (v^2) 0 0 (3*v^2) (-3*v^2) 0,
    row q p 0 0 (-v) (-v) v 0,
    row 0 0 0 0 0 0 0 1,
    row q q 0 0 0 (-v) (-v) 0]

/-- Bernoulli coefficient of the opposite fixed point along the exceptional wall. -/
theorem diagonal_far (r : Bool) :
    diagonal X (if r then 1 else 3) =
      transverse r / ((wallWeight r : Coefficient) * transverse (!r)) / 12 := by
  have h : (wallWeight (!r) : Coefficient) = -(wallWeight r : Coefficient) := by
    cases r <;> simp only [wallWeight, Bool.not_true, Bool.not_false, Units.val_mk0, neg_sub]
  rw [show (if r then 1 else 3 : Fin 4) = near (!r) by cases r <;> rfl,
    diagonal_near, h, Bool.not_not, neg_mul, div_neg, neg_neg]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {T : Type} [Fintype T]

theorem hodge_zero (i : Fin 4) (s : StableArity 1 T) :
    hodge N i s 0 = 1 := by simp only [hodge, ↓reduceIte, one_ne_zero, smul_zero, sub_zero]

theorem hodge_one (i : Fin 4) (s : StableArity 1 T) :
    hodge N i s 1 = diagonal X i • (12 : Coefficient) • ellipticBoundary N s := by
  simp only [hodge, ↓reduceIte, zero_ne_one, zero_sub, diagonal, smul_smul]
  rw [div_mul_cancel₀ _ (by norm_num), neg_smul]

private theorem kappa_one (G : Geometry U S N P) : P.kappa U 1 _ stableArity 0 = 1 := by
  simpa only [PsiClasses.kappa, zero_add, pow_one] using G.laws.new

/-- The section and κ₀ on the component with just the node. -/
theorem unmarked (G : Geometry U S N P) :
    1 + P.kappa U 1 _ unmarkedStable 0 = (2 : Coefficient) • (1 : C.H 1 (Option (Fin 0))) := by
  have h := P.kappa_rename U 1 _ _ stableArity unmarkedStable (finSuccEquiv 0) 0
  rw [kappa_one G, map_one] at h
  rw [← h, two_smul]

/-- The retained marking increases the section plus κ₀ by one. -/
theorem marked (G : Geometry U S N P) :
    1 + P.kappa U 1 _ markedStable 0 = (3 : Coefficient) • (1 : C.H 1 (Option (Fin 1))) := by
  have h := G.Q.forget_kappa N P G.K G.hK G.T 1 _ stableArity 0
  rw [kappa_one G, map_one, pow_zero] at h
  rw [sub_eq_iff_eq_add.mp h.symm, Algebra.smul_def, map_ofNat]
  ring

variable {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P) (G : Geometry U S N P)

local notation "Z" => A 2 (Fin 1)

include L G

/-- Raw ordered gluing of the six separating layers in the quadratic frame. -/
theorem quadratic (r : Bool) (i : Fin 6) :
    layers P U S N r 1 (i.castAdd 2) =
      ∑ j, coeff r i j • (Z).map (basis (columns j)) := by
  -- Use the canonical integer actions for the scalar tower on the localized field.
  letI : Algebra ℕ Coefficient := Semiring.toNatAlgebra
  letI : Algebra ℤ Coefficient := Ring.toIntAlgebra _
  have hn := diagonal_near r
  unfold near at hn
  have hhalf : ((wallWeight r : Coefficient) / 2)⁻¹ = 2 * (wallWeight r : Coefficient)⁻¹ :=
    by rw [inv_div, div_eq_mul_inv]
  have labels : ∀ j : Fin 6, j.castAdd 2 = (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 8) j := by decide
  rw [labels i]
  fin_cases i <;>
    simp only [layers, coeff, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val] <;>
    simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      times, leaf, flag, zero_add, Nat.reduceSub, ↓reduceIte, one_ne_zero,
      zero_ne_one, pow_zero, pow_one, hodge_zero, hodge_one, hn,
      diagonal_far, one_smul, mul_one, one_mul, marked G, unmarked G, Units.val_neg,
      Units.val_mk0, inv_neg, hhalf, row, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      single_sum]
  all_goals
    simp only [mul_smul_comm, mul_one,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', TensorProduct.zero_tmul, map_zero,
      map_add, map_smul, sep_left_kappa L, sep_right_kappa L, sep_old L, sep_left_psi L,
      sep_right_psi L, sep_tail L, HirzebruchTwoMarkedNodeQuadraticHodge.left L G,
      HirzebruchTwoMarkedNodeQuadraticHodge.right L G]
    module

end AxiomaticGW.GKM.HirzebruchTwoMarkedSepQuadraticWeights
